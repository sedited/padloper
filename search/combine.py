from __future__ import annotations

import collections
import json
import math
import random

from engine import CAP_MARGIN, COST_FIELDS, EXPENSIVE_PART_SHARE, NEGLIGIBLE_COST, PART_SEPARATOR, SLIGHTLY_MORE, TRY_SLACK, Shared, bounds, caller, count, is_object, is_plain_list, most_expensive, named, names, nearby_lists, until
from loops import bound, deeper, split

TRIES_PER_ASK, RERUN_CAP_FACTOR = 64, 5
VISIT_DIVISOR, IDLE_VISITS, OPEN_MONEY_SHARE, SMALL_COST_SHARE = 5, 20, 0.35, 0.1
ALTERNATIVE_TARGETS, ALTERNATIVES_PER_TARGET, ALTERNATIVE_COST_SHARE = 8, 3, 0.5
SEEN_VALUES, SAMPLED_VALUES, LONG_LISTS_DRAWN = 8, 2, 2
MOVE_KEY_LENGTH, MOVE_PRIORS = 3, {"make": 0.5, "offer": 1, "top": 0.3, "front": 0.2, "before": 0.2, "both": 0.2, "all": 0.05, "next": 0.05}
FITTING_DRAWS, PAIRED_CHANGES, REPEATED_CALLS = 12, 60, 1000
FORM_SIZES, FORMS_PER_CALL, SMALL_FORM_DIVISOR, GROWN_COST_SHARE = (4, 64, 512, 2048), 2, 1000, 0.5
CLIMB_STEPS, JOBS_PER_WAVE = 5, 8
MAKER_SHARE, LEAST_MAKER_SHARE, MAKER_VISITS, IDLE_TUNINGS = 0.3, 0.03, 3, 2
TOGETHER_STEPS, TOGETHER_REPEATS, TOGETHER_DRAWS = 8, tuple(4 ** k for k in range(1, 8)), 6
GROUP_SIZES, GROUP_ROUNDS, GROUPS_PER_ASK, FIRST_GROUPS, GROUPS_GROWN, GROUPS_KEPT, NEAR_SHARE, GROUP_ASKS, LARGEST_GROUP = (2, 3, 4), (4, 16), 64, 4, 3, 12, 0.5, 8, 1 << 20
VISIT_PRIORS, UNPROVED_SHARE, UNPROVED_LOOKS = {"group": 0.05, "visit": 0.1}, 0.1, 4


def leaves(step):
    return [z for s in step["s"] for z in leaves(s)] if "s" in step else [step]


def swapped(step, old, new):
    return {**step, "s": [swapped(z, old, new) for z in step["s"]]} if "s" in step else new if step is old else step


def replaced(step, call, name, v):
    if "s" in step:
        return {**step, "s": [replaced(z, call, name, v) for z in step["s"]]}
    return {**step, "a": {**step["a"], name: v}} if step["c"] == call else step


def shifted(step, by):
    if "s" in step:
        return {**step, "s": [shifted(z, by) for z in step["s"]]}
    return {**step, "a": {k: {**v, "b": v.get("b", 0) + v["k"][0] * by} if isinstance(v, dict) and v.get("k") else v for k, v in step["a"].items()}}


def behind(step, at):
    i, at = divmod(at, count(step) // step.get("n", 1))
    out, more = [], step.get("n", 1) - i - 1
    for s in (bound(s, 0, i) for s in step.get("s", ())):
        if 0 <= at < count(s):
            out += behind(s, at)
        elif at < 0:
            out.append(s)
        at -= count(s)
    return out + ([{**shifted(step, i + 1), "n": more}] if more else [])


def sizes(steps):
    return sorted({n for s in steps for z in [s, *leaves(s)] for v in [z, *z.get("a", {}).values()] if isinstance(v, dict) for n in [v.get("n", 1)] if n > 1})


def some(r, l):
    return r.sample(l, min(SAMPLED_VALUES, len(l)))


def first(v):
    if not isinstance(v, dict) or "made_by" in v:
        return v
    return {k: x for k, x in v.items() if k in ("b", "n", "e", "m")} if "n" in v else v.get("b", 0)


class Combine:
    def __init__(self, engine, seed):
        self.e, self.s, self.seed = engine, engine.schema, seed
        self.sums, self.moves, self.tried = Shared({"turn": 0, "paid": 0, "tries": 0, "better": 0, "open": 0, "making": 0, "groups": 0, "gained by group": 0, "gained by visit": 0}), {}, set()
        self.others, self.kept, self.purse, self.good, self.grown = collections.defaultdict(dict), {}, 0, [], {}
        engine.journal.on.update(edits=self.learn, other=self.another)
        self.options = {n: {a["name"] for a in c["args"] if a["kind"] == "choice"} for n, c in self.s.calls.items()}
        self.calls = [n for n, c in self.s.calls.items() if not c.get("auto") and n not in self.s.build and n not in self.s.outside]

    def learn(self, place, rows):
        for key, gain in rows:
            for k in {key, key[:MOVE_KEY_LENGTH]}:
                n, sum_ = self.moves.get(k, (0, 0))
                self.moves[k] = n + 1, sum_ + gain
            self.tried.add((*place, key))

    def another(self, target, option, cost, steps):
        if cost > self.others[target].get(option, (0,))[0]:
            self.others[target][option] = cost, steps

    def alternatives(self):
        l = {t: sorted(v.values(), key=lambda x: -x[0])[:ALTERNATIVES_PER_TARGET] for t, v in self.others.items() if v}
        top = sorted(l, key=lambda t: -l[t][0][0])[:ALTERNATIVE_TARGETS]
        return [(t, cost, {"steps": steps, "digest": "none"}) for t in top for cost, steps in l[t]]

    def weight(self, key):
        n, gain = self.moves.get(key, (0, 0))
        m, more = self.moves.get(key[:MOVE_KEY_LENGTH], (0, 0))
        return (gain + (MOVE_PRIORS.get(key[0], 0.1) + more) / (1 + m)) / (1 + n)

    def values(self, r, call, a, seen):
        if a["kind"] == "choice":
            return range(len(a["options"]))
        if a.get("options"):
            return [[v] for v in range(len(a["options"]))] + [self.s.long_list(r, a) for _ in range(LONG_LISTS_DRAWN * is_plain_list(a))]
        if a["kind"] == "list":
            return [[], *some(r, seen[call, a["name"]]), *([self.s.long_list(r, a) for _ in range(LONG_LISTS_DRAWN)] if is_plain_list(a) else ())]
        lo, hi = bounds(a)
        return list(dict.fromkeys([lo, min(hi, lo + 1), hi, *some(r, [v for v in self.s.limits if lo < v < hi]), *some(r, a.get("learned", ())), *some(r, seen[call, a["name"]])]))

    def fitting(self, r, steps, seen):
        own = [z for s in steps for z in leaves(s)]
        calls = [c for c in sorted({z["c"] for z in own}) if c in self.calls and sum(not is_object(a) for a in self.s.calls[c]["args"]) > 1]
        counts = sizes(steps)
        for _ in range(FITTING_DRAWS * bool(calls)):
            call = r.choice(calls)
            args = [a for a in self.s.calls[call]["args"] if not is_object(a)]
            chosen, new, put = r.sample(args, min(len(args), r.choice((2, 2, 3)))), steps, {}
            for a in chosen:
                v = r.choice(list(self.values(r, call, a, seen)))
                if a["kind"] == "int" and r.random() < 0.5:
                    lo, hi = bounds(a)
                    near = [lo + int(math.exp(r.random() * math.log(hi - lo + 1))) - 1, *(n + d for n in counts for d in (-1, 0, 1) if lo <= n + d <= hi)]
                    v = r.choice(near)
                new, put[a["name"]] = [replaced(s, call, a["name"], v) for s in new], v
            yield ("fit", call, " ".join(sorted(put)), json.dumps(put, sort_keys=True)), new

    def together(self, r, steps):
        end = len(steps) - (names(steps[-1]) == {z["c"] for z in self.s.finish})
        runs = [(i, j) for j in range(2, end + 1) for i in range(max(0, j - TOGETHER_STEPS), j - 1)]
        for i, j in r.sample(runs, min(TOGETHER_DRAWS, len(runs))):
            run = steps[i:j]
            least = min(z.get("n", 1) for z in run)
            if least > 1:
                yield ("together", " ".join(sorted(set().union(*map(names, run)))), "in turn"), [*steps[:i], {"n": least, "s": [{**z, "n": 1} for z in run]}, *steps[j:]]
            n = r.choice(TOGETHER_REPEATS)
            yield ("together", " ".join(sorted(set().union(*map(names, run)))), "again", n), [*steps[:i], {"n": n, "s": [deeper(z, 0) for z in run]}, *steps[j:]]

    def drawn(self, r, call, near, group):
        step = {"c": call, "a": {}, "n": 1}
        for a in self.s.calls[call]["args"]:
            if is_object(a):
                v = {"b": 0, "k": [1]} if group and near[a["of"]] else {"b": 0} if a["kind"] == "list" else 0
                step["a"][a["name"]] = {**v, "n": 1, "e": 1} if a["kind"] == "list" else v
            else:
                step["a"][a["name"]] = r.choice(list(self.values(r, call, a, collections.defaultdict(list)))) if r.random() < 0.5 or a["kind"] == "list" else r.randrange(len(a["options"])) if a["kind"] == "choice" else bounds(a)[1]
        return step

    def group(self, r, steps):
        last = split(steps[-1], count(steps[-1]) - 1)[1]
        near = collections.defaultdict(lambda: r.random() < 0.7)
        own = [n for n in dict.fromkeys(z["c"] for s in steps for z in leaves(s)) if n in self.calls or n in self.s.build]
        pool = [n for n in (*self.calls, *self.s.build) if n != last["c"]]
        chosen = []
        for _ in range(min(r.choice(GROUP_SIZES), len(pool))):
            left = [n for n in pool if n not in chosen]
            chosen.append(r.choice([n for n in own if n in left] or left) if r.random() < 0.3 else r.choice(left))
        before = [self.drawn(r, r.choice(pool), near, False)] if r.random() < 0.6 else []
        return before, [self.drawn(r, call, near, True) for call in chosen], last

    def variants(self, r, step, seen):
        yield (), step
        for a in self.s.calls[step["c"]]["args"]:
            if not is_object(a):
                old = step["a"].get(a["name"])
                for v in [*self.values(r, step["c"], a, seen), *(nearby_lists(a, old) if is_plain_list(a) and isinstance(old, dict) else ())]:
                    if step["a"].get(a["name"]) != v:
                        yield (a["name"], json.dumps(v)), {**step, "a": {**step["a"], a["name"]: v}}

    def placed(self, y, x):
        named = {a["name"]: a for a in self.s.calls[x["c"]]["args"]}
        kinds = collections.defaultdict(list)
        for name, of, longest in self.s.objects[x["c"]]:
            if x["a"].get(name) not in (None, []):
                kinds[of].append(x["a"][name])
        mine, both = {}, {}
        for a in self.s.calls[y["c"]]["args"]:
            n, own = a["name"], y["a"].get(a["name"])
            same = n in named and all(named[n].get(k) == a.get(k) for k in ("kind", "of", "options")) and n in x["a"]
            mine[n] = both[n] = x["a"][n] if same else own
            if is_object(a):
                near = x["a"][n] if same else next(iter(kinds[a["of"]]), own)
                if a["kind"] == "list":
                    near = near if isinstance(near, list) or isinstance(near, dict) and "n" in near else [near] if not isinstance(near, dict) else {**near, "n": 1}
                elif isinstance(near, (list, dict)):
                    near = near[0] if isinstance(near, list) else {k: v for k, v in near.items() if k not in ("n", "e")}
                mine[n] = both[n] = near
            else:
                mine[n] = own
        return {"as it was": y["a"], **{how: {n: v for n, v in args.items() if v is not None} for how, args in (("own numbers", mine), ("same names", both))}}

    def modes(self, r, seen):
        for call in self.calls:
            if not self.s.objects[call]:
                base = {"c": call, "a": {a["name"]: [] if a["kind"] == "list" else bounds(a)[0] for a in self.s.calls[call]["args"]}, "n": 1}
                for key, new in self.variants(r, base, seen):
                    yield (call, *key), new

    def single(self, call):
        for a in self.s.calls[call]["args"]:
            if not is_object(a) and a["kind"] != "list":
                for v in range(len(a["options"])) if a["kind"] == "choice" else bounds(a):
                    yield {a["name"]: v}

    def shaped(self, shape, n):
        call, along, change = shape
        at, step = collections.Counter(), {"c": call, "a": {}, "n": 1}
        for a in self.s.calls[call]["args"]:
            step["a"][a["name"]] = [] if a["kind"] == "list" else at[a["of"]] if a["kind"] == "id" else bounds(a)[0]
            if a["kind"] == "id":
                at[a["of"]] += 1
        for a in self.s.calls[call]["args"]:
            if a["name"] == along:
                step["a"][along] = {"b": at[a["of"]], "n": min(n, a["max_len"]), "e": 1}
        step["a"].update(change)
        return step

    def shapes(self, call):
        plain = self.shaped((call, None, {}), 1)["a"]
        for along in (None, *(a["name"] for a in self.s.calls[call]["args"] if is_object(a) and a["kind"] == "list")):
            for change in ({}, *(c for c in self.single(call) if {**plain, **c} != plain)):
                yield call, along, change

    def doubled(self, call):
        l = [c for c in self.single(call) if {**self.shaped((call, None, {}), 1)["a"], **c} != self.shaped((call, None, {}), 1)["a"]]
        return [{**x, **y} for i, x in enumerate(l) for y in l[i + 1:] if x.keys() != y.keys()]

    def helpers(self, r):
        out = [((None, new), None) for _, new in self.modes(r, collections.defaultdict(list))]
        for call in self.s.build:
            for along in (None, *(name for name, _, n in self.s.objects[call] if n)):
                out += [((call, along, change), self.s.objects[call][0][1]) for change in [*self.single(call), *self.doubled(call)]]
        return out

    def begin(self, money):
        r = random.Random(f"begin/{self.seed}")
        shapes = [shape for call in self.calls if self.s.objects[call] for shape in self.shapes(call)]

        def formed(helper, n):
            return [] if helper is None else [helper[1]] if helper[0] is None else [self.shaped(helper, n)]

        start, guess, known, grown = self.e.spent, {}, {}, {}
        paid = lambda: self.e.spent - start
        text = lambda pair: json.dumps(pair)

        def ask(job):
            pairs, n, cap = job
            a = self.e.ask({"steps": [], "digest": "none", "only": [*COST_FIELDS, "sent"], "tries": [{"steps": [*formed(helper, n), self.shaped(shape, n)], "digest": "none", "max_ins": int(cap)} for helper, shape in pairs]}, cap * len(pairs) + TRY_SLACK)
            out = []
            for pair, t in zip(pairs, a["tries"] if a else ()):
                calls = {**t["calls"], **{call + PART_SEPARATOR + part: c for call, parts in t.get("whole", {}).items() for part, c in parts.items()}} if t.get("stopped") else most_expensive(t) if t.get("ok") else {}
                cost = max((c["max"] for target, c in calls.items() if caller(target) == pair[1][0] and c["max_step"] == (pair[0] is not None)), default=0) if t.get("ok") else 0
                if cost:
                    out.append((pair, cost, cost / max(1, sum(s.get("sent", 0) for s in t["steps"]))))
            return out

        def run(pairs, most, n=FORM_SIZES[0], cap=money / SMALL_FORM_DIVISOR):
            cheap, expensive, out = [], [], []
            for pair in pairs:
                (expensive if guess.get(text(pair), 0) > cap else cheap).append(pair)
            jobs = [([pair], n, min(money / 8, 2 * guess[text(pair)]), min(money / 4, guess[text(pair)])) for pair in expensive]
            jobs += [(cheap[i:i + TRIES_PER_ASK], n, cap, max(4 * cap, sum(guess.get(text(pair), 0) for pair in cheap[i:i + TRIES_PER_ASK]))) for i in range(0, len(cheap), TRIES_PER_ASK)]
            while jobs:
                wave, left = [], most - paid()
                while jobs and len(wave) < JOBS_PER_WAVE:
                    *job, price = jobs.pop(0)
                    if price <= left:
                        left -= price
                        wave.append(job)
                if wave:
                    out += [x for l in self.e.map(ask, wave) for x in l]
            return out

        def nearby(pair):
            helper, shape = pair
            change = lambda shape: [(c, (*shape[:2], {**shape[2], **c})) for c in self.single(shape[0])]
            if helper and helper[0] is None:
                yield from ((new, 1, ((None, new), shape)) for _, new in list(self.variants(r, helper[1], collections.defaultdict(list)))[1:])
            elif helper:
                yield from ((c, 1, (new, shape)) for c, new in change(helper))
            yield from ((c, grown.get((shape[0], json.dumps(c)), 1), (helper, new)) for c, new in change(shape))

        def climb(row, most):
            pair, cost, at = row
            end = paid() + (most - paid()) / 2
            for _ in range(CLIMB_STEPS):
                ways = list(nearby(pair))
                r.shuffle(ways)
                ways.sort(key=lambda x: -known.get((pair[1][0], json.dumps(x[0])), 0))
                guess.update((text(way), cost * max(1, more)) for _, more, way in ways)
                best = max(run([way for *_, way in ways], end), key=lambda x: x[2], default=(pair, 0, 0))
                if best[2] < SLIGHTLY_MORE * at:
                    break
                pair, cost, at = best
            return pair, cost, at

        def grow(rows, most):
            last, now, before = {text(pair): cost for pair, cost, _ in rows}, [pair for pair, *_ in rows], FORM_SIZES[0]
            for n in FORM_SIZES[1:]:
                guess.update((text(pair), last[text(pair)] * n / before) for pair in now)
                got = {text(pair): cost for pair, cost, _ in run(now, most, n, 0)}
                now = [pair for pair in now if got.get(text(pair), 0) >= GROWN_COST_SHARE * guess[text(pair)]]
                last.update((k, max(v, last[k])) for k, v in got.items())
                before = n
            return max(last.values(), default=0)

        def larger(rows, most):
            chosen = []
            for (helper, (call, _, change)), _, value in rows:
                for part in (helper and helper[-1], change):
                    key = call, json.dumps(part)
                    known[key] = max(known.get(key, 0), value)
            for call in dict.fromkeys(call for call, *_ in shapes):
                for at in (2, 1):
                    usual, best = max((x[at] for x in plain if x[0][1][0] == call), default=0), {}
                    for x in sorted((x for x in rows if x[0][1][0] == call and x[at] > SLIGHTLY_MORE * usual), key=lambda x: x[at]):
                        best[json.dumps(x[0][1] if x[0][0] and x[0][0][0] is None else x[0])] = x
                    chosen += [(i, x) for i, x in enumerate(sorted(best.values(), key=lambda x: -x[at])[:FORMS_PER_CALL])]
            chosen = {text(x[0]): x for _, x in sorted(chosen, key=lambda t: t[0])}
            top = grow(list(chosen.values()), most)
            made = {text(x[0]): x for x in (climb(row, most) for row in chosen.values())}
            top = max(top, grow([x for k, x in made.items() if k not in chosen], min(money, most + 0.15 * money)))
            self.e.log(f"{len(rows)} forms of a call, {len({**chosen, **made})} made larger, most expensive {top:.3g}, spent {paid():.3g}")

        def mixed(pairs):
            r.shuffle(pairs)
            return sorted(pairs, key=lambda pair: -guess.get(text(pair), 0))

        plain = run(mixed([(None, shape) for shape in shapes]), 0.3 * money, cap=money / 50)
        alone = {json.dumps(x[0][1]): x[1] for x in plain}
        for (_, (call, along, change)), cost, _ in plain:
            if base := change and alone.get(json.dumps((call, along, {}))):
                key = call, json.dumps(change)
                grown[key] = max(grown.get(key, 1), cost / base)
        fine, uses = [x[0][1] for x in plain if x[1] <= money / SMALL_FORM_DIVISOR], {call: {of for _, of, _ in self.s.objects[call]} for call in self.calls}
        larger(run(mixed([(helper, shape) for helper, of in self.helpers(r) for shape in fine if of is None or of in uses[shape[0]] and not shape[2]]), 0.4 * money), 0.65 * money)
        pairs, expensive = [], set()
        for (_, (call, along, change)), cost, _ in plain:
            for both in self.doubled(call) if not change else ():
                l = [alone.get(json.dumps((call, along, {name: v})), 0) for name, v in both.items()]
                cost = l[0] * l[1] / alone[json.dumps((call, along, {}))]
                twice = cost > money / SMALL_FORM_DIVISOR and ((call, json.dumps(both)) in expensive or cost <= 2 * max(l))
                if cost and not twice:
                    expensive.add((call, json.dumps(both)))
                    pairs.append((None, (call, along, both)))
                    guess[text(pairs[-1])] = cost
        larger(run(mixed(pairs), 0.9 * money), money)

    def aside(self):
        self.e.journal.read()
        self.kept = dict(self.e.best)
        self.e.best.clear()

    def back(self):
        for call, finds in self.kept.items():
            for f in finds:
                self.e.note(call, f)
        self.e.journal.read()

    def everywhere(self, r, steps, seen, some=lambda a: True):
        done = set()
        for z in (z for s in steps for z in leaves(s) if z["c"] in self.calls):
            for a in self.s.calls[z["c"]]["args"]:
                if (z["c"], a["name"]) not in done and not is_object(a) and some(a):
                    done.add((z["c"], a["name"]))
                    for v in self.values(r, z["c"], a, seen):
                        yield (z["c"], a["name"], json.dumps(v)), lambda steps, c=z["c"], n=a["name"], v=v: [replaced(s, c, n, v) for s in steps]

    def largest(self, steps):
        now = collections.defaultdict(set)
        for z in (z for s in steps for z in leaves(s)):
            for a in self.s.calls[z["c"]]["args"]:
                if a["kind"] == "int" and not a.get("options"):
                    now[z["c"], a["name"]].add(json.dumps(z["a"].get(a["name"], a["lo"])))
        tops = {(a["name"], c): a["hi"] for c, call in self.s.calls.items() for a in call["args"] if a["kind"] == "int" and not a.get("options")}
        for call in dict.fromkeys(call for call, _ in now):
            l = [name for c, name in now if c == call and now[c, name] != {str(tops[name, c])}]
            for some in [[name] for name in l] + [l] * (len(l) > 1):
                new = steps
                for name in some:
                    new = [replaced(s, call, name, tops[name, call]) for s in new]
                yield ("top", call, " ".join(some)), new

    def early(self, r, steps, seen):
        yield from self.largest(steps)
        yield from self.together(r, steps)
        yield from self.fitting(r, steps, seen)
        modes, options = list(self.modes(r, seen)), list(self.everywhere(r, steps, seen, lambda a: a["kind"] == "choice"))
        for key, new in modes:
            yield ("front", *key), [new, *steps]
        for key, change in self.everywhere(r, steps, seen):
            yield ("all", *key), change(steps)
        both = [(x, y) for x in modes if len(x[0]) > 1 for y in options]
        for (key, new), (own, change) in r.sample(both, min(PAIRED_CHANGES, len(both))):
            yield ("both", " ".join(key[:2]), " ".join(own[:2]), key[2], own[2]), [new, *change(steps)]

    def late(self, r, last, finds, seen):
        for z in leaves(last):
            for key, new in list(self.variants(r, z, seen))[1:]:
                yield ("own", z["c"], *key), [swapped(last, z, new)]
        yield from self.fitting(r, [last], seen)
        for key, new in self.modes(r, seen):
            yield ("before", *key), [new, last]
        x, done = leaves(last)[-1], set()
        for g in finds:
            y = leaves(self.steps(g)[-1])[-1]
            y = {"c": y["c"], "a": {k: first(v) for k, v in y["a"].items()}, "n": 1}
            for how, args in self.placed(y, x).items():
                new = {**y, "a": args}
                tail = [new if last is x or how == "as it was" else swapped(last, x, {**x, **new, "n": x.get("n", 1)})]
                own = json.dumps({k: v for k, v in args.items() if k not in [n for n, *_ in self.s.objects[y["c"]]]})
                for kind, l in (("other", tail), ("next", [last, new])):
                    if (text := json.dumps(l)) not in done:
                        done.add(text)
                        yield (kind, y["c"], how, own), l

    def instance(self, step, of, number, levels=()):
        levels = (*levels, step.get("n", 1))
        if "s" in step:
            start, each, found = 0, count(step) // levels[-1], []
            for s in step["s"]:
                if x := self.instance(s, of, number, levels):
                    found.append((x[0][:-1], x[0][-1] * each + start + x[1]))
                start += count(s)
            return max(found, default=None)
        args = self.s.calls[step["c"]]["args"]
        if step["c"] in self.s.outside or all(map(is_object, args)) or of in self.s.owned and step["c"] not in self.s.build:
            return None
        for a in args:
            if a["kind"] == "id" and a["of"] == of:
                v = step["a"].get(a["name"], a["lo"])
                v = v if isinstance(v, dict) else {"b": v}
                k, left, at = [*v.get("k", ()), *[0] * len(levels)][:len(levels)], number - v.get("b", 0), [n - 1 for n in levels]
                for j in sorted((j for j in range(len(k)) if k[j]), key=lambda j: -abs(k[j])):
                    at[j] = max(0, min(left // k[j], levels[j] - 1))
                    left -= k[j] * at[j]
                if not left and not v.get("m"):
                    return tuple(at[:-1]), at[-1]
        return None

    def mentions(self, step, of, number, levels=()):
        levels = (*levels, step.get("n", 1))
        if "s" in step:
            return any(self.mentions(z, of, number, levels) for z in step["s"])
        for name in [name for name, kind, _ in self.s.objects[step["c"]] if kind == of]:
            v = step["a"].get(name, 0)
            if isinstance(v, dict):
                reach = [0, v["m"] - 1] if v.get("m") else [x * (n - 1) for x, n in [*zip(v.get("k", ()), levels), (v.get("e", 0), v.get("n", 1))]]
                if sum(x for x in reach if x < 0) <= number - v.get("b", 0) <= sum(x for x in reach if x > 0):
                    return True
            elif number in (v if isinstance(v, list) else [v]):
                return True
        return False

    def maker(self, r, steps):
        done, last = split(steps[-1], count(steps[-1]) - 1)
        steps, used = [*steps[:-1], *done], []
        for name, of, _ in self.s.objects[last["c"]]:
            v = last["a"].get(name, 0)
            v = [v.get("b", 0) + v.get("e", 0) * r.randrange(max(1, v.get("n", 1)))] if isinstance(v, dict) else v if isinstance(v, list) else [v]
            used += [(of, r.choice(v))] if v else []
        for of, number in r.sample(used, len(used)):
            for i in reversed(range(len(steps))):
                if found := self.instance(steps[i], of, number):
                    before, make = split(steps[i], found[1])
                    front, after = [*steps[:i], *before], [*behind(steps[i], found[1]), *steps[i + 1:]]
                    if any(self.mentions(z, of, number) for z in after):
                        return front, make, [*after, last], (of, number)
                    return [*front, *after], make, [last], (of, number)
        return None

    def making(self, r, make, rest, seen):
        for key, new in list(self.variants(r, make, seen))[1:]:
            yield ("make", make["c"], *key), [new, *rest]
        for key, new in self.fitting(r, [make], seen):
            yield key, [*new, *rest]

    def handed(self, call, usual, last, of, number):
        names = [(name, longest) for name, kind, longest in self.s.objects[call] if kind == of]
        if names:
            y = usual.get(call) or self.shaped((call, None, {}), 1)
            y = {**y, "a": {k: first(v) for k, v in y["a"].items()}, "n": 1}
            args = {**self.placed(y, last)["own numbers"], names[0][0]: [number] if names[0][1] else number}
            tops = {a["name"]: a["hi"] for a in self.s.calls[call]["args"] if a["kind"] == "int" and not a.get("options")}
            near = {a["name"]: min(a["lo"] + 1, a["hi"]) for a in self.s.calls[call]["args"] if a["name"] in tops}
            changes = {"": args, **{"near " + name: {**args, name: v} for name, v in near.items()}, **{name: {**args, name: v} for name, v in tops.items()}, "all": {**args, **tops}}
            for how, new in changes.items():
                if not how or new != args:
                    yield how, {**y, "a": new}

    def offers(self, front, make, rest, finds, made):
        usual = {y["c"]: y for g in reversed(finds) for y in [leaves(self.steps(g)[-1])[-1]]}
        *between, last = rest
        for call in [*self.calls, *(n for n in self.s.outside if not self.s.calls[n].get("auto"))]:
            if call not in (make["c"], last["c"]):
                for how, step in self.handed(call, usual, last, *made):
                    yield ("offer", call, how), [make, *between, step]
        for build in self.s.build:
            own, *taken = self.s.calls[build]["args"]
            numbers = (n for n in (own["lo"], *(own["lo"] + 10 ** k for k in range(12))) if n <= own["hi"] and not any(self.mentions(z, own["of"], n) for z in [*front, make, *rest]))
            name = next((a for a in taken if is_object(a) and a["of"] == made[0]), None)
            if build != make["c"] and name and (new := next(numbers, None)) is not None:
                step = self.shaped((build, None, {}), 1)
                step["a"].update({own["name"]: new, name["name"]: [made[1]] if name["kind"] == "list" else made[1]})
                smaller = {a["name"]: max(a["lo"], v // 2) for a in self.s.calls[make["c"]]["args"] if a["kind"] == "int" and not a.get("options") for v in [make["a"].get(a["name"], a["lo"])] if isinstance(v, int) and v > a["lo"]}
                for call in self.calls:
                    for how, y in self.handed(call, usual, last, own["of"], new):
                        yield ("offer", call, how, build), [make, *between, step, y]
                        if smaller:
                            yield ("offer", call, how, build, "half"), [{**make, "a": {**make["a"], **smaller}}, *between, step, y]

    def steps(self, f):
        return until(f.program, dict(zip(("max_step", "max_at"), f.at)))["steps"]

    def usual(self, finds):
        seen = collections.defaultdict(list)
        for g in finds:
            for z in (z for s in g.program["steps"] for z in leaves(s)):
                for k, v in z["a"].items():
                    v = first(v)
                    if not isinstance(v, dict) and v not in seen[z["c"], k] and len(seen[z["c"], k]) < SEEN_VALUES:
                        seen[z["c"], k].append(v)
        return seen

    def pay(self, cost, making):
        with self.sums.lock:
            self.sums["paid"] += cost
            self.sums["making"] += cost * bool(making)

    def reserve(self, cost, money, sure=False, making=False):
        with self.sums.lock:
            fits = self.sums["making"] + cost <= self.purse if making else self.sums["paid"] + cost <= (money if sure else min(money, self.sums["open"]))
            self.sums["paid"] += cost * fits
            self.sums["making"] += cost * fits * bool(making)
            return fits

    def ratio(self, best, calls):
        return max((c["max"] / best[n] for n, c in calls.items() if n in best), default=0)

    def visit(self, r, f, finds, share, money, making=False):
        steps, seen = self.steps(f), self.usual(finds)
        maker = making and self.maker(r, steps)
        if making and not maker:
            return False
        end, counts = len(steps) - 1, [count(z) for z in steps]
        full = counts.index(max(counts)) + 1 if max(counts) > REPEATED_CALLS else 0
        own = {0: f.spent, full: f.spent if not full else f.cost + f.spent / 10, end: min(f.spent, f.cost * counts[-1])}
        places = [k for k, v in sorted(own.items()) if k <= end and (k or CAP_MARGIN * v < share)] or [end]
        at = places[0] if r.random() < 0.5 else r.choice(places)
        front, price = steps[:at], own[at]
        if maker:
            front, make, rest, made = maker
            at, price = json.dumps(make), f.cost + max(0, f.spent - f.cost) * sum(map(count, [make, *rest])) / sum(counts)
        cap, state = int(CAP_MARGIN * price + TRY_SLACK), named(front)
        reach = CAP_MARGIN * (max(0, f.spent - f.cost) if maker else f.spent) * (len(front) > 0 and not self.e.keeper.has(state))
        share = self.purse / MAKER_VISITS if maker else share
        if reach > (share if maker else money / RERUN_CAP_FACTOR / 2):
            return False
        share = max(share, reach)
        rows = [*self.making(r, make, rest, seen), *self.offers(front, make, rest, finds, made)] if maker else self.late(r, steps[-1], finds, seen) if at == end and end else self.early(r, steps[at:], seen)
        objects = maker and [name for name, *_ in self.s.objects[make["c"]]]
        offered = maker and ("offer", json.dumps([make["c"], {k: v for k, v in make["a"].items() if k not in objects}], sort_keys=True))
        place = lambda key: offered if key[0] == "offer" else (f.text, at)
        rows = sorted(((key, tail) for key, tail in rows if (*place(key), key) not in self.tried), key=lambda t: (-self.weight(t[0]), r.random()))
        again_cap, best = RERUN_CAP_FACTOR * cap, {n: l[0].cost for n, l in self.e.finds().items()}
        left, fitting = min(share, (self.purse - self.sums["making"] if maker else money - self.sums["paid"] - again_cap) - reach), []
        for row in rows:
            own_cap = int(CAP_MARGIN * (price - f.cost + best.get(row[0][1], 0)) + TRY_SLACK) if row[0][0] == "offer" else cap
            if own_cap <= left and len(fitting) < TRIES_PER_ASK:
                left -= own_cap
                fitting.append((row, own_cap))
        rows, caps = [row for row, _ in fitting], [own_cap for _, own_cap in fitting]
        cost = reach + sum(caps)
        if not rows or not self.reserve(cost, money - again_cap, making=maker):
            return False
        spent = 0

        def ask(tails, caps):
            nonlocal spent
            a = self.e.ask({"steps": front, "digest": "none", "only": COST_FIELDS, "tries": [{**tail, "digest": "none", "max_ins": int(cap)} for tail, cap in zip(tails, caps)]}, reach + sum(caps) + TRY_SLACK, state=state)
            spent += a["spent"] if a else 0
            return a if a and not a.get("stopped") else None

        a = ask([{"steps": tail} for _, tail in rows], caps)
        gains, again = [(key, 0) for key, _ in rows], []
        if a:
            for i, ((key, tail), t) in enumerate(zip(rows, a["tries"])):
                rise = self.ratio(best, most_expensive(t)) if t.get("ok") else 0
                if key[0] == "own" and key[2] in self.options[key[1]] and t.get("ok"):
                    for n, c in most_expensive(t).items():
                        if n in best and c["max"] >= ALTERNATIVE_COST_SHARE * best[n] and c["max"] > self.others[n].get(key[1:], (0,))[0]:
                            self.e.journal.tell("other", n, key[1:], c["max"], [*front, *tail])
                if t.get("cut"):
                    inner = {n + PART_SEPARATOR + p: c for n, l in t.get("whole", {}).items() for p, c in l.items()}
                    far = self.ratio(best, {n: c for n, c in {**t["calls"], **inner}.items() if [c["max_step"], c["max_at"]] == t["cut"]})
                    rise = max(rise, far)
                    if far > 0.7:
                        again.append((far, i, until({"steps": tail}, dict(zip(("max_step", "max_at"), t["cut"])))))
                gains[i] = key, max(0, min(1, math.log10(rise))) if rise else 0
        self.pay(spent - cost, maker)
        again.sort(key=lambda x: -x[0])
        for _, i, tail in [x for k, x in enumerate(again) if not k or rows[x[1]][0][0] == "offer"]:
            more = min(again_cap, max(money - self.sums["paid"], self.purse - self.sums["making"] if maker else 0))
            if more > caps[i] and (maker or self.reserve(more, money, True)):
                spent = 0
                ask([tail], [more])
                self.pay(spent - more * (not maker), maker)
        self.sums.add("tries", len(rows))
        self.sums.add("better", sum(g > 0.02 for _, g in gains))
        self.sums.add("gained by visit", 0 if maker else max(g for _, g in gains))
        self.e.journal.read()
        least_cost = EXPENSIVE_PART_SHARE * max(best.values())
        if any(l[0].cost > SLIGHTLY_MORE * max(least_cost, best.get(n, 0)) for n, l in self.e.finds().items()):
            with self.sums.lock:
                self.sums["open"] = max(self.sums["open"], self.sums["paid"] + money * OPEN_MONEY_SHARE)
        for where in {place(key) for key, _ in gains}:
            self.e.journal.tell("edits", where, [(key, gain) for key, gain in gains if place(key) == where])
        return bool(a) or not maker

    def near(self, r, group):
        before, body, last = group
        i, call = r.randrange(len(body)), r.choice([n for n in (*self.calls, *self.s.build) if n != last["c"]])
        step, how = self.drawn(r, call, collections.defaultdict(lambda: True), True), r.randrange(4)
        if how == 0:
            return [step] if r.random() < 0.5 else [], body, last
        return before, [*body[:i], *([step] if how < 3 else []), *body[i + (how > 1):]], last

    def groups(self, r, f, share, money):
        steps, small = self.steps(f), share / GROUP_ASKS / GROUPS_PER_ASK
        best, spent, rated, known = {n: l[0].cost for n, l in self.e.finds().items()}, 0, [], set()
        moved, gain, drawn, size = False, 0, 0, FIRST_GROUPS
        if len({*self.calls, *self.s.build} - {leaves(steps[-1])[-1]["c"]}) < 2:
            self.sums.add("groups", -share)
            return moved

        def ask(tails, cap, end):
            nonlocal spent
            most = cap * len(tails) + TRY_SLACK
            if spent + most > end or not self.reserve(most, money):
                return []
            a = self.e.ask({"steps": [], "digest": "none", "only": [*COST_FIELDS, "sent"], "tries": [{"steps": tail, "digest": "none", "max_ins": int(cap)} for tail in tails]}, most)
            self.pay((a["spent"] if a else 0) - most, False)
            spent += a["spent"] if a else 0
            return [most_expensive(t) and (t, {n: c["max"] for n, c in most_expensive(t).items()}) if t.get("ok") else None for t in a["tries"]] if a and not a.get("stopped") else []

        tries = lambda x, rounds: [*x[0], {"n": rounds, "s": x[1]}, x[2]]
        sent = lambda t: sum(z.get("sent", 0) or z.get("calls", 0) for z in t["steps"])
        for _ in range(GROUP_ASKS ** 2):
            some = [x for x in (self.near(r, r.choice(self.good)[1]) if self.good and r.random() < NEAR_SHARE else self.group(r, steps) for _ in range(size)) if 1 < len(x[1]) <= TOGETHER_STEPS and (text := json.dumps(x)) not in known and not known.add(text)]
            got = ask([tries(x, GROUP_ROUNDS[0]) for x in some], small, share / 2) if some else []
            if not got:
                break
            moved, drawn = True, drawn + len(some)
            size = max(1, min(GROUPS_PER_ASK, int((share / 2 - spent) / max(1, spent / drawn))))
            looks, again = [(cost, cost / max(1, sent(t[0])), n, i) for i, t in enumerate(got) if t for n, cost in t[1].items() if n in best and caller(n) == some[i][2]["c"]], {}
            for by in (0, 1):
                for n in {t[2] for t in looks}:
                    again |= dict.fromkeys(t[3] for t in sorted((t for t in looks if t[2] == n), key=lambda t: -t[by])[:GROUPS_GROWN])
            for i, many in zip(again, ask([tries(some[i], GROUP_ROUNDS[1]) for i in again], small, share / 2) if again else ()):
                x, few = some[i], got[i]
                if many and not many[0].get("stopped"):
                    each_sent = max(1, sent(many[0]) - sent(few[0]))
                    each = max(1, (many[0]["spent"] - few[0]["spent"]) / (GROUP_ROUNDS[1] - GROUP_ROUNDS[0]))
                    ways = [(cost - few[1].get(n, 0), n) for n, cost in many[1].items() if n in best and cost > (1 + (GROUP_ROUNDS[1] / GROUP_ROUNDS[0] - 1) / 2) * few[1].get(n, 0) and few[1].get(n, 0) and caller(n) == x[2]["c"]]
                    rated += [(more / each_sent * self.grown.get(json.dumps(x), 1), more / (GROUP_ROUNDS[1] - GROUP_ROUNDS[0]), each, n, x) for more, n in ways]
            for n in {t[3] for t in rated}:
                self.good += [(t[0], t[4]) for t in sorted((t for t in rated if t[3] == n), key=lambda t: -t[0])[:GROUPS_GROWN]]
            self.good = list({json.dumps(t[1]): t for t in sorted(self.good, key=lambda t: t[0])}.values())[-GROUPS_KEPT:]
        chosen = {}
        for by in (0, 1):
            for n in dict.fromkeys(t[3] for t in rated):
                for t in sorted((t for t in rated if t[3] == n and json.dumps(t[4]) not in self.grown), key=lambda t: -t[by])[:GROUPS_GROWN]:
                    chosen.setdefault(json.dumps(t[4]), t)
        for _, more, each, n, x in sorted(chosen.values(), key=lambda t: t[2] * best[t[3]] / t[1]):
            most = min([LARGEST_GROUP, *(a["hi"] + 1 for z in x[1] for a in self.s.calls[z["c"]]["args"] if a["kind"] == "id" and isinstance(z["a"][a["name"]], dict))])
            rounds = min(most, max(GROUP_ROUNDS[1], 2 ** math.ceil(math.log2(4 * best[n] / more))))
            for t in ask([tries(x, rounds)], CAP_MARGIN * each * rounds + TRY_SLACK, share):
                cost = t[1].get(n, 0) if t else 0
                self.grown[json.dumps(x)] = min(1, cost / more / rounds)
                self.good = sorted(((rate * self.grown[json.dumps(x)] if y == x else rate, y) for rate, y in self.good), key=lambda t: t[0])
                self.sums.add("better", cost > SLIGHTLY_MORE * best[n])
                gain = max(gain, min(1, math.log10(cost / best[n])) if cost > SLIGHTLY_MORE * best[n] else 0)
        self.sums.add("groups", spent - share)
        self.sums.add("gained by group", gain)
        self.e.journal.read()
        return moved

    def allowed(self, held, money):
        with self.sums.lock:
            fits = self.sums["gained by group"] > 0 or self.sums["groups"] + held <= UNPROVED_SHARE * money
            self.sums["groups"] += held * fits
            return fits

    def often(self, kind, share):
        spent = self.sums["groups"] if kind == "group" else self.sums["paid"] - self.sums["groups"]
        return (VISIT_PRIORS[kind] + self.sums["gained by " + kind]) / (1 + max(0, spent) / share)

    def work(self, money):
        idle, self.sums["open"] = 0, max(self.sums["open"], money * OPEN_MONEY_SHARE)
        self.purse = min(max(MAKER_SHARE * money, LEAST_MAKER_SHARE * self.e.budget), max(0, self.e.budget - self.e.spent))
        while idle < IDLE_VISITS:
            with self.sums.lock:
                self.sums["turn"] += 1
                turn = int(self.sums["turn"])
            r = random.Random(f"combine/{self.seed}/{turn}")
            self.e.journal.read()
            finds = self.e.finds()
            least = min(NEGLIGIBLE_COST, SMALL_COST_SHARE * max((l[0].cost for l in finds.values()), default=0))
            found = {t: l for t, l in finds.items() if l[0].cost > least and l[0].at}
            if not found:
                return
            order = sorted(found, key=lambda t: found[t][0].spent)
            worth = [(found[t][0].cost / found[t][0].spent ** 0.5) ** 0.7 for t in order]
            finds, share = list({l[0].text + str(l[0].at): l[0] for l in found.values()}.values()), money / VISIT_DIVISOR / 2
            cheapest = lambda l: min((f for f in l if f.cost > 0.9 * l[0].cost), key=lambda f: f.spent)
            tuned, gained, still = 0, 0, 0 if r.random() < MAKER_SHARE or money <= 0 else IDLE_TUNINGS
            target = r.choice(order)
            f = cheapest(found[target])
            while still < IDLE_TUNINGS and self.visit(r, f, finds, share, money, True):
                old, f = f, cheapest(self.e.finds().get(target, found[target]))
                better = f.cost > SLIGHTLY_MORE * old.cost
                tuned, gained, still = tuned + 1, gained + better, 0 if better else still + 1
            target = max(order, key=lambda t: worth[order.index(t)]) if turn == 1 else r.choices(order, worth)[0]
            kind = "group" if not tuned and turn > 1 and r.random() < self.often("group", share) / (self.often("group", share) + self.often("visit", share)) else "visit"
            proved = self.sums["gained by group"] > 0
            held, kinds = share if proved else UNPROVED_SHARE * money / UNPROVED_LOOKS, [] if tuned else ["group"] if kind == "group" else ["visit", "group"]
            moved = False
            for kind in kinds:
                moved = moved or (self.visit(r, cheapest(found[target]), finds, share, money) if kind == "visit" or not self.allowed(held, money) else self.groups(r, cheapest(found[target]), held, money))
            idle = 0 if gained or moved else idle + 1
