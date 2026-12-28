from __future__ import annotations

import collections
import json
import math
import random

from engine import COSTS, INNER, PART, Shared, bounds, caller, count, dearest, is_object, until

MOST, RERUN, PASS, SEEN, SOME, IDLE, GROUP, FITS, OTHERS, NEAR, MANY, PAIRS, PORTION, PAYS, SIZES, FIRST, CLIMB, WAVE = 64, 5, 5, 8, 2, 20, 3, 12, 3, 0.5, 1000, 60, 0.35, 1.05, (4, 64, 512, 2048), 2, 5, 8
PRIOR = {"top": 0.3, "front": 0.2, "before": 0.2, "both": 0.2, "all": 0.05, "next": 0.05}


def leaves(step):
    return [z for s in step["s"] for z in leaves(s)] if "s" in step else [step]


def swapped(step, old, new):
    return {**step, "s": [swapped(z, old, new) for z in step["s"]]} if "s" in step else new if step is old else step


def replaced(step, call, name, v):
    if "s" in step:
        return {**step, "s": [replaced(z, call, name, v) for z in step["s"]]}
    return {**step, "a": {**step["a"], name: v}} if step["c"] == call else step


def sizes(steps):
    return sorted({n for s in steps for z in [s, *leaves(s)] for v in [z, *z.get("a", {}).values()] if isinstance(v, dict) for n in [v.get("n", 1)] if n > 1})


def some(r, l):
    return r.sample(l, min(SOME, len(l)))


def first(v):
    return {k: x for k, x in v.items() if k in ("b", "n", "e")} if isinstance(v, dict) and "n" in v else v["b"] if isinstance(v, dict) else v


class Combine:
    def __init__(self, engine, seed):
        self.e, self.s, self.seed = engine, engine.schema, seed
        self.sums, self.moves, self.tried = Shared({"turn": 0, "paid": 0, "tries": 0, "better": 0, "open": 0}), {}, set()
        self.others, self.kept = collections.defaultdict(dict), {}
        engine.journal.on.update(edits=self.learn, other=self.another)
        self.options = {n: {a["name"] for a in c["args"] if a["kind"] == "choice"} for n, c in self.s.calls.items()}
        self.calls = [n for n, c in self.s.calls.items() if not c.get("auto") and n not in self.s.build and n not in self.s.outside]

    def learn(self, place, rows):
        for key, gain in rows:
            for k in {key, key[:GROUP]}:
                n, sum_ = self.moves.get(k, (0, 0))
                self.moves[k] = n + 1, sum_ + gain
            self.tried.add((*place, key))

    def another(self, target, option, cost, steps):
        if cost > self.others[target].get(option, (0,))[0]:
            self.others[target][option] = cost, steps

    def alternatives(self):
        l = {t: sorted(v.values(), key=lambda x: -x[0])[:OTHERS] for t, v in self.others.items() if v}
        top = sorted(l, key=lambda t: -l[t][0][0])[:SEEN]
        return [(t, cost, {"steps": steps, "digest": "none"}) for t in top for cost, steps in l[t]]

    def weight(self, key):
        n, gain = self.moves.get(key, (0, 0))
        m, more = self.moves.get(key[:GROUP], (0, 0))
        return (gain + (PRIOR.get(key[0], 0.1) + more) / (1 + m)) / (1 + n)

    def values(self, r, call, a, seen):
        if a["kind"] == "choice":
            return range(len(a["options"]))
        if a.get("options"):
            return [[v] for v in range(len(a["options"]))]
        if a["kind"] == "list":
            return [[], *some(r, seen[call, a["name"]])]
        lo, hi = bounds(a)
        return list(dict.fromkeys([lo, min(hi, lo + 1), hi, *some(r, [v for v in self.s.limits if lo < v < hi]), *some(r, seen[call, a["name"]])]))

    def fitting(self, r, steps, seen):
        own = [z for s in steps for z in leaves(s)]
        calls = [c for c in sorted({z["c"] for z in own}) if c in self.calls and sum(not is_object(a) for a in self.s.calls[c]["args"]) > 1]
        counts = sizes(steps)
        for _ in range(FITS * bool(calls)):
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

    def variants(self, r, step, seen):
        yield (), step
        for a in self.s.calls[step["c"]]["args"]:
            if not is_object(a):
                for v in self.values(r, step["c"], a, seen):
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
        return {"as it was": y["a"], "own numbers": mine, "same names": both}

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
            a = self.e.ask({"steps": [], "digest": "none", "only": [*COSTS, "sent"], "tries": [{"steps": [*formed(helper, n), self.shaped(shape, n)], "digest": "none", "max_ins": int(cap)} for helper, shape in pairs]}, cap * len(pairs) + 1e7)
            out = []
            for pair, t in zip(pairs, a["tries"] if a else ()):
                calls = {**t["calls"], **{call + INNER + part: c for call, parts in t.get("whole", {}).items() for part, c in parts.items()}} if t.get("stopped") else dearest(t) if t.get("ok") else {}
                cost = max((c["max"] for target, c in calls.items() if caller(target) == pair[1][0] and c["max_step"] == (pair[0] is not None)), default=0) if t.get("ok") else 0
                if cost:
                    out.append((pair, cost, cost / max(1, sum(s.get("sent", 0) for s in t["steps"]))))
            return out

        def run(pairs, most, n=SIZES[0], cap=money / 1000):
            cheap, dear, out = [], [], []
            for pair in pairs:
                (dear if guess.get(text(pair), 0) > cap else cheap).append(pair)
            jobs = [([pair], n, min(money / 8, 2 * guess[text(pair)]), min(money / 4, guess[text(pair)])) for pair in dear]
            jobs += [(cheap[i:i + MOST], n, cap, max(4 * cap, sum(guess.get(text(pair), 0) for pair in cheap[i:i + MOST]))) for i in range(0, len(cheap), MOST)]
            while jobs:
                wave, left = [], most - paid()
                while jobs and len(wave) < WAVE:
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
            for _ in range(CLIMB):
                ways = list(nearby(pair))
                r.shuffle(ways)
                ways.sort(key=lambda x: -known.get((pair[1][0], json.dumps(x[0])), 0))
                guess.update((text(way), cost * max(1, more)) for _, more, way in ways)
                best = max(run([way for *_, way in ways], end), key=lambda x: x[2], default=(pair, 0, 0))
                if best[2] < PAYS * at:
                    break
                pair, cost, at = best
            return pair, cost, at

        def grow(rows, most):
            last, now, before = {text(pair): cost for pair, cost, _ in rows}, [pair for pair, *_ in rows], SIZES[0]
            for n in SIZES[1:]:
                guess.update((text(pair), last[text(pair)] * n / before) for pair in now)
                got = {text(pair): cost for pair, cost, _ in run(now, most, n, 0)}
                now = [pair for pair in now if got.get(text(pair), 0) >= NEAR * guess[text(pair)]]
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
                    for x in sorted((x for x in rows if x[0][1][0] == call and x[at] > PAYS * usual), key=lambda x: x[at]):
                        best[json.dumps(x[0][1] if x[0][0] and x[0][0][0] is None else x[0])] = x
                    chosen += [(i, x) for i, x in enumerate(sorted(best.values(), key=lambda x: -x[at])[:FIRST])]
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
        fine, uses = [x[0][1] for x in plain if x[1] <= money / 1000], {call: {of for _, of, _ in self.s.objects[call]} for call in self.calls}
        larger(run(mixed([(helper, shape) for helper, of in self.helpers(r) for shape in fine if of is None or of in uses[shape[0]] and not shape[2]]), 0.4 * money), 0.65 * money)
        pairs, dear = [], set()
        for (_, (call, along, change)), cost, _ in plain:
            for both in self.doubled(call) if not change else ():
                l = [alone.get(json.dumps((call, along, {name: v})), 0) for name, v in both.items()]
                cost = l[0] * l[1] / alone[json.dumps((call, along, {}))]
                twice = cost > money / 1000 and ((call, json.dumps(both)) in dear or cost <= 2 * max(l))
                if cost and not twice:
                    dear.add((call, json.dumps(both)))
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
        yield from self.fitting(r, steps, seen)
        modes, options = list(self.modes(r, seen)), list(self.everywhere(r, steps, seen, lambda a: a["kind"] == "choice"))
        for key, new in modes:
            yield ("front", *key), [new, *steps]
        for key, change in self.everywhere(r, steps, seen):
            yield ("all", *key), change(steps)
        both = [(x, y) for x in modes if len(x[0]) > 1 for y in options]
        for (key, new), (own, change) in r.sample(both, min(PAIRS, len(both))):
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

    def steps(self, f):
        return until(f.program, dict(zip(("max_step", "max_at"), f.at)))["steps"]

    def usual(self, finds):
        seen = collections.defaultdict(list)
        for g in finds:
            for z in (z for s in g.program["steps"] for z in leaves(s)):
                for k, v in z["a"].items():
                    v = first(v)
                    if not isinstance(v, dict) and v not in seen[z["c"], k] and len(seen[z["c"], k]) < SEEN:
                        seen[z["c"], k].append(v)
        return seen

    def reserve(self, cost, money, sure=False):
        with self.sums.lock:
            fits = self.sums["paid"] + cost <= (money if sure else min(money, self.sums["open"]))
            self.sums["paid"] += cost * fits
            return fits

    def ratio(self, best, calls):
        return max((c["max"] / best[n] for n, c in calls.items() if n in best), default=0)

    def visit(self, r, f, finds, share, money):
        steps, seen = self.steps(f), self.usual(finds)
        end, counts = len(steps) - 1, [count(z) for z in steps]
        full = counts.index(max(counts)) + 1 if max(counts) > MANY else 0
        own = {0: f.spent, full: f.spent if not full else f.cost + f.spent / 10, end: min(f.spent, f.cost * counts[-1])}
        places = [k for k, v in sorted(own.items()) if k <= end and (k or 1.3 * v < share)] or [end]
        at = places[0] if r.random() < 0.5 else r.choice(places)
        cap, state = int(1.3 * own[at] + 1e7), ("edits", json.dumps(steps[:at]))
        reach = 1.3 * f.spent * (at > 0 and not self.e.keeper.has(state))
        if reach > money / RERUN / 2:
            return False
        share = max(share, reach)
        rows = self.late(r, steps[-1], finds, seen) if at == end and end else self.early(r, steps[at:], seen)
        rows = sorted(((key, tail) for key, tail in rows if (f.text, at, key) not in self.tried), key=lambda t: (-self.weight(t[0]), r.random()))
        rows = rows[:min(MOST, int(share / cap))]
        rows = rows[:max(0, int((money - self.sums["paid"] - reach) / cap - RERUN))]
        cost = reach + cap * len(rows)
        if not rows or not self.reserve(cost, money - RERUN * cap):
            return False
        best, spent = {n: l[0].cost for n, l in self.e.finds().items()}, 0

        def ask(tails, cap):
            nonlocal spent
            a = self.e.ask({"steps": steps[:at], "digest": "none", "only": COSTS, "tries": [{**tail, "digest": "none", "max_ins": int(cap)} for tail in tails]}, reach + cap * len(tails) + 1e7, state=state)
            spent += a["spent"] if a else 0
            return a if a and not a.get("stopped") else None

        a = ask([{"steps": tail} for _, tail in rows], cap)
        gains, again = [(key, 0) for key, _ in rows], []
        if a:
            for i, ((key, tail), t) in enumerate(zip(rows, a["tries"])):
                rise = self.ratio(best, dearest(t)) if t.get("ok") else 0
                if key[0] == "own" and key[2] in self.options[key[1]] and t.get("ok"):
                    for n, c in dearest(t).items():
                        if n in best and c["max"] >= NEAR * best[n] and c["max"] > self.others[n].get(key[1:], (0,))[0]:
                            self.e.journal.tell("other", n, key[1:], c["max"], [*steps[:at], *tail])
                if t.get("cut"):
                    inner = {n + INNER + p: c for n, l in t.get("whole", {}).items() for p, c in l.items()}
                    far = self.ratio(best, {n: c for n, c in {**t["calls"], **inner}.items() if [c["max_step"], c["max_at"]] == t["cut"]})
                    rise = max(rise, far)
                    if far > 0.7:
                        again.append((far, i, until({"steps": tail}, dict(zip(("max_step", "max_at"), t["cut"])))))
                gains[i] = key, max(0, min(1, math.log10(rise))) if rise else 0
        self.sums.add("paid", spent - cost)
        for _, _, tail in sorted(again, reverse=True)[:1]:
            if self.reserve(RERUN * cap, money, True):
                spent = 0
                ask([tail], RERUN * cap)
                self.sums.add("paid", spent - RERUN * cap)
        self.sums.add("tries", len(rows))
        self.sums.add("better", sum(g > 0.02 for _, g in gains))
        self.e.journal.read()
        dear = PART * max(best.values())
        if any(l[0].cost > PAYS * max(dear, best.get(n, 0)) for n, l in self.e.finds().items()):
            with self.sums.lock:
                self.sums["open"] = max(self.sums["open"], self.sums["paid"] + money * PORTION)
        self.e.journal.tell("edits", (f.text, at), gains)
        return True

    def work(self, money):
        idle, self.sums["open"] = 0, max(self.sums["open"], money * PORTION)
        while idle < IDLE:
            with self.sums.lock:
                self.sums["turn"] += 1
                turn = int(self.sums["turn"])
            r = random.Random(f"combine/{self.seed}/{turn}")
            self.e.journal.read()
            found = {t: l for t, l in self.e.finds().items() if l[0].cost > 1000 and l[0].at}
            if not found:
                return
            order = sorted(found, key=lambda t: found[t][0].spent)
            worth = [(found[t][0].cost / found[t][0].spent ** 0.5) ** 0.7 for t in order]
            target = max(order, key=lambda t: worth[order.index(t)]) if turn == 1 else r.choices(order, worth)[0]
            f = min((f for f in found[target] if f.cost > 0.9 * found[target][0].cost), key=lambda f: f.spent)
            idle = 0 if self.visit(r, f, list({l[0].text + str(l[0].at): l[0] for l in found.values()}.values()), money / PASS / 2, money) else idle + 1
