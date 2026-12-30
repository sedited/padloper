from __future__ import annotations

import collections
import functools
import itertools
import json
import math
import random
import time

from engine import COST_FIELDS, bounds, names

PART_FIELDS = [*COST_FIELDS, "sent"]
REPEAT_COUNTS, ROUGH_REPEATS, MIDDLE_REPEATS, RATE_REPEATS = (1, 2, 3, 4, 6, 8, 12, 16, 24, 32, 48, 64, 128, 256), 64, 1024, 3
PART_TRY_CAP, PARTS_PER_ASK = 3e9, 24
LOOKING_BUDGET, BEAM_WIDTH, FORMS_LOOKED_AT, LONGEST_FORM, STARTING_REPEATS, STARTING_FORMS = 2e11, 4, 240, 40, 4, 8
KINDS_FOLLOWED, LATEST_FORMS, REFUSED_PER_CALL = 3, 3, 12
LEAST_STEP_GAIN, MENDING_GAIN = 1.005, 1.1
HELD_COST_SHARE, EQUAL_VALUE_SHARE = 0.9, 0.95
MATCHED_STEPS, MATCHED_FORMS, WAKING_GAIN = 2, 12, 10
WAKING_TIME_SHARE, FIRST_LOOK_SHARE, FRONT_TIME_SHARE, ENDING_TIME_SHARE = 0.35, 0.7, 0.15, 0.4
DROPPED_STEPS, PAIRWISE_FORM_LENGTH, WRITTEN_OUT_STEPS, NUMBER_REACH = 3, 14, 24, 3
RAISERS_PER_METER, MIXED_PARTS = 3, 3
GROUP_REPEATS, GROUP_TRY_CAP, GROUP_TIME_SHARE = ((16, 64), (4, 16)), 1e9, 0.7
SETUPS_DRAWN, OBJECTS_DRAWN, STARTS_PER_CALL, MOST_STARTS, GROUPS_COMPARED, MOST_WAYS = 128, 3, 3, 64, 48, 32
FRONT_HEIGHTS, USUAL_FRONT_HEIGHT = (0.5, 0.75, 0.9, 0.97, 0.995), 0.97


def text(steps):
    return json.dumps(steps, sort_keys=True)


def unlike(forms):
    return list({text(f): f for f in forms}.values())


def inside(steps):
    return [{**s, "s": inside(s["s"])} if "s" in s else {**s, "a": {k: {**v, "k": [0, *v.get("k", [])]} if isinstance(v, dict) and "b" in v else v for k, v in s["a"].items()}} for s in steps]


def written(steps):
    return [l for s in steps for l in (written(s["s"]) if "s" in s else [{"c": s["c"], "a": s["a"], "n": s.get("n", 1)}])]


def one_by_one(form):
    return [{**z, "n": 1} for z in form for _ in range(z["n"])] if sum(z["n"] for z in form) <= WRITTEN_OUT_STEPS else form


def put(steps, i, step):
    return [*steps[:i], step, *steps[i + 1:]]


class Parts:
    def __init__(self, engine, schema):
        self.e, self.s, self.until, self.front, self.times = engine, schema, float("inf"), [], REPEAT_COUNTS
        self.end, self.joined, self.moving = schema.finish, set(), set()
        self.calls = [n for n in schema.calls if n not in schema.outside and n not in schema.build and n != self.end[0]["c"]]
        self.single = [{"c": n, "a": a, "n": 1} for n in self.calls for a in [{}, *({o["name"]: k} for o in schema.calls[n]["args"] if o.get("options") and o["kind"] != "list" for k in range(1, len(o["options"])))]]
        self.near = self.single + [{**z, "a": {**z["a"], a["name"]: v}} for z in self.single for a in self.numbers(z) for v in (1, 2) if a["lo"] <= v <= a["hi"]]

    def late(self):
        return time.time() > self.until

    def numbers(self, step):
        return [a for a in self.s.calls[step["c"]]["args"] if a["kind"] == "int" and not a.get("options")]

    def values(self, forms, cost=PART_TRY_CAP, group=PARTS_PER_ASK, call=None, front=None, each=1, read=None):
        read = read or functools.partial(self.value, call=call)

        def run(some):
            if self.late():
                return [(0, 0)] * len(some)
            tries = [{"steps": [*(self.front if front is None else front), *f, *self.end], "digest": "none", "max_ins": int(cost), "only": PART_FIELDS} for f in some]
            a = self.e.ask({"steps": [], "digest": "none", "tries": tries}, cost)
            return [read(x) for x in a["tries"]] if a and len(a.get("tries", ())) == len(some) else [(0, 0)] * len(some)
        return [v for part in self.e.map(run, [forms[i:i + group] for i in range(0, len(forms), group)], each) for v in part]

    def work(self, a):
        if not a.get("ok") or a.get("stopped") or a["odd"] or any(s["skipped"] for s in a["steps"]):
            return 0, 0
        return tuple(sum(s[k] for s in a["steps"]) for k in ("ins", "sent"))

    def value(self, a, call=None):
        ins, sent = self.work(a)
        return (ins / sent, a["calls"].get(call, {}).get("max", 0) if call else ins) if sent else (0, 0)

    def often(self, forms):
        got = self.values([[{"n": n, "s": f}] for f in forms for n in self.times])
        rows = [[(v, n) for (v, _), n in zip(got[i * len(self.times):], self.times)] for i in range(len(forms))]
        return [(*max(row), next(n for v, n in row if v >= EQUAL_VALUE_SHARE * max(row)[0])) for row in rows]

    def turns(self, programs):
        out = {}
        for steps in programs:
            some = []
            for s in [*steps, *self.end]:
                if self.end[0]["c"] not in names(s):
                    some.append(s)
                    continue
                for f in (some, some + [x for x in s.get("s", ()) if self.end[0]["c"] not in names(x)]):
                    f = written(f)
                    if f and len(f) <= LONGEST_FORM and all(self.fits(z) for z in f):
                        out[text(f)] = f
                some = []
        return list(out.values())

    def fits(self, step):
        args = {a["name"]: a for a in self.s.calls[step["c"]]["args"]} if step["c"] in self.calls else None
        return args is not None and all(k in args and (not args[k].get("options") or isinstance(v, int) and v < len(args[k]["options"])) for k, v in step["a"].items())

    def refused(self, programs):
        def ran(f):
            a, out = self.e.ask({"steps": [*f, *self.end], "digest": "none"}, PART_TRY_CAP), []
            if not a or a.get("stopped") or a["odd"]:
                return out
            first = {z["c"]: len(f) for z in f}
            for i, (z, x) in enumerate(zip(f, a["steps"])):
                if x["skipped"] < z["n"]:
                    first[z["c"]] = min(first[z["c"]], i)
            for c, i in first.items():
                at = i if i < len(f) else next(i for i, z in enumerate(f) if z["c"] == c)
                out.append((a["calls"].get(c, {}).get("max", 0) if i < len(f) else -1, c, [*f[:at], {**f[at], "n": 1}]))
            return out
        self.alone = {c for l in self.e.map(ran, [[z] for z in self.single]) for v, c, _ in l if v >= 0}
        out = collections.defaultdict(list)
        for v, c, f in sorted((x for l in self.e.map(ran, self.turns(programs)) for x in l), key=lambda x: (-x[0], len(x[2]))):
            if c not in self.alone and len(out[c]) < REFUSED_PER_CALL and (v >= 0 or not out[c] or out[c][0][0] < 0):
                out[c].append((v, f))
        return out

    def shorter(self, form):
        def cost(f):
            a = self.e.ask({"steps": [*f, *self.end], "digest": "none"}, PART_TRY_CAP)
            return a["calls"].get(form[-1]["c"], {}).get("max", 0) if a and not a.get("stopped") and a["steps"][len(f) - 1]["skipped"] < 1 else 0
        least, going = HELD_COST_SHARE * cost(form), True
        while least and going:
            going = False
            for i in reversed(range(len(form) - 1)):
                n = form[i]["n"]
                for f in [form[:i] + form[i + 1:], *(put(form, i, {**form[i], "n": m}) for m in sorted({n // 2, n - 1} - {0}) if n > 1)]:
                    if cost(f) >= least:
                        form, going = f, True
                        break
                if going:
                    break
        return form if least else None

    def simpler(self, form):
        form = one_by_one(form)
        call = form[-1]["c"]
        (_, whole), = self.values([form], call=call)
        while whole and len(form) > 1 and not self.late():
            for k, other in [(k, False) for k in range(DROPPED_STEPS, 0, -1)] + [(k, True) for k in (2, 1) if len(form) <= PAIRWISE_FORM_LENGTH]:
                cut = unlike([z for i, z in enumerate(form) if i not in some] for some in itertools.combinations(range(len(form) - 1), k))
                cut = unlike(put(f, i, z) for f in cut for i in range(len(f) - 1) for z in self.near) if other else cut
                got = [(v, ins, f) for f, (v, ins) in zip(cut, self.values(cut, call=call)) if ins and ins >= HELD_COST_SHARE * whole]
                if got:
                    most = max(ins for _, ins, _ in got)
                    whole = most if most > 2 * whole else whole
                    form = max((x for x in got if x[1] >= HELD_COST_SHARE * whole), key=lambda x: x[0])[2]
                    break
            else:
                break
        return form

    def changed(self, form):
        out = [[*form[:i], z, *form[i:]] for i in range(len(form) + 1) for z in self.single]
        out += [form[:i] + form[i + 1:] for i in range(len(form)) if len(form) > 1]
        out += [put(form, i, z) for i in range(len(form)) for z in self.single]
        out += [put(form, i, {**z, "n": n}) for i, z in enumerate(form) for n in {z["n"] * 2, z["n"] + 1, z["n"] - 1, z["n"] // 2} - {0, z["n"]}]
        for i, z in enumerate(form):
            for a in self.s.calls[z["c"]]["args"]:
                if a["kind"] == "id":
                    v = z["a"].get(a["name"], a["lo"])
                    other = {**z, "n": 1, "a": {**z["a"], a["name"]: {**v, "b": v.get("b", 0) + 1} if isinstance(v, dict) else v + 1}}
                    out += [put(form, i, {**other, "n": z["n"]}), [*form[:i], other, *form[i:]], [*form[:i + 1], other, *form[i + 1:]]]
                v = z["a"].get(a["name"], 0 if a.get("options") else a.get("lo"))
                if a["kind"] == "int" and isinstance(v, int):
                    lo, hi = bounds(a)
                    out += [put(form, i, {**z, "a": {**z["a"], a["name"]: w}}) for w in (range(lo, hi + 1) if a.get("options") else {lo, lo + 1, v - 1, v + 1, v * 2}) if lo <= w <= hi and w != v]
        return unlike(out + [[*form[:i], form[i + 1], form[i], *form[i + 2:]] for i in range(len(form) - 1)])

    def mended(self, form):
        return [put(form, i, {**z, "a": {**z["a"], a["name"]: v + d}}) for i, z in enumerate(form) for a in self.numbers(z) for v in [z["a"].get(a["name"], a["lo"])] if isinstance(v, int) for d in range(-NUMBER_REACH, NUMBER_REACH + 1) if d and a["lo"] <= v + d <= a["hi"]]

    def started(self, calls):
        tries = [[{**x, "n": n}, z] for n in range(1, STARTING_REPEATS + 1) for z in self.single if z["c"] in calls for x in self.single if x["c"] != z["c"]]
        out = collections.defaultdict(dict)
        for f, (v, _) in zip(tries, self.values(tries)):
            have = out[f[-1]["c"]]
            if v and len(have) < STARTING_FORMS:
                have.setdefault(text(f[0]["a"] | {"c": f[0]["c"]}), f)
        return {c: list(have.values()) for c, have in out.items() if have}

    def options(self, step):
        return [{**step["a"], a["name"]: k} for a in self.s.calls[step["c"]]["args"] if a["kind"] == "choice" for k in range(len(a["options"])) if k != step["a"].get(a["name"], 0)]

    def raised_numbers(self, step):
        return [a["name"] for a in self.numbers(step) if step["a"].get(a["name"], a["lo"]) != a["lo"]]

    def matched(self, form, old, reach=1, optional=False):
        more, out = sum(z["n"] for z in form) - sum(z["n"] for z in old), []
        for i, z in enumerate(form):
            other = self.options(z) if reach > 1 or optional else []
            for a in self.numbers(z):
                if reach > 1 and (z["c"], a["name"]) not in self.moving:
                    continue
                v = z["a"].get(a["name"], a["lo"])
                ways = [(z["a"], k * (more or 1)) for k in range(1, reach + 1)] + [(o, more) for o in other if more]
                out += [put(form, i, {**z, "a": {**x, a["name"]: v + d}}) for x, d in ways if isinstance(v, int) and a["lo"] <= v + d <= a["hi"]]
        return out

    def asleep(self, form):
        call, form = form[-1]["c"], one_by_one(form)
        others = [z for z in self.single if z["c"] != call]
        value, least, i = max(((v, cost, -i) for i, (v, cost) in enumerate(self.values([[*form, z] for z in others], call=call, each=self.e.jobs))), key=lambda x: (x[1], x[2] if x[0] else -math.inf), default=(0, 0, 0))
        return {"call": call, "last": others[-i], "least": least, "front": [form], "seen": set(), "rise": 0} if value else None

    def woken(self, x, each=1):
        call, last, least = x["call"], x["last"], x["least"]
        longer = [([*f[:i], z, *f[i:]], f) for f in x["front"] for i in range(len(f)) for z in self.single]
        longer = list({text(f): (f, old) for f, old in longer if text(f) not in x["seen"]}.values())
        matched = unlike(g for (f, old), (v, _) in zip(longer, self.values([[*f, last] for f, _ in longer], each=each)) if not v for g in self.matched(f, old, optional=not least))
        got = sorted(((v, f) for f, (_, v) in zip(matched, self.values([[*f, last] for f in matched], call=call, each=each)) if v), key=lambda x: -x[0])
        if got and least and got[0][0] >= WAKING_GAIN * least:
            cost, form = got[0]
            late = [[*form[:i], *form[i + 1:-1], {**z, "a": a}, form[-1]] for i, z in enumerate(form) if self.raised_numbers(z) for a in [z["a"], *self.options(z)]]
            return x, [form, *(f for f, (_, v) in zip(late, self.values([[*f, last] for f in late], call=call, each=each)) if v >= HELD_COST_SHARE * cost)]
        kinds = {}
        for _, f in got:
            kinds.setdefault(text(sorted([z["c"], *(z["a"].get(a["name"], 0) for a in self.s.calls[z["c"]]["args"] if a["kind"] == "choice")] for z in f)), f)
        most = got[0][0] if got else 0
        return {**x, "front": list(kinds.values())[:MATCHED_FORMS], "seen": x["seen"] | {text(f) for f, _ in longer}, "rise": most / (least or 1), "least": least or most}, []

    def waking(self, forms):
        begun, woken = time.time(), []
        end = begun + FIRST_LOOK_SHARE * (self.until - begun)
        looked = self.e.map(lambda f: (x := time.time() < end and self.asleep(f)) and self.woken(x, self.e.jobs), forms)
        got = [x for x in looked if x]
        for _ in range(1, MATCHED_STEPS):
            woken += [f for _, l in got for f in l]
            ready, got = sorted((x for x, l in got if x["rise"] and not l), key=lambda x: -x["rise"]), []
            for x in ready:
                if not self.late() and x["call"] not in {f[-1]["c"] for l in (woken, *(l for _, l in got)) for f in l}:
                    got.append(self.woken(x))
        return woken + [f for _, l in got for f in l]

    def step(self, front, seen, path):
        tries = list({text(f): (n, f, old) for _, n, old in front for f in self.changed(old) if text(f) not in seen}.values())
        one = self.values([[{"n": 1, "s": f}] for _, f, _ in tries])
        more = list({text(g): (n, g) for (n, f, old), a in zip(tries, one) if not a[0] and any(z["c"] in self.joined for z in f) for g in self.matched(f, old, NUMBER_REACH) if text(g) not in seen}.values())
        one += self.values([[{"n": 1, "s": f}] for _, f in more])
        tries = [(n, f) for n, f, _ in tries] + more
        seen |= {text(f) for _, f in tries}
        more = iter(self.values([[{"n": n, "s": f}] for (n, f), a in zip(tries, one) if n > 1 and a[0]]))
        many = [next(more) if n > 1 and a[0] else a for (n, _), a in zip(tries, one)]
        got = [(max(a[0], b[0]), f) for (_, f), a, b in zip(tries, one, many)]
        if max((v for v, _ in got), default=0) < MENDING_GAIN * path[-1][0]:
            more = unlike(g for (_, f), a in zip(tries, one) if not a[0] and not any(z["c"] in self.joined for z in f) for g in self.mended(f))
            got += [(v, f) for f, (v, _) in zip(more, self.values([[{"n": 1, "s": f}] for f in more]))]
        most = max((ins for _, ins in one), default=0)
        got = [f for v, f in sorted(got, key=lambda x: -x[0])[:max(BEAM_WIDTH ** 2, min(FORMS_LOOKED_AT, int(LOOKING_BUDGET / max(1, most * sum(self.times)))))] if v]
        new = {}
        for (v, n, fewer), f in sorted(zip(self.often(got), got), key=lambda x: -x[0][0]):
            new.setdefault(round(v), (v, n, f, fewer))
        new = list(new.values())[:BEAM_WIDTH]
        gain = new[0][0] / path[-1][0] if new else 0
        if gain > LEAST_STEP_GAIN:
            path.append(new[0][:3])
            front[:] = sorted([*((v, fewer, f) for v, _, f, fewer in new), *front], key=lambda x: -x[0])[:BEAM_WIDTH]
        return gain

    def wide(self, value, n, form, most):
        out = [[{"n": n, "s": form}]]
        for ways in (lambda: [[{"n": k, "s": f}, *out[-1]] for f in self.changed(form) for k in REPEAT_COUNTS], lambda: [[{"n": 2 ** k, "s": [*inside(out[-1]), z]}] for z in self.single for k in range(13)]):
            tries = ways()
            got = [(ins, f) for f, (v, ins) in zip(tries, self.values(tries, most, 6)) if v >= EQUAL_VALUE_SHARE * value]
            if got:
                out.append(max(got, key=lambda x: x[0])[1])
        return out

    def shift(self, front, step, n=2 * RATE_REPEATS):
        a = self.e.ask({"steps": [*front, {**step, "n": n}, *self.end], "digest": "none", "only": [*PART_FIELDS, "meters"]}, PART_TRY_CAP)
        if not a or a.get("stopped") or a["odd"] or any(s["skipped"] for s in a["steps"]):
            return None
        after, before = a["steps"][len(front)]["meters"], a["steps"][len(front) - 1]["meters"] if front else {}
        return {m: (after.get(m, 0) - before.get(m, 0)) / n for m in self.s.maxima}

    def reach(self, step, most):
        n = max(1, int(most))
        while n > 1 and not self.shift([], step, n):
            n = n * 7 // 8
        return n

    def raised(self):
        moves, most, out = self.e.map(lambda z: self.shift([], z), self.near), self.s.maxima, []
        for m in most:
            up = sorted(((d[m] / sum(v for v in d.values() if v > 0), i) for i, d in enumerate(moves) if d and d[m] > 0 and d[m] / most[m] >= max(v / most[k] for k, v in d.items())), reverse=True)[:RAISERS_PER_METER]
            for z, full in self.e.map(lambda t: (self.near[t[1]], self.reach(self.near[t[1]], most[m] / moves[t[1]][m])), up):
                half = [{**z, "n": max(1, full // 2)}]
                back = [(x, d) for x, d in zip(self.near, self.e.map(lambda x: self.shift(half, x), self.near)) if d]
                if any(d[m] < 0 for _, d in back):
                    out.append((m, z, full, back))
        return list({text([m, full, [[x, d] for x, d in back]]): (m, z, full, back) for m, z, full, back in reversed(out)}.values())[::-1]

    def level(self, back, m):
        whole = [(z, round(d[m])) for z, d in back if d[m] == round(d[m]) and d[m]]
        ups, downs = [(z, v) for z, v in whole if v > 0], [(z, -v) for z, v in whole if v < 0]
        still = [[z] for z, d in back if not d[m]]
        still += [[a, {**b, "n": v // w}] for a, v in ups for b, w in downs if not v % w]
        return still + [[{**a, "n": w // v}, b] for a, v in ups for b, w in downs if w > v and not w % v]

    def fronts(self, z, full):
        out = []
        for n in sorted({max(1, int(full * f)) for f in FRONT_HEIGHTS}):
            out += [[{**z, "n": n}]] + [[{**z, "n": n, "a": {**z["a"], a["name"]: n - k}}] for a in self.numbers(z) for k in range(-1, NUMBER_REACH + 2) if a["lo"] <= n - k <= a["hi"]]
        return out

    def behind(self):
        every = []
        for m, z, full, back in self.raised():
            fronts, parts = self.fronts(z, full), self.level(back, m)
            some = [f for f in fronts if f[0]["n"] == max(1, int(full * USUAL_FRONT_HEIGHT))]
            rough = [(v, front, p) for front in some for p, (v, _) in zip(parts, self.values([[{"n": ROUGH_REPEATS, "s": p}] for p in parts], front=front))]
            for front in some:
                best = [p for v, f, p in sorted(rough, key=lambda x: -x[0]) if v and f is front][:BEAM_WIDTH ** 2]
                every += [(v, front, p, (z, full), [(int(-d[m]), x, m) for x, d in back if d[m] < 0 and d[m] == round(d[m])]) for p, (v, _) in zip(best, self.values([[{"n": MIDDLE_REPEATS, "s": p}] for p in best], front=front))]
        front = []
        for x in sorted(every, key=lambda x: -x[0]):
            if x[0] and len(front) < BEAM_WIDTH and round(x[0]) not in {round(y[0]) for y in front}:
                front.append(x)
        ways = [(f, x[2], x[4]) for x in front for f in self.fronts(*x[3])]
        return max(((v, *w) for w, (v, _) in zip(ways, self.values([[*f, {"n": MIDDLE_REPEATS, "s": p}] for f, p, _ in ways]))), key=lambda x: x[0], default=(0,))

    def grown(self, make, most, n=MIDDLE_REPEATS):
        step = n
        best = 0
        while step:
            tries = [make(n + step * k) for k in (1, 2, 3)]
            got = [(v, n + step * (k + 1)) for k, (v, _) in enumerate(self.values(tries, most, 1))]
            v, k = max(got)
            if v > best:
                best, n, step = v, k, step * 2
            else:
                step //= 4
        return make(n)

    def used(self, steps):
        a = self.e.ask({"steps": [*steps, *self.end], "digest": "none", "only": [*PART_FIELDS, "room"]}, PART_TRY_CAP)
        if not a or not self.value(a)[0]:
            return None
        return {"ins": sum(s["ins"] for s in a["steps"]), "sent": sum(s["sent"] for s in a["steps"]), **{k: v[0] for k, v in a["steps"][-1].get("room", {}).items()}}

    def rate(self, make, n):
        a, b = self.used(make(n)), self.used(make(2 * n))
        return {k: (b[k] - a[k]) / n for k in b if k in a} if a and b else None

    def mixed(self, front, form, clear, most, found, rough):
        if self.late():
            return
        base, high = [*front, {"n": MIDDLE_REPEATS, "s": form}], front[0]["n"]
        clear = [(k, x) for (k, x, m), d in zip(clear, self.e.map(lambda t: self.shift(base, t[1], 1), clear)) if d and d[m] == -k]
        ends = [[{**x, "n": high // k}, *rest] for k, x in clear for rest in ([[]] if not high % k else [[{**y, "n": high % k // w}] for w, y in clear if not high % k % w])]
        got = [(v, i) for i, (v, _) in enumerate(self.values([[*base, *end] for end in ends])) if v]
        give = self.rate(lambda n: [*front, {"n": n, "s": form}], MIDDLE_REPEATS)
        if not got or not give:
            return
        clear = ends[max(got)[1]]
        base += clear
        forms = self.e.map(self.shorter, [f for l in rough.values() for v, f in l[:BEAM_WIDTH] if v > 0])
        setups = unlike([z for z in f[:-1]] + [{"c": f[-1]["c"], "a": {}, "n": 1}] for f in forms if f)
        tries = []
        for setup in setups:
            ready = [*base, *setup[:-1]]
            back = [(z, d) for z, d in zip(self.near, self.e.map(lambda z: self.shift(ready, z, 1), self.near)) if d]
            for m in sorted({m for _, d in back for m in d if d[m] < 0}):
                tries += [(setup[:-1], p) for p in self.level(back, m) if any(z["c"] == setup[-1]["c"] for z in p)]
        rates = self.e.map(lambda t: self.rate(lambda n: [*base, *t[0], {"n": n, "s": t[1]}], RATE_REPEATS), tries)
        best = []
        for (setup, p), take in zip(tries, rates):
            for k in take or ():
                if k not in ("ins", "sent") and give.get(k, 0) < 0 < take[k]:
                    share = -give[k] / take[k]
                    best.append(((give["ins"] + share * take["ins"]) / (give["sent"] + share * take["sent"]), share, setup, p))
        first = {}
        for x in sorted(best, key=lambda x: -x[0]):
            first.setdefault(text(x[3]), x)
        for v, share, setup, p in list(first.values())[:MIXED_PARTS]:
            found([p], [self.grown(lambda n: [*front, {"n": n, "s": form}, *clear, *setup, {"n": max(1, int(n * share)), "s": p}], most)])

    def search(self, programs, most, until, found):
        start = time.time()
        self.until = start + until
        rough = self.refused(programs)
        never = [(c, [f for _, f in l]) for c, l in rough.items() if l[0][0] < 0]
        forms, kinds = unlike(f for f in self.e.map(self.shorter, [f for l in rough.values() for v, f in l if v >= 0]) if f), collections.defaultdict(list)
        new, known, woken = self.started({*self.calls} - {f[-1]["c"] for f in forms} - self.alone), collections.defaultdict(list), []
        for f in forms:
            known[f[-1]["c"]].append(f)
        self.until = time.time() + WAKING_TIME_SHARE * until
        for ends in (new, known):
            woken += self.waking([f for row in itertools.zip_longest(*ends.values()) for f in row if f])
        self.until = time.time() + FRONT_TIME_SHARE * until
        deep, *way = self.behind()
        self.until = start + until
        forms, self.joined = unlike([*forms, *woken]), {f[-1]["c"] for f in woken}
        self.moving = {(z["c"], name) for f in woken for z in f for name in self.raised_numbers(z)}
        for (v, *_), f in sorted(zip(self.often(forms), forms), key=lambda x: -x[0][0]):
            if len(kinds[f[-1]["c"]]) < (STARTING_FORMS if f[-1]["c"] in self.joined else BEAM_WIDTH):
                kinds[f[-1]["c"]].append(f)
        firsts = [(c, unlike([*l, *map(self.simpler, l)])) for c, l in [*((c, l[:BEAM_WIDTH]) for c, l in never), *((c, some) for c, l in sorted(kinds.items(), key=lambda t: t[0] not in self.joined)[:2 * KINDS_FOLLOWED] for some in ([[f] for f in l] if c in self.joined else [l[:1]]))]]
        live = [[float("inf"), [(deep, MIDDLE_REPEATS, way[1])], set(), [(deep, MIDDLE_REPEATS, way[1])], way[0], (MIDDLE_REPEATS, 2 * MIDDLE_REPEATS)]] if deep else []
        for c, l in firsts:
            front = sorted(((v, n, f) for (v, n, _), f in zip(self.often(l), l) if v), key=lambda x: -x[0])[:BEAM_WIDTH]
            if front:
                live.append([float("inf"), front, set(), front[:1], [], REPEAT_COUNTS])
        for path, front in self.climbed(live, start + until, until):
            forms, form = [f for _, _, f in path], path[-1][2]
            if front:
                self.mixed(front, form, way[2], most, found, rough)
                found(forms, [self.grown(lambda n: [*front, {"n": n, "s": form}], most)])
            else:
                found(forms, [[{"n": n, "s": f}] for _, n, f in path[-LATEST_FORMS:-1]] + self.wide(*path[-1], most))

    def climbed(self, live, end, until):
        every = list(live)
        while live and not self.late():
            now = max(live, key=lambda x: (x[0], x[3][-1][0]))
            self.front, self.times = now[4:]
            now[0] = self.step(*now[1:4])
            if now[0] <= LEAST_STEP_GAIN:
                live.remove(now)
        self.front, self.times, self.until = [], REPEAT_COUNTS, max(time.time(), end) + ENDING_TIME_SHARE * until
        return [(path, front) for *_, path, front, _ in sorted(every, key=lambda x: -x[3][-1][0])[:KINDS_FOLLOWED]]

    def lasting(self, front, form):
        return max((v, n) for (v, _), n in zip(self.values([[*front, {"n": n, "s": form}] for n in REPEAT_COUNTS]), REPEAT_COUNTS))

    def every(self):
        out = []
        for c in (c for c in self.calls if not self.s.calls[c].get("auto")):
            ways = {a["name"]: [*range(len(a["options"]))] if a.get("options") else sorted({a["lo"], a["hi"], *a.get("learned", ())}) for a in self.s.calls[c]["args"] if a["kind"] != "list" and (a.get("options") or a["kind"] == "int")}
            some = [dict(zip(ways, v)) for v in itertools.product(*ways.values())] if math.prod(map(len, ways.values())) <= MOST_WAYS else [{}, *({name: v} for name, l in ways.items() for v in l[1:])]
            out += [{"c": c, "a": a, "n": 1} for a in some]
        return out

    def growth(self, programs, repeats):
        def run(some, n):
            return self.values([[*front, {"n": n, "s": form}] for front, form in some], GROUP_TRY_CAP, read=self.work)
        out, open_ = [(0, 0)] * len(programs), range(len(programs))
        for low, high in repeats:
            many = dict(zip(open_, run([programs[i] for i in open_], high)))
            ran = [i for i in open_ if many[i][0]]
            for i, (ins, sent) in zip(ran, run([programs[i] for i in ran], low)):
                work, size = many[i][0] - ins, many[i][1] - sent
                out[i] = (work / (high - low), work / size if size >= high - low else 0) if ins else (0, 0)
            open_ = [i for i in open_ if not many[i][0]]
        return out

    def possible(self, front, forms):
        ran = lambda a: (a.get("ok") and not any(s["skipped"] for s in a["steps"][:-1]),)
        return [f for f, (ok, *_) in zip(forms, self.values(forms, GROUP_TRY_CAP, front=front, read=ran)) if ok]

    def drawn(self, r, call):
        out = {}
        for a in self.s.calls[call]["args"]:
            if a.get("options") and a["kind"] != "list":
                out[a["name"]] = r.randrange(len(a["options"]))
            elif a["kind"] == "id":
                out[a["name"]] = min(a["hi"], a["lo"] + r.randrange(OBJECTS_DRAWN))
            elif a["kind"] == "int":
                out[a["name"]] = r.choice((a["lo"], a["hi"], a["lo"] + int(math.exp(r.uniform(0, math.log(a["hi"] - a["lo"] + 1)))) - 1, *a.get("learned", ())))
        return {"c": call, "a": out, "n": 1}

    def starts(self, r):
        calls = [c for c in self.calls if not self.s.calls[c].get("auto")]

        def behind(t):
            setup, *some = t
            (own, size), *got = self.values([[setup], *([setup, x] for x in some)], GROUP_TRY_CAP, read=self.work)
            return [((ins - own) / max(1, sent - size), setup, x) for x, (ins, sent) in zip(some, got) if own and ins > own]
        tries = [[self.drawn(r, r.choice(calls)), *(self.drawn(r, c) for c in calls)] for _ in range(SETUPS_DRAWN)] if calls else []
        out, often = [], collections.Counter()
        for _, setup, x in sorted((t for l in self.e.map(behind, tries) for t in l), key=lambda t: -t[0]):
            if often[x["c"]] < STARTS_PER_CALL and len(out) < MOST_STARTS:
                often[x["c"]] += 1
                out.append((setup, x))
        return out

    def groups(self, most, until, found, seed=0):
        start, one = time.time(), self.every()
        self.until = start + GROUP_TIME_SHARE * until
        r = random.Random(seed)
        starts = self.starts(r)
        turns = [[[setup, x], *([setup, *f] for f in r.sample(l, len(l)))] for setup, x in starts for l in [self.possible([setup], [[z, x] for z in one])]]
        jobs = [job for turn in itertools.zip_longest(*turns) for job in turn if job]

        def around(job):
            setup, *form = job
            forms = [form, *([*form, z] for z in one)]
            got = [(v, setup, f) for (_, v), f in zip(self.growth([([setup], f) for f in forms], GROUP_REPEATS), forms) if v > 0]
            return not self.late(), sorted(got, key=lambda t: -t[0])[:BEAM_WIDTH]
        rows, kinds = self.e.map(around, jobs), {}
        for v, setup, f in sorted((t for _, l in rows for t in l), key=lambda t: -t[0]):
            kinds.setdefault(tuple(z["c"] for z in f), (v, setup, f))
        self.e.log(f"groups: {len(one)} calls with options, {len(starts)} expensive ones behind a setup, {sum(whole for whole, _ in rows)} of {len(jobs)} pairs of them with a call in front were tried with every call behind in {time.time() - start:.0f}s; best for each unit sent: " + (", ".join(f"{v:,.0f}" for v, *_ in list(kinds.values())[:STARTING_FORMS]) or "none"))
        self.until, best = start + until, list(kinds.values())[:GROUPS_COMPARED]
        whole = self.e.map(lambda t: self.lasting([t[1]], t[2]), best)
        live = [[float("inf"), [(v, n, f)], set(), [(v, n, f)], [setup], REPEAT_COUNTS] for (v, n), (_, setup, f) in sorted(zip(whole, best), key=lambda t: -t[0][0])[:STARTING_FORMS] if v]
        found([f for _, [(*_, f)], *_ in live], [[*x[4], {"n": x[1][0][1], "s": x[1][0][2]}] for x in live])
        for path, front in self.climbed(live, start + until, until):
            found([f for *_, f in path], [self.grown(lambda n: [*front, {"n": n, "s": f}], most, m) for _, m, f in path[-LATEST_FORMS:]])
        self.front = []
