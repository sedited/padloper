from __future__ import annotations

import collections
import copy
import itertools
import json
import math
import random
import types

from engine import COST_GUESS_MARGIN, LOOSE_CAP_MARGIN, NEGLIGIBLE_COST, SHORT_RUN_CAP, STATE_SLACK, TRY_SLACK, bounds, is_plain_list, is_object, long_lists, named, whole

ROW_ORDER = ((1, 0, 0), (0, 1, 0), 0)
COLUMN_ORDER = ((1, 0, 0), (0, 1, 0), 1)
SHUFFLED_ORDERS = [("shuffle", k, 0) for k in range(2)]
FILL_ORDERS = [ROW_ORDER, COLUMN_ORDER, *SHUFFLED_ORDERS]
WRITTEN_OUT_CALLS, NUMBERING_WAYS = 20000, ("outer", "inner", "both")
LEARN_SHARE, LEARN_BUDGET_CAP, FURTHER_SHARE, FILL_ROUNDS = 0.015, 3e12, 0.03, 2
# just below 1 / LARGEST_RUN_DIVISOR: the search leaves out states that cost more
STATE_SHARE = 0.039
PHASES_PER_BATCH, PHASES_BEHIND_STATE, PHASES_PER_KIND, DRAWS_PER_PHASE = 64, 8, 6, 8
LEAST_SEVERAL_SHARE, MOST_SEVERAL_SHARE, IDLE_SEVERAL_BATCHES, FURTHER_CALL_SHARE = 0.02, 0.5, 4, 0.5
CAP_STAGES, PHASE_TRY_COST, ROUND_DOUBLINGS = (1, 8), 1e7, 20
NEW_LEVEL_GAIN, NOTICED_LEVEL, NEARLY_FULL_LEVEL = 0.04, 0.05, 0.9
SLIGHT_LEVEL_GAIN = NEW_LEVEL_GAIN / 5
FULLER_FACTOR, MUCH_FULLER_FACTOR, SLOWED_RATE_SHARE, EQUAL_FILL_SHARE = 1.2, 1.5, 0.9, 0.9
TIDIED_WORTH_SHARE, WORTH_TOLERANCE = 0.95, 0.01
CHEAP_COST_SHARE, DISTINCT_COST_FACTOR = 0.1, 4
STATE_CAP_MARGIN, CALL_OVERHEAD = 1.2, 1000
SMALL_COPY_DIVISOR, SMALL_ROUNDS, SMALL_STATE_COST, LARGE_STATE_COST = 8, 8, 1e8, 3e9
TIED_SHARE, TIED_WAYS, TIED_STATE_DIVISOR, TIED_RUN_DIVISOR = 0.03, 2, 200, 1000
# the last two check the rise between the first two: a level that empties now and then looked like a limit with 8 and 16 alone
PROBED_SIZES = 8, 16, 37, 61


def shapes(schema):
    out = []
    for b in schema.build:
        args = schema.calls[b]["args"][1:]
        base = {}
        for a in args:
            own = a["kind"] == "list" and a["of"] not in ("int", "choice")
            lo = 0 if a.get("options") else a["lo"]
            base[a["name"]] = {"b": 10**6 if own else lo, "k": [int(own)], "n": 1, "e": 0} if a["kind"] == "list" else lo
        out.append((b, base))
        for a in args:
            n = a["name"]
            if a["kind"] == "list" and a.get("options"):
                out += [(b, {**base, n: {**base[n], "b": o, "n": m}}) for o in range(len(a["options"])) for m in (1, a["max_len"])]
            elif a["kind"] == "list":
                more = {"k": [a["max_len"]]} if base[n]["k"] == [1] else {"m": a["hi"] - a["lo"] + 1}
                out.append((b, {**base, n: {**base[n], "n": a["max_len"], "e": 1, **more}}))
            elif a["kind"] == "choice":
                out += [(b, {**base, n: o}) for o in range(1, len(a["options"]))]
            else:
                out.append((b, {**base, n: a["hi"]}))
    return out


def most_expensive(schema, a):
    return max((c["max"] for n, c in a["calls"].items() if n not in schema.build), default=0)


def reach(e, phase, n, used):
    out = dict(used)
    for level, call, args in phase["parts"]:
        for a in e.schema.calls[call]["args"]:
            v = args.get(a["name"])
            if is_object(a) and v is not None and n:
                last = v["n"] - 1 if a["kind"] == "list" else 0
                if numbering(v):
                    by = strides(v, phase["inner"])
                    last += used.get(a["of"], 0) * v["new"] + by[0] * (n - 1) + by[1] * (phase["inner"] - 1) * level
                out[a["of"]] = max(out.get(a["of"], 0), last + 1)
    return out


def numbering(v):
    return isinstance(v, dict) and "how" in v


def strides(v, inner):
    return {"outer": (v["by"], 0), "inner": (0, v["by"]), "both": (v["by"] * inner, v["by"])}[v["how"]]


def made(schema, shape, start, n):
    b, args = shape
    name = schema.calls[b]["args"][0]["name"]
    return {"c": b, "n": n, "a": {name: {"b": start, "k": [1]}, **{q: {**v, "b": v["b"] + start * v["k"][0]} if isinstance(v, dict) else v for q, v in args.items()}}}


def defined(e, phase, old, now):
    return [made(e.schema, phase["shape"], old.get(k, 0), now[k] - old.get(k, 0)) for k in sorted(e.schema.owned) if now.get(k, 0) > old.get(k, 0)]


def stretch(e, phase, start, n, used, swap=False, seed=0, turns=None):
    first, end = turns or (0, phase["inner"])
    inner, body = phase["inner"], {0: [], 1: []}
    for level, call, args in phase["parts"]:
        out = {}
        for a in e.schema.calls[call]["args"]:
            v = args.get(a["name"])
            if numbering(v):
                by = strides(v, inner)
                if is_object(a):
                    x = {"b": used.get(a["of"], 0) * v["new"] + by[0] * start + by[1] * first * level, "k": list(by)}
                    if seed and v["by"] == 1:
                        x |= {"m": max(1, by[0] * (n - 1) + by[1] * (inner - 1) + 1), "s": seed}
                    if a["kind"] == "list":
                        x |= {"n": v["n"], "e": 1}
                else:
                    x = {"b": a["lo"], "k": list(by), "m": a["hi"] - a["lo"] + 1}
                x["k"] = x["k"][::-1] if swap else x["k"][:1 + level]
                out[a["name"]] = x
            elif v is not None:
                out[a["name"]] = v
        body[level].append({"c": call, "a": out})
    outer, inner = (inner, n) if swap else (n, end - first)
    return {"n": outer, "s": body[0] * (not first) + ([{"n": inner, "s": body[1]}] if body[1] else [])}


def written(steps, seed):
    (rows,), out = steps, []
    (row,) = rows["s"]
    call, = row["s"]
    for i in range(rows["n"]):
        for j in range(row["n"]):
            out.append({"c": call["c"], "a": {k: v if not isinstance(v, dict) or "k" not in v else {**v, "b": v["b"] + v["k"][0] * i + v["k"][1] * j, "k": [0]} for k, v in call["a"].items()}})
    random.Random(seed).shuffle(out)
    return [{"n": 1, "s": out}]


def crossed(schema, phase):
    return any({"outer", "inner"} <= {args[a]["how"] for a, *_ in schema.objects[call] if numbering(args.get(a))} for _, call, args in phase["parts"])


class Way:
    seen = {}

    def __init__(self, engine, phases, cost):
        self.e, self.phases, self.cost, self.twin = engine, phases, cost, self
        first = phases[0]
        self.corners = [(first["rounds"], first["inner"])]
        even = round(math.prod(self.corners[0]) ** 0.5)
        if crossed(engine.schema, first) and even <= min(self.most(first, how) for how in NUMBERING_WAYS[:2]) and max(self.corners[0]) > 2 * even:
            self.corners.append((even, even))

    def most(self, phase, how):
        return min(a["hi"] + 1 for _, call, args in phase["parts"] for a in self.e.schema.calls[call]["args"] if is_object(a) and numbering(args.get(a["name"])) and args[a["name"]]["how"] == how)

    def sized(self, n):
        part = n[0] * n[1] / math.prod(self.corners[0])
        return [{**p, "rounds": max(1, round(p["rounds"] * part))} if i else {**p, "rounds": n[0], "inner": n[1]} for i, p in enumerate(self.phases)]

    def program(self, n, order=ROW_ORDER):
        used, before, body = {}, [], []
        for p in self.sized(n):
            now, alone = reach(self.e, p, p["rounds"], used), len(p["parts"]) == 1 and p["inner"] > 1
            before += defined(self.e, p, used, now)
            body.append(stretch(self.e, p, 0, p["rounds"], used, alone and order[2] and order[0] != "shuffle", 0))
            if order[0] == "shuffle":
                if alone and p["rounds"] * p["inner"] <= WRITTEN_OUT_CALLS:
                    body += written([body.pop()], order[1])
                elif not alone:
                    body[-1] = stretch(self.e, p, 0, p["rounds"], used, False, order[1] + 1)
            used = now
        return before, body, used

    def steps(self, n, order=ROW_ORDER):
        return self.program(n, order)[:2]

    def holds(self, n):
        return {k: (x, 1) for k, x in self.program(n)[2].items() if x}

    def known(self, n):
        return self.cost * n[0] * n[1] / math.prod(self.corners[0])

    def adder(self, n):
        p = max(self.phases, key=lambda p: len(reach(self.e, p, 1, {})))
        out = [{"c": c, "a": {k: ([0] if "n" in v else 0) if numbering(v) and is_object(a) else a["lo"] if numbering(v) else v for a in self.e.schema.calls[c]["args"] for k, v in args.items() if k == a["name"]}} for _, c, args in p["parts"]]
        for z in defined(self.e, p, {}, reach(self.e, {**p, "inner": 1}, 1, {})):
            name = self.e.schema.calls[z["c"]]["args"][0]["name"]
            out.insert(0, {"c": z["c"], "a": {**{q: {**v, "k": [0, *v["k"]]} if isinstance(v, dict) else v for q, v in z["a"].items()}, name: 0}})
        return out


class Climb:
    def __init__(self, engine, shapes, most, seed, before=(), used=None, base=None, cost=0):
        self.e, self.shapes, self.before, self.used, self.cost = engine, shapes, list(before), used or {}, cost
        s, self.most, self.seed = engine.schema, most, seed
        self.s, self.weight = s, {m: math.log2(x) for m, x in s.maxima.items()}
        self.full = dict.fromkeys(s.maxima, 0) if base is None else self.levels(base)
        self.r, self.table = random.Random(f"fill/{seed}/{json.dumps(self.before)}"), {m: {} for m, v in self.full.items() if v < 0.95}
        self.calls, self.idle = [n for n, c in s.calls.items() if not c.get("auto") and n not in s.build and n not in s.outside], 0
        self.numbers = sorted({1, *s.maxima.values(), *s.limits})

    def levels(self, meters):
        return {m: min(1, meters[m] / x) for m, x in self.s.maxima.items()}

    def value(self, a, args):
        r = self.r
        if is_object(a):
            if a["kind"] == "list" and r.random() < 0.5:
                return None
            by = r.choice([1, *[v for v in args.values() if isinstance(v, int) and v > 1]])
            n = {"n": r.choice([1, a["max_len"]])} if a["kind"] == "list" else {}
            return {"how": r.choice(NUMBERING_WAYS), "by": by, "new": int(r.random() < 0.7), **n} if n or r.random() < 0.75 else 0
        lo, hi = bounds(a)
        if a["kind"] == "list":
            return self.s.long_list(r, a) if is_plain_list(a) else None
        if a["kind"] == "int" and r.random() < 0.2:
            return {"how": r.choice(NUMBERING_WAYS), "by": 1}
        return r.randint(lo, hi) if a.get("options") else r.choice([lo, hi, self.s.limit(r, a, hi, self.numbers)])

    def part(self, call=None):
        call, args = call or self.r.choice(self.calls), {}
        for a in self.s.calls[call]["args"]:
            args[a["name"]] = self.value(a, {}) if is_object(a) or self.r.random() < 0.3 else None if a["kind"] == "list" else bounds(a)[0]
        return [int(self.r.random() < 0.5), call, {k: v for k, v in args.items() if v is not None}]

    def start(self):
        share = MOST_SEVERAL_SHARE * sum(not l for l in self.table.values()) / max(1, len(self.table)) / 2 ** (self.idle / IDLE_SEVERAL_BATCHES / PHASES_PER_BATCH)
        if self.r.random() < max(LEAST_SEVERAL_SHARE, share):
            n, self.idle = 2, self.idle + 1
            while n < len(self.calls) and self.r.random() < FURTHER_CALL_SHARE:
                n += 1
            return self.plain({"parts": [[0, *self.part(call)[1:]] for call in self.r.sample(self.calls, min(n, len(self.calls)))], "inner": 1, "shape": self.r.choice(self.shapes)})
        return self.plain({"parts": [self.part()], "inner": self.r.choice([1, self.r.choice(self.numbers)]), "shape": self.r.choice(self.shapes)})

    def plain(self, phase):
        looped = phase["inner"] > 1 and any(level for level, *_ in phase["parts"])
        for part in phase["parts"]:
            part[0] *= looped
            for a in self.s.calls[part[1]]["args"]:
                v = part[2].get(a["name"])
                if numbering(v):
                    v["how"] = v["how"] if part[0] else "outer" if v["how"] != "inner" else None
                    v |= {"new": 1} if is_object(a) and not self.used.get(a["of"]) else {}
                    if not v["how"]:
                        part[2][a["name"]] = bounds(a)[0] if a["kind"] != "list" else {**v, "how": "outer"}
        most = [min([a["hi"] + 1 for a in self.s.calls[call]["args"] if is_object(a) and numbering(args.get(a["name"])) and args[a["name"]]["how"] == "inner"], default=phase["inner"]) for level, call, args in phase["parts"] if level]
        phase = {**phase, "inner": min(phase["inner"], max(most)) if looped else 1}
        hows = {v["how"] for level, _, args in phase["parts"] for v in args.values() if numbering(v)}
        if looped and all(level for level, *_ in phase["parts"]) and len(hows) < 2 and "outer" not in hows:
            return self.plain({**phase, "inner": 1, "rounds": phase.get("rounds", 1) * phase["inner"], "parts": [[0, call, {k: {**v, "how": "outer"} if numbering(v) else v for k, v in args.items()}] for _, call, args in phase["parts"]]})
        return phase

    def wrap(self, phase):
        for part in phase["parts"]:
            part[0] = 1
            for v in part[2].values():
                if numbering(v):
                    v["how"] = self.r.choice(NUMBERING_WAYS[1:])
        phase["inner"] = phase["rounds"]
        still = [(args, a["name"]) for _, call, args in phase["parts"] for a in self.s.calls[call]["args"] if a["kind"] == "id" and not numbering(args.get(a["name"]))]
        if still and self.r.random() < 0.6:
            args, a = self.r.choice(still)
            args[a] = {"how": "outer", "by": 1, "new": 1}
        else:
            phase["parts"].insert(0, [0, *self.part()[1:]])

    def child(self, phase):
        r, phase = self.r, copy.deepcopy(phase)
        for _ in range(r.choice([1, 1, 2, 3])):
            x, parts = r.random(), phase["parts"]
            level, call, args = part = r.choice(parts)
            spec = self.s.calls[call]["args"]
            if x < 0.5 and spec:
                a = r.choice(spec)
                old, v = args.pop(a["name"], None), self.value(a, args)
                if v is not None:
                    args[a["name"]] = v
                if a["kind"] == "int" and isinstance(v, int) and v > 1 and r.random() < 0.5:
                    for q in args.values():
                        if numbering(q):
                            q["by"] = v
            elif x < 0.65 and phase["inner"] == 1 and phase.get("rounds", 1) > 1:
                self.wrap(phase)
            elif x < 0.75:
                phase["inner"] = r.choice([1, r.choice(self.numbers), max(1, phase["inner"] // 2), phase.get("rounds", 1)])
            elif x < 0.8:
                part[0] = 1 - level
            elif x < 0.88 and len(parts) < 3:
                parts.insert(r.randrange(len(parts) + 1), self.part())
            elif x < 0.95 and len(parts) > 1:
                parts.remove(part)
            else:
                phase["shape"] = r.choice(self.shapes)
        return self.plain(phase)

    def key(self, phase):
        return json.dumps([[(level, call, {k: v["how"] for k, v in args.items() if numbering(v)}) for level, call, args in phase["parts"]], phase["shape"]])

    def run(self, job):
        phases, cap = job
        out = self.ask(phases, cap / 8)
        more = [i for i, x in enumerate(out) if x and x[2] and (len(x[1]) < 2 or any(v > 1.01 * x[1][-2][2][m] for m, v in x[1][-1][2].items() if m in self.full))]
        for i, x in zip(more, self.ask([phases[i] for i in more], cap) if more else ()):
            out[i] = x
        return out

    def ask(self, phases, cap):
        tries = []
        for p in phases:
            marks = sorted({n for n in (*(m << k for k in range(ROUND_DOUBLINGS) for m in (2, 3)), 1, *(max(1, v // p["inner"]) for v in self.s.maxima.values())) if n < 1 << ROUND_DOUBLINGS})
            steps, at, now, turns = [], {}, dict(self.used), [*(1 << k for k in range(p["inner"].bit_length()) if 1 << k < p["inner"]), p["inner"]]
            parts = [(0, 1, x) for x in zip([0, *turns], turns)] + [(a, b, None) for a, b in zip(marks, marks[1:])]
            for a, b, x in parts:
                old, now = now, reach(self.e, p if x is None else {**p, "inner": x[1]}, b, self.used)
                steps += defined(self.e, p, old, now)
                at[len(steps)] = (a, b) if x is None else (x[0] / p["inner"], x[1] / p["inner"])
                steps.append(stretch(self.e, p, a, b - a, self.used, turns=x))
            tries.append((at, {"steps": steps, "digest": "none", "max_ins": int(cap)}))
        if self.before:
            a = whole(self.e.ask({"steps": self.before, "digest": "none", "tries": [t for _, t in tries]}, STATE_CAP_MARGIN * self.cost + LOOSE_CAP_MARGIN * cap * len(tries), state=named(self.before)))
            answers = a["tries"] if a else [None] * len(tries)
        else:
            answers = [self.e.ask(t, cap) for _, t in tries]
        return [(p, *self.points(p, at, t)) if t and t.get("ok") else None for p, (at, _), t in zip(phases, tries, answers)]

    def points(self, phase, at, t):
        out, cost, rate, steps = [], 0, sum(phase["inner"] if level else 1 for level, *_ in phase["parts"]), t["steps"]
        weight = [s["ins"] + CALL_OVERHEAD * (s["calls"] + s["skipped"]) for s in steps]
        per = t["spent"] / max(1, sum(weight))
        for i, s in enumerate(steps):
            cost += weight[i] * per
            if i in at and s["meters"]:
                a, b = at[i]
                last = t.get("stopped") and (i + 1 == len(steps) or not steps[i + 1]["meters"])
                n = min(b, a + (s["calls"] + s["skipped"]) / rate) if last else b
                rate = (s["calls"] + s["skipped"]) / (b - a) if not last else rate
                out.append((n, cost, s["meters"], s["calls"]))
        return out, bool(t.get("stopped"))

    def worth(self, v):
        return sum(self.weight[m] * x for m, x in v.items()) / sum(self.weight.values())

    def meets(self, phase):
        moving = [(a["of"], v) for _, call, args in phase["parts"] for a in self.s.calls[call]["args"] for v in [args.get(a["name"])] if numbering(v) for a in [a if is_object(a) else {"of": None}]]
        if any(of is None or v["new"] for of, v in moving):
            return math.inf
        return max([1, *(self.used.get(of, 0) / v["by"] / (phase["inner"] if v["how"] == "both" else 1) for of, v in moving if v["how"] != "inner")])

    def ends(self, phase, points, stopped):
        points = points[:-1] if stopped and len(points) > 2 else points
        levels = [self.levels(p[2]) for p in points]
        ends = [(n, cost, v) for (n, cost, _, calls), v in zip(points, levels) if calls]
        if stopped and points and points[-1][3]:
            n, cost, *_ = points[-1]
            v = levels[-1]
            half = max((i for i, p in enumerate(points) if p[0] <= n / 2), default=None)
            n0, cost0, before = (0, 0, self.full) if half is None else (*points[half][:2], levels[half])
            by, each = {m: (v[m] - before[m]) / (n - n0) for m in v}, (cost - cost0) / (n - n0)
            if n0 < n < 1:
                each, by = cost0 + each * (1 - n0), {m: before[m] - self.full[m] + x * (1 - n0) for m, x in by.items()}
            steady = [m for m in v if by[m] > 0 and all(x[m] <= y[m] for x, y in zip(levels, levels[1:]))]
            top = dict.fromkeys(v, 1)
            for m in steady if n0 else ():
                was = (before[m] - self.full[m]) / n0
                if by[m] < SLOWED_RATE_SHARE * was:
                    top[m] = min(1, ((v[m] + before[m]) * was - (before[m] + self.full[m]) * by[m]) / 2 / (was - by[m]))
                    top[m] = 1 if top[m] > NEARLY_FULL_LEVEL else top[m]
            need = min([(1 - v[m]) / by[m] for m in steady if v[m] < 1 and top[m] == 1 and not (n < 1 and abs(n + (1 - v[m]) / by[m] - 1) < 0.2)], default=max([1 - n, 0, *(2 * (top[m] - v[m]) / by[m] for m in steady if top[m] < 1)]))
            need = need if cost + need * each <= self.most else max(0, self.most / 4 - cost) / each
            need = min(need, max(0, self.meets(phase) - n)) if n < self.meets(phase) else need
            for x in {need, min(need, max(0, 1 - n))}:
                ends.append((n + x, cost + x * each, {m: min(1, max(v[m], min(top[m], v[m] + x * by[m]))) if m in steady else v[m] for m in v}))
        return ends

    def rate(self, phase, points, stopped):
        new, ends = {}, self.ends(phase, points, stopped)
        for m in self.table:
            good = [((v[m] - self.full[m]) * (1.5 + self.merit(v, cost)), n, cost, v) for n, cost, v in ends]
            value, n, cost, v = max(good, default=(0, 1, 0, 0), key=lambda t: t[0])
            if value > 0:
                new[m] = value, self.cut(phase, n), cost, v
        return new

    def cut(self, phase, n):
        return {**phase, "rounds": max(1, round(n)), "inner": phase["inner"] if n >= 1 else max(1, int(phase["inner"] * n))}

    def stretch(self, ways, cap):
        got = [(p, self.ends(p, x[0][1], False) if x[0] else []) for (p, *_), x in zip(ways, self.e.map(self.run, [([p], cap) for p, *_ in ways]))]
        out = [(self.merit(v, cost), -cost, i, n, v) for i, (_, l) in enumerate(got) for n, cost, v in l]
        if not out:
            return None, 0, self.full
        _, cost, i, n, v = max(out, key=lambda t: t[:4])
        return self.cut(got[i][0], n), -cost, v

    def tell(self, phases, cap):
        size = 8 if self.before else 1
        groups = [(phases[i:i + size], cap) for i in range(0, len(phases), size)]
        for got in self.e.map(self.run, groups):
            for x in got:
                k = self.key(x[0]) if x else None
                for l in self.table.values():
                    if k in l and l[k][4][0] < cap:
                        del l[k]
                for m, t in self.rate(*x).items() if x else ():
                    self.idle *= len(x[0]["parts"]) < 2 or bool(self.table[m])
                    if (cap, t[0]) > self.table[m].get(k, (0, 0, 0, 0, (0, 0)))[4]:
                        self.table[m][k] = *t, (cap, t[0])
        for m, l in self.table.items():
            seen, self.table[m] = collections.Counter(), {}
            for k, t in sorted(l.items(), key=lambda t: -t[1][0]):
                kind = self.kind(t[1])
                seen[kind] += 1
                if seen[kind] <= PHASES_PER_KIND:
                    self.table[m][k] = t

    def best(self, n):
        rows, out = [[t[1] for t in l.values()] for l in self.table.values()], {}
        for row in itertools.zip_longest(*rows):
            for p in row:
                if p:
                    out.setdefault(json.dumps({**p, "rounds": 0}), p)
        return list(out.values())[:n]

    def simple(self, call):
        args = [a for a in self.s.calls[call]["args"] if a["kind"] != "list"]
        base = {a["name"]: {"how": "outer", "by": 1, "new": 1} if a["kind"] == "id" else bounds(a)[0] for a in args}
        others = [{**base, a["name"]: v} for a in args if a["kind"] != "id" for v in (range(1, len(a["options"])) if a.get("options") else [a["hi"]])]
        crossed = [(a["hi"] + 1, {**base, a["name"]: {"how": "inner", "by": 1, "new": 1}}) for a in args if a["kind"] == "id" and any(b["kind"] == "id" and b["of"] != a["of"] for b in args)]
        others += [{**base, a["name"]: v} for a in self.s.calls[call]["args"] if is_plain_list(a) for v in long_lists(a)]
        return [{"parts": [[int(n > 1), call, x]], "inner": n} for n, x in [(1, base), *((1, x) for x in others), *crossed]]

    def climb(self, money, seeds=(), stages=CAP_STAGES, turns=0):
        turns = turns or max(8, min(64, int(money / len(stages) / PHASES_PER_BATCH / PHASE_TRY_COST)))
        unit = money / len(stages) / PHASES_PER_BATCH / turns / stages[0]
        ways = [(p, q) for n in self.calls for i, p in enumerate(self.simple(n)) for k, q in enumerate(self.shapes) if not k or (not i or p["inner"] > 1) and self.s.owned & {of for _, of, _ in self.s.objects[n]}]
        seeds = [*seeds, *({**p, "shape": self.shapes[0]} for _, p in meetings(self.e, self.used)), *({**copy.deepcopy(p), "shape": q} for p, q in ways if q != self.shapes[0] or not self.best(1))]
        tried = {}

        def fresh(phase):
            text = json.dumps({**phase, "rounds": 0}, sort_keys=True)
            old, tried[text] = tried.get(text, 0), self.cap
            return old < self.cap

        for k in stages:
            self.cap = unit * k
            end, first, left = self.e.spent + money / len(stages), [p for p in [*seeds, *self.best(32)] if fresh(p)], PHASES_PER_BATCH * turns * 4 * stages[0] // k
            seeds, fit = (), PHASES_BEHIND_STATE if self.before else PHASES_PER_BATCH
            while left > 0 and self.e.spent < end:
                many, spent = min(PHASES_PER_BATCH, left, max(8, PHASES_PER_BATCH * turns * stages[0] // k), fit), self.e.spent
                known = [list(l.values()) for l in self.table.values() if l]
                drawn = (self.child(self.r.choice(self.r.choice(known))[1]) if known and self.r.random() < 0.85 else self.start() for _ in range(DRAWS_PER_PHASE * many))
                now = [*first[:many], *itertools.islice(filter(fresh, drawn), max(0, many - len(first)))]
                first, left = first[many:], left - many
                if now:
                    self.tell(now, self.cap)
                    fit = max(1, int((end - self.e.spent) * len(now) / max(1, self.e.spent - spent)))
        return self

    def sure(self, money, cap):
        end, self.cap = self.e.spent + money, cap
        while self.e.spent < end:
            top = {}
            for t in sorted((t for l in self.table.values() for t in l.values()), key=lambda t: -self.merit(t[3], t[2])):
                top.setdefault(self.kind(t[1]), t)
            new = [t[1] for t in top.values() if t[4][0] < self.cap]
            before = self.e.spent
            if new:
                self.tell(new, self.cap)
            if self.e.spent <= before:
                break
        return self

    def tidy(self, job):
        m, phase = job

        def rated(p, cap):
            (x,) = self.run(([p], cap))
            return self.rate(*x).get(m) if x else None
        old, cap = rated(phase, self.cap), self.cap / 8
        (x,) = self.run(([phase], cap))
        cap *= 8 if not x or len(x[1]) < 4 and x[2] else 1
        first = value = rated(phase, cap)
        while value:
            ways, phase = [], value[1]
            for i, (level, call, args) in enumerate(phase["parts"]):
                if len(phase["parts"]) > 1:
                    ways.append([*phase["parts"][:i], *phase["parts"][i + 1:]])
                for a in self.s.calls[call]["args"]:
                    low = None if a["kind"] == "list" else bounds(a)[0]
                    if args.get(a["name"], low) != low:
                        ways.append([*phase["parts"][:i], [level, call, {k: v for k, v in {**args, a["name"]: low}.items() if v is not None}], *phase["parts"][i + 1:]])
            ways = [{**phase, "parts": w} for w in ways] + [{**phase, "inner": 1}] * (phase["inner"] > 1)
            other = [{**phase, "inner": n} for n in {phase["inner"] // 2, *self.s.maxima.values()} if 1 < n < 1e6 and n != phase["inner"]] if phase["inner"] > 1 else []
            for w in ways + other:
                p = self.plain(copy.deepcopy(w))
                t = rated(p, cap) if self.kind(p) == self.kind(phase) else None
                if t and t[0] >= TIDIED_WORTH_SHARE ** 2 * first[0] and self.merit(t[3], t[2]) > (self.merit(value[3], value[2]) + SLIGHT_LEVEL_GAIN if w in other else self.merit(first[3], first[2]) - NEW_LEVEL_GAIN / (2 if len(p["parts"]) < len(phase["parts"]) else 5)):
                    value = t
                    break
            else:
                break
        value = value and rated(value[1], self.cap)
        return value if value and old and value[0] > TIDIED_WORTH_SHARE ** 2 * old[0] else old

    def ways(self, many=4):
        jobs = {}
        for m, l in self.table.items():
            for t in list(l.values())[:many]:
                jobs.setdefault(json.dumps(t[1]), (*t[1:4], (m, t[1])))
        return list(jobs.values())

    def tidied(self, ways):
        return [(*t[1:], job) for t, (*_, job) in zip(self.e.map(self.tidy, [job for *_, job in ways]), ways) if t]

    def chosen(self, ways, top=None):
        out, top = [], top or self.full
        while ways:
            new, cost, i = max((round(self.worth({m: max(0, x - top[m]) for m, x in v.items()}), 2), -cost, i) for i, (_, cost, v, _) in enumerate(ways))
            way = ways.pop(i)
            most = self.worth(way[2]) if not out else self.worth(out[0][2])
            cheap = out and self.worth(way[2]) > most / 2 and way[1] < CHEAP_COST_SHARE * min(t[1] for t in out)
            if cheap or new >= NEW_LEVEL_GAIN and way[1] <= self.most * new / most:
                out.append(way)
                top = {m: max(top[m], x) for m, x in way[2].items()}
        return out

    def kind(self, phase):
        return json.dumps([phase["shape"], crossed(self.s, phase)])

    def merit(self, v, cost):
        return self.worth(v) - NEW_LEVEL_GAIN / 3 * math.log2(self.cost + cost)

    def others(self, ways):
        kinds, most = collections.defaultdict(list), max((self.worth(v) for *_, v, _ in ways), default=0)
        for t in sorted(self.ways(1 << 30), key=lambda t: -self.merit(t[2], t[1])):
            if t[1] <= self.most and self.worth(t[2]) > most / 3 and all(self.kind(t[0]) != self.kind(p) for p, *_ in ways):
                kinds[self.kind(t[0])].append(t)
        out = {}
        for t in sorted(self.tidied([t for l in kinds.values() for t in l[:3]]), key=lambda t: -self.merit(t[2], t[1])):
            if self.worth(t[2]) > most / 3:
                out.setdefault(self.kind(t[0]), t)
        return [t for k, t in out.items() if all(k != self.kind(p) for p, *_ in ways)]


def room(e, run, hi):
    x, y, *more = ((n, run(n)) for n in PROBED_SIZES)
    if not x[1] or not y[1]:
        return 0, 0
    (n, x), (k, y), tops = x, y, []
    for m, top in e.schema.maxima.items():
        old, new = x["meters"][m], y["meters"][m]
        by = (new - old) / (k - n)
        if new > old > 0 and all(a["meters"][m] >= min(0.9 * top, 0.75 * (new + (i - k) * by)) for i, a in more if a and i <= hi):
            tops.append(top / by)
    full = min(hi, int(min(tops))) if tops else 0
    return full, (y["spent"] - x["spent"]) / (k - n) * full


LINKS = {
    "chain": lambda y: [(1, y - 1, lambda o, j: {"b": 0, "k": [o, j], "n": 1})],
    "star": lambda y: [(1, y - 1, lambda o, j: {"b": 0, "k": [o, 0], "n": 1})],
    "gather": lambda y: [(1, y - 2, None), (y - 1, 1, lambda o, j: {"b": 0, "k": [o, 0], "n": y - 1, "e": 1})],
    "halves": lambda y: [(1, y - y // 2 - 1, None), (y - y // 2, y // 2, lambda o, j: {"b": 0, "k": [o, 0], "n": y - y // 2, "e": 1})],
}
JOINED = {"chain": lambda y: y - 1, "star": lambda y: y - 1, "gather": lambda y: y - 1, "halves": lambda y: (y - y // 2) * (y // 2)}


class Groups:
    def __init__(self, engine, call, link, numbers, new, old, tie=None):
        self.e, self.call, self.link, self.numbers, self.twin, self.new, self.old, self.tie = engine, call, link, numbers, self, new, old, tie
        args = engine.schema.calls[call]["args"]
        self.least = 3 if old["kind"] == "list" else 1
        self.free = [a for a in args if a["kind"] == "int"]
        self.hi, self.level, self.cost, self.links = self.new["hi"] + 1, {}, {}, None

    def holds(self, n):
        return {self.new["of"]: (n[0] * n[1], n[1])}

    def known(self, n):
        return self.cost.get(n, 0)

    def steps(self, n, order=ROW_ORDER, level=None, cut=False):
        (x, y), out = n, []
        level, links = self.fit(y) if level is None else level, LINKS[self.link](y)
        if cut:
            first, many, old = links.pop()
            links += [(first, many - 1, old), (first + many - 1, 1, None)]
        swap = order[2] and order[0] != "shuffle"
        for first, many, old in [(0, 1, None), *links]:
            if many < 1:
                continue
            def value(b, o, j):
                return {"b": b, "k": [j, o] if swap else [o, j]}
            own = value(first, y, 1)
            a, parent = {self.new["name"]: own}, [] if self.old["kind"] == "list" else own
            if old:
                v = old(y, 1)
                parent = {**v, "k": v["k"][::-1] if swap else v["k"]} if self.old["kind"] == "list" else value(v["b"], *v["k"])
            if not self.tie:
                a[self.old["name"]] = parent
            for z in self.free:
                how = self.numbers.get(z["name"])
                low = min(z["hi"], z["lo"] * 2 ** level) if how is None else z["lo"]
                a[z["name"]] = low if how in (None, "low") else value(low + first if how == "rising" else low + y - first, 0, 1 if how == "rising" else -1)
            step = [{"c": self.call, "a": a}, *([{"c": self.tie[0], "a": {self.tie[1]: own, self.old["name"]: parent}}] if self.tie and (old or cut) else [])]
            out.append({"n": many, "s": [{"n": x, "s": step}]} if swap else {"n": x, "s": [{"n": many, "s": step}]})
        return [], out if swap or len(out) == 1 else [{"n": x, "s": [z["s"][0] for z in out]}]

    def adder(self, n):
        low = 2 ** self.fit(n[1])
        numbers, parent = {z["name"]: min(z["hi"], z["lo"] * low) for z in self.free}, {self.old["name"]: [0] if self.old["kind"] == "list" else 0}
        if self.tie:
            return [{"c": self.call, "a": {self.new["name"]: 1, **numbers}}, {"c": self.tie[0], "a": {self.tie[1]: 1, **parent}}]
        return [{"c": self.call, "a": {self.new["name"]: 1, **parent, **numbers}}]

    def run(self, n, level=None, cap=2e9, cut=False, digest="none"):
        pre, body = self.steps(n, level=level, cut=cut)
        return whole(self.e.ask({"steps": pre + body, "digest": digest}, cap))

    def good(self, n, level, cap=2e9):
        if self.hi < n[0] * n[1]:
            return False
        if self.old["kind"] == "id":
            a = self.run(n, level, cap, digest="end")
            b = a and n[0] * n[1] in a["meters"].values() and self.run(n, level, cap, True, "end")
            self.cost[n] = a["spent"] if a else 0
            return bool(b) and a["shape"] != b["shape"]
        if self.links is None:
            a = whole(self.e.ask({"steps": [{"c": self.call, "a": {**{z["name"]: z["lo"] for z in self.free}, self.new["name"]: {"b": 0, "k": [1]}}, "n": 15}], "digest": "none"}, cap))
            self.links = [m for m, v in a["meters"].items() if not v] if a else []
        a = self.run(n, level, cap)
        if a:
            self.cost[n] = a["spent"]
        return bool(a) and n[0] * n[1] in a["meters"].values() and n[0] * JOINED[self.link](n[1]) in [a["meters"][m] for m in self.links]

    def fit(self, y):
        if y not in self.level:
            top = max((math.ceil(math.log2(a["hi"] / a["lo"])) for a in self.free if a["lo"] > 0 and a["name"] not in self.numbers), default=0)
            self.level[y] = next((l for l in range(top + 1) if self.good((self.least, y), l)), None)
        return self.level[y] or 0

    def learn(self):
        self.fit(5)
        if self.level[5] is None:
            return False
        lo, hi = 5, 10
        while self.fit(hi) is not None and self.level[hi] is not None and hi < self.hi // self.least:
            lo, hi = hi, 2 * hi
        while hi - lo > 1:
            y = (lo + hi) // 2
            self.fit(y)
            lo, hi = (y, hi) if self.level[y] is not None else (lo, y)
        self.corners = []
        for y in dict.fromkeys((lo, max(2, round(lo ** 0.5)))):
            level, top = self.fit(y), max(1, (self.hi - 64) // y)
            full, cost = room(self.e, lambda n: self.run((n, y), level), top)
            part = min(1, self.e.budget / 50 / max(1, cost))
            full, cost = int(full * part), cost * part
            if full > 16:
                self.cost[full, y] = cost
                self.corners.append((full, y))
            for part in (30000,) if self.corners and self.corners[-1][1] == y else (3000, 30000):
                x = top
                while x > 1 and not self.good((x, y), level, self.e.budget / part):
                    x //= 2
                if (x > 1 or self.least == 1) and (x, y) not in self.corners:
                    self.corners.append((x, y))
        return bool(self.corners)


def learned(e, made):
    for f, new in zip(made, e.map(lambda f: f.learn() and {k: v for k, v in vars(f).items() if k not in ("e", "twin")}, made)):
        vars(f).update(new or {})
        if new:
            yield f


def numbered(e, known):
    makers, pairs = collections.defaultdict(list), []
    for n, c in e.schema.calls.items():
        ids = [a for a in c["args"] if a["kind"] == "id"]
        if c.get("auto") or n in e.schema.build or n in e.schema.outside or not ids or len({a["of"] for a in ids}) > 1 or ids[0]["of"] in known:
            continue
        if len(ids) == 1:
            makers[ids[0]["of"]].append((n, ids[0]))
        elif len(ids) == 2:
            pairs += [(n, *ids), (n, *ids[::-1])]
    return [Groups(e, m, link, {}, x, old, tie) for n, new, old in pairs for m, x, tie in [(n, new, None), *((m, x, (n, new["name"])) for m, x in makers[new["of"]])] for link in ("chain", "star")]


def linkers(e):
    out = []
    for n, c in e.schema.calls.items():
        ids = [a for a in c["args"] if a["kind"] == "id"]
        if c.get("auto") or n in e.schema.build or n in e.schema.outside or len(ids) != 1 or not any(a["kind"] == "list" and a["of"] == ids[0]["of"] for a in c["args"]):
            continue
        zero = [a["name"] for a in c["args"] if a["kind"] == "int" and a["lo"] == 0]
        for link in LINKS:
            for how in itertools.product(("low", "rising", "falling"), repeat=len(zero)):
                out.append(Groups(e, n, link, dict(zip(zero, how)), ids[0], next(a for a in c["args"] if a["kind"] == "list" and a["of"] == ids[0]["of"])))
    out = list(learned(e, out))
    return [*out, *learned(e, numbered(e, {f.new["of"] for f in out}))]


def single(e, phase, shape, rounds, more=()):
    phase, steps = {**phase, "shape": shape}, []
    now = reach(e, phase, rounds, {})
    return {"steps": [*defined(e, phase, {}, now), stretch(e, phase, 0, rounds, {})], "digest": "none", **({"tries": [{"steps": [p], "digest": "none", "max_ins": int(SHORT_RUN_CAP)} for p in more]} if more else {})}


def largest(e, phase, all_shapes):
    s = e.schema
    base = {b: args for b, args in reversed(all_shapes)}

    def tried(l):
        rs = e.map(lambda q: whole(e.ask(single(e, phase, q, 1), 2e9)), l)
        return [r["meters"] if r and r["steps"][-1]["calls"] and not r["steps"][-1]["skipped"] else None for r in rs]

    plain = {b: m for (b, _), m in reversed(list(zip(all_shapes, tried(all_shapes))))}
    jobs, pairs = [], []
    for q, m in zip(all_shapes, tried(all_shapes)):
        k = next((k for k, x in q[1].items() if x != base[q[0]][k]), None)
        jobs.append((q, m, k))
        spec = {a["name"]: a for a in s.calls[q[0]]["args"]}
        if k is None or m is None or m != plain[q[0]] or spec[k].get("options"):
            continue
        for a in s.calls[q[0]]["args"][1:]:
            x = base[q[0]][a["name"]]
            if a["name"] == k:
                continue
            if a.get("options"):
                other = [{**x, "b": o} if a["kind"] == "list" else o for o in range(1, len(a["options"]))]
            else:
                other = [a["lo"] + 1] if a["kind"] == "int" else []
            for w in other:
                pairs.append(((q[0], {**q[1], a["name"]: w}), (q[0], {**base[q[0]], a["name"]: w}), k))
    got = tried([q for both, alone, _ in pairs for q in (both, alone)])
    jobs += [(both, mb, k) for (both, _, k), mb, ma in zip(pairs, got[::2], got[1::2]) if mb != ma]

    def fitting(job):
        q, m, k = job
        if m or k is None:
            return q if m else None
        x = q[1][k]
        many = isinstance(x, dict)
        lo, hi = 0, x["n"] if many else x
        sized = lambda z: (q[0], {**q[1], k: {**x, "n": z} if many else z})
        while hi - lo > 1:
            t = sorted({lo + (hi - lo) * i // 8 for i in range(1, 8)} - {lo, hi})
            good = [z for z, w in zip(t, tried([sized(z) for z in t])) if w]
            lo = max(good + [lo])
            hi = min([z for z in t if z > lo] + [hi])
        return sized(lo) if lo > 1 else None
    return [q for q in e.map(fitting, jobs) if q]


def price(e, phases, all_shapes, probes):
    top, use, most = {}, {}, {}
    jobs = [(i, k) for i in range(len(all_shapes)) for k in range(len(phases))]
    for job, a in zip(jobs, e.map(lambda j: whole(e.ask(single(e, phases[j[1]], all_shapes[j[0]], 4, probes), 1e10)), jobs)):
        if not a:
            continue
        i, k = job
        use[job] = a["meters"], a["setup"]
        for m, x in e.schema.maxima.items():
            if a["meters"][m] > most.get(m, (0,))[0]:
                most[m] = a["meters"][m], i, k
            z = max((most_expensive(e.schema, t) for t in (a, *a["tries"]) if t.get("ok") and not t.get("stopped")), default=0) * x / a["meters"][m] if a["meters"][m] else 0
            if z > top.get((m, k), (0,))[0]:
                top[m, k] = z, i
    out = {}
    expensive = {(i, k) for (_, k), (_, i) in top.items()}
    for i, k in sorted(expensive | {(i, k) for m, (x, i, k) in most.items() if x > max(use[job][0][m] for job in expensive) / EQUAL_FILL_SHARE}):
        u, spent = use[i, k]
        t = min((j for j in range(len(all_shapes)) if (j, k) in use and all(abs(use[j, k][0][q] - u[q]) <= 0.001 * u[q] for q in u)), key=lambda j: use[j, k][1])
        part = use[t, k][1] / spent
        out[i] = (t, part) if part < 0.5 else (i, 1)
    return out


def probes(schema, build=False):
    out = []
    for n, c in schema.calls.items():
        if c.get("auto") or (n in schema.build) != build:
            continue
        p = []
        for a in c["args"]:
            if a["kind"] == "list":
                p.append([{"b": bounds(a)[0], "n": k, "e": 1} for k in ((1, 4) if not a.get("options") and a["of"] != "int" else (1,))])
            else:
                p.append([0] if a["kind"] == "id" else list(range(len(a["options"]))) if a.get("options") else sorted(set(bounds(a))))
        base = [v[0] for v in p]
        out += [{"c": n, "a": dict(zip([a["name"] for a in c["args"]], q))} for q in [base, *([*base[:i], v, *base[i + 1:]] for i, l in enumerate(p) for v in l[1:])]]
    return out


def filled(e, way, part=1, over=3):
    (x, y), cap = way.corners[0], over * way.cost / part + STATE_SLACK
    before, body, used = way.program((max(1, x // part), y if x >= part else max(1, x * y // part)))
    a = whole(e.ask({"steps": before + body, "digest": "none", "tries": [{"steps": [], "digest": "none"}]}, cap, state=named(before + body)))
    way.seen = a["meters"] if a and part == 1 else way.seen
    return a and (before + body, used, a["meters"], a["setup"])


def spread(e, way):
    for i, p in enumerate(way.phases):
        for j, (level, call, args) in enumerate(p["parts"]):
            for a in e.schema.calls[call]["args"]:
                for v in [v for v in (a["lo"], a["hi"]) if v != args.get(a["name"], a["lo"])] if a["kind"] == "int" else ():
                    parts = [*p["parts"][:j], [level, call, {**args, a["name"]: v}], *p["parts"][j + 1:]]
                    yield Way(e, [*way.phases[:i], {**p, "parts": parts}, *way.phases[i + 1:]], way.cost)


def named_by(schema, shape):
    b, args = shape
    return max((args[a]["n"] for a, _, longest in schema.objects[b] if longest), default=1) - 1


def alike(x, y, more=2):
    return all(v <= more * max(NOTICED_LEVEL, y.levels[m]) and y.levels[m] <= 2 * max(NOTICED_LEVEL, v) for m, v in x.levels.items())


def different(ways, most):
    out = []
    for w in sorted(ways, key=lambda w: w.cost):
        if not any(alike(w, f, FULLER_FACTOR) and (w.cost < DISTINCT_COST_FACTOR * f.cost or w.cost > most) for f in out):
            out.append(w)
    return out


def cheaper(e, ways, climb, most):
    expensive = [f for f in ways if f.cost > most and f.phases[0]["shape"] and not any(alike(f, g) and g.cost < f.cost / DISTINCT_COST_FACTOR for g in ways)]
    few = [(f, Way(e, [{**p, "shape": q} for p in f.phases], f.cost / DISTINCT_COST_FACTOR)) for f in expensive for q in climb.shapes if q != f.phases[0]["shape"]]
    out = []
    for (f, w), a in zip(few, e.map(lambda t: filled(e, t[1], over=1), few)):
        if a:
            w.cost, w.levels = a[3], climb.levels(a[2])
            out += [w] * alike(f, w)
    return out


def turned(e, ways, climb, money):
    more = []
    for f in ways:
        p = f.phases[0]
        for j, (level, call, args) in enumerate(p["parts"]) if crossed(e.schema, p) else ():
            for a in e.schema.calls[call]["args"]:
                for v in [v for v in range(len(a["options"])) if v != args.get(a["name"], 0)] if a["kind"] == "choice" else ():
                    parts = [*p["parts"][:j], [level, call, {**args, a["name"]: v}], *p["parts"][j + 1:]]
                    for n in {p["inner"], *(x for x in e.schema.maxima.values() if 1 < x < p["inner"])}:
                        more.append(Way(e, [{**p, "inner": n, "parts": parts}], f.cost * n / p["inner"]))
                        more[-1].old = f.levels

    def tried(ways, part, money):
        ways, out = sorted(ways, key=lambda w: w.cost), []
        jobs = [w for w, paid in zip(ways, itertools.accumulate(w.cost / part for w in ways)) if paid < money]
        for w, a in zip(jobs, e.map(lambda w: filled(e, w, part), jobs)):
            if a:
                w.levels, w.cost = climb.levels(a[2]), part * a[3]
                out.append(w)
        return sorted(out, key=lambda w: w.cost)

    small = []
    for w in tried(more, SMALL_COPY_DIVISOR, money / 2):
        if not any(alike(w, f) for f in small) and any(x > 2 * w.old[m] for m, x in w.levels.items()):
            small.append(w)
    return tried(small, 1, money / 2)


def heavier(e, ways, climb, shapes):
    full = max((f for f in ways if crossed(e.schema, f.phases[0]) and f.phases[0]["shape"]), key=lambda f: (f.phases[0]["rounds"] * f.phases[0]["inner"], -f.cost), default=None)
    if not full or not set(reach(e, full.phases[0], 1, {})) & e.schema.owned:
        return []
    phase, out = full.phases[0], []
    side = "rounds" if any(reach(e, phase, 2, {})[k] > n for k, n in reach(e, phase, 1, {}).items() if k in e.schema.owned) else "inner"
    few = [Way(e, [{**phase, "shape": q, side: min(SMALL_ROUNDS, phase[side])}], full.cost / 3) for q in shapes if q != phase["shape"]]
    for w, a in zip(few, e.map(lambda w: filled(e, w), few)):
        many = int(full.cost * w.phases[0][side] / a[3]) if a else 0
        if SMALL_ROUNDS < many < phase[side]:
            out.append(Way(e, [{**w.phases[0], side: min(many, phase[side] // 2)}], full.cost))
            out[-1].corners, out[-1].levels = out[-1].corners[:1], climb.levels(a[2])
    return out


def arrivals(e, phases):
    s, first = e.schema, phases[0]
    held, named = reach(e, first, first["rounds"], {}), {call for p in phases for _, call, _ in p["parts"]}
    for call, c in s.calls.items():
        ids = [a for a in c["args"] if is_object(a)]
        choices = [a for a in c["args"] if a["kind"] == "choice"]
        if not c.get("auto") and call not in named and call not in s.build and call not in s.outside and choices and [a["kind"] for a in ids] == ["id"] and held.get(ids[0]["of"], 0) > 1:
            of = ids[0]["of"]
            came = [[level, n, {k: {**v, "new": 0} if numbering(v) and any(a["name"] == k and is_object(a) and a["of"] == of for a in s.calls[n]["args"]) else v for k, v in args.items()}] for level, n, args in first["parts"]]
            for a in choices:
                for v in range(1, len(a["options"])):
                    args = {**{b["name"]: bounds(b)[0] for b in c["args"] if b["kind"] != "list"}, ids[0]["name"]: {"how": "outer", "by": 1, "new": 1}, a["name"]: v}
                    yield (call, a["name"], v), [{"parts": [[0, call, args]], "inner": 1, "rounds": min(held[of], ids[0]["hi"] + 1), "shape": first["shape"]}, {**first, "parts": came}, *phases[1:]]


def brought(e, phases):
    yield (), phases
    for i, p in enumerate(phases):
        for j, (level, call, args) in enumerate(p["parts"]):
            for a in e.schema.calls[call]["args"]:
                for v in [v for v in range(len(a["options"])) if v != args.get(a["name"], 0)] if a["kind"] == "choice" else ():
                    yield (i, j, a["name"], v), [*phases[:i], {**p, "parts": [*p["parts"][:j], [level, call, {**args, a["name"]: v}], *p["parts"][j + 1:]]}, *phases[i + 1:]]
    yield from arrivals(e, phases)


def meetings(e, used):
    s = e.schema
    for call, c in s.calls.items():
        ids = [a for a in c["args"] if a["kind"] == "id" and used.get(a["of"], 0) > 1]
        for a, b in itertools.permutations(ids, 2) if not c.get("auto") and call not in s.build and call not in s.outside else ():
            if a["of"] != b["of"]:
                args = {q["name"]: bounds(q)[0] if not is_object(q) else 0 for q in c["args"] if q["kind"] != "list"}
                yield (call, a["name"]), {"parts": [[1, call, {**args, a["name"]: {"how": "outer", "by": 1, "new": 0}, b["name"]: {"how": "inner", "by": 1, "new": 0}}]], "inner": min(used[b["of"]], b["hi"] + 1), "rounds": min(used[a["of"]], a["hi"] + 1), "shape": None}


def meet(e, job, only=None, least=1e7):
    before, used, price = job
    rows, tries = [t for t in meetings(e, used) if only in (None, t[0])], []
    marks = {id(p): [*(1 << k for k in range(p["rounds"].bit_length()) if 1 << k < p["rounds"]), p["rounds"]] for _, p in rows}
    for _, p in rows:
        tries.append({"steps": [stretch(e, p, x, y - x, used) for x, y in zip([0, *marks[id(p)]], marks[id(p)])], "digest": "none", "max_ins": int(price + least)})
    a = whole(e.ask({"steps": before, "digest": "none", "tries": tries}, STATE_CAP_MARGIN * price + 2 * (price + least) * len(tries), state=named(before))) if tries else None
    out = []
    for (name, p), t in zip(rows, a["tries"] if a else ()):
        done = 0
        for z, n in list(zip(t.get("steps", ()), marks[id(p)]))[:-1 if t.get("stopped") else None]:
            done += z["ins"] + CALL_OVERHEAD * (z["calls"] + z["skipped"])
            out.append((name, n / p["rounds"], done / (n * p["inner"]), z["meters"]))
    return [x for x in out if x[-1]]


def small(way):
    return [{**p, "rounds": min(SMALL_ROUNDS, p["rounds"]), "inner": min(SMALL_ROUNDS, p["inner"])} for p in way.phases]


def dealt(e, way):
    first, *more = way.phases
    ids = [a for _, call, _ in first["parts"] for a in e.schema.calls[call]["args"] if a["kind"] == "id"]
    moves = lambda args, a: numbering(args.get(a["name"])) and (args[a["name"]]["how"] != "outer" or first["rounds"] <= a["hi"] + 1)
    still = [a for a in ids if not any(moves(args, a) for _, call, args in first["parts"] if a in e.schema.calls[call]["args"]) and a["of"] not in e.schema.owned]
    inner = min([a["hi"] + 1 for a in still], default=1)
    if first["inner"] > 1 or not 1 < inner < first["rounds"]:
        return []
    turn = lambda a, v: {"how": "inner", "by": 1, "new": 1} if a in still else {**v, "how": "both"} if numbering(v) else v
    parts = [[1, call, {**args, **{a["name"]: turn(a, args[a["name"]]) for a in e.schema.calls[call]["args"] if a["name"] in args}}] for _, call, args in first["parts"]]
    return [Way(e, [{**first, "parts": parts, "inner": inner, "rounds": math.ceil(first["rounds"] / inner)}, *more], way.cost)]


def tied(e, ways, climb, money, every=()):
    def state(job):
        _, phases, cost = job
        before, body, used = Way(e, phases, cost).program((phases[0]["rounds"], phases[0]["inner"]))
        a = whole(e.ask({"steps": before + body, "digest": "none", "tries": [{"steps": [], "digest": "end"}]}, 3 * cost + STATE_SLACK, state=named(before + body)))
        return a and (before + body, used, a["setup"]), a and a["tries"][0]

    def kept(jobs):
        plain, out, same = {}, [], set()
        for ((f, label), *_), (at, a) in zip(jobs, e.map(state, jobs)):
            look = a and json.dumps([id(f), a.get("shape"), a.get("digest"), a["meters"]])
            if at and look not in same:
                same.add(look)
                if not label and climb.worth(climb.levels(a["meters"])):
                    plain[id(f)] = a["meters"]
                if id(f) in plain and all(a["meters"][m] >= 0.9 * v for m, v in plain[id(f)].items()):
                    out.append(((f, label), at, a["meters"]))
        return out

    end, bases, jobs = e.spent + money, {}, []
    ways = [f for f in ways if f.cost < e.budget / TIED_STATE_DIVISOR and not any(crossed(e.schema, p) for p in f.phases)]

    def lifting(phases):
        seen, most = [], {}
        for p, (at, a) in zip(phases, e.map(state, [(None, small(Way(e, [p], 0)), SMALL_STATE_COST) for p in phases])):
            if at:
                seen.append((climb.levels(a["meters"]), p))
        for m in e.schema.maxima:
            x = max((v[m] for v, _ in seen), default=0)
            if x:
                p = min((climb.worth(v), i, p) for i, (v, p) in enumerate(seen) if v[m] >= 0.99 * x)[2]
                most[json.dumps(p)] = p
        return list(most.values())

    first = every[0] if every else None
    simple = [{**p, "rounds": SMALL_ROUNDS, "shape": first} for n in climb.calls if len({of for _, of, longest in e.schema.objects[n] if not longest}) > 1 for p in climb.simple(n) if p["inner"] == 1]
    simple = [{**p, "shape": q} for p in lifting(simple) for q in every or [None]]
    grown = [climb.stretch([[p]], e.budget / TIED_RUN_DIVISOR)[:2] for p in lifting(simple)]
    plain = [Way(e, [p], cost) for p, cost in grown if p]
    for f in [*plain, *ways, *(g for f in ways for g in dealt(e, f))]:
        bases.setdefault(json.dumps(f.phases), f)
    for g in bases.values():
        jobs += [((g, label), p, SMALL_STATE_COST) for label, p in brought(e, small(g))]
    few, jobs = kept(jobs), []
    later = lambda f: all(f is not g for g in plain)
    for (g, label), *_ in sorted(few, key=lambda t: (later(t[0][0]), t[0][0].cost)):
        (x, y), part = g.corners[0], SMALL_COPY_DIVISOR
        phases = dict(brought(e, g.sized((max(1, x // part), y if x >= part else max(1, x * y // part))))).get(label)
        if phases and g.cost < e.budget / TIED_STATE_DIVISOR:
            jobs.append(((g, label), phases, g.cost / part + 1e6))
    states = kept([job for job, paid in zip(jobs, itertools.accumulate(job[2] for job in jobs)) if paid < money / 3])
    states = [x for x, paid in zip(states, itertools.accumulate(3 * at[2] for _, at, _ in states)) if e.spent + paid < end]
    rows, seen, out = [], [v for *_, v in states], []
    for (what, _, _), l in zip(states, e.map(lambda x: meet(e, x[1]), states)):
        rows += [(what, *x) for x in l]
    top = {m: max(v[m] for v in [*seen, *(x[-1] for x in rows)]) for m in next(iter(seen), ())}

    def rank(v, part=1):
        return climb.worth({m: min(1, part * x) for m, x in climb.levels(v).items()}) + 0.1 * sum(x / top[m] for m, x in v.items() if m not in e.schema.maxima and top[m])

    own = {(id(f), label): v for (f, label), _, v in states}
    best, free = collections.defaultdict(list), [m for m in top if m not in e.schema.maxima and top[m]]
    for (f, label), name, n, each, v in rows:
        if all(any(x > MUCH_FULLER_FACTOR * w[m] for m, x in v.items()) for w in seen) and (not free or any(v[m] > MUCH_FULLER_FACTOR * own[id(f), label][m] for m in free)):
            best[id(f), label, name].append((climb.worth(climb.levels(v)), n, each, v, f))
    best = [(max(rank(t[3], SMALL_COPY_DIVISOR) for t in l), k, max((t for t in l if t[0] >= max(l, key=lambda t: t[0])[0] - WORTH_TOLERANCE), key=lambda t: t[1])) for k, l in best.items()]
    for _, (at, label, name), (*_, f) in sorted(best, key=lambda t: (later(t[2][-1]), -t[0])):
        if len(out) <= TIED_WAYS + 2 and all(at != k for k, _ in out) and (e.spent < end or not later(f)):
            phases = dict(brought(e, f.sized(f.corners[0])))[label]
            now, _ = state((None, phases, COST_GUESS_MARGIN * f.cost))
            p = now and dict(meetings(e, now[1])).get(name)
            l = [(climb.worth(climb.levels(v)), n, each, v) for _, n, each, v in meet(e, now, name, e.budget / TIED_RUN_DIVISOR)] if p else []
            if l:
                _, n, each, v = max((t for t in l if t[0] >= max(l, key=lambda t: t[0])[0] - WORTH_TOLERANCE), key=lambda t: t[1])
                rounds = round(p["rounds"] * n)
                w = Way(e, [*phases, {**p, "rounds": rounds}], now[2] + each * p["inner"] * rounds)
                w.corners, w.levels, w.meters = w.corners[:1], climb.levels(v), v
                out.append((at, w))
    few = []
    for w in sorted((w for _, w in out), key=lambda w: -rank(w.meters)):
        if all(max(w.cost, f.cost) > DISTINCT_COST_FACTOR * min(w.cost, f.cost) or any(abs(x - f.meters[m]) > 0.1 * max(x, f.meters[m]) for m, x in w.meters.items()) for f in few):
            few.append(w)
    return few[:TIED_WAYS]


def shared(e, ways):
    s, jobs = e.schema, []
    for f in ways:
        q = f.phases[0]["shape"]
        lists = [a for a, _, longest in s.objects[q[0]] if longest] if q else []
        if lists and f.cost < e.budget / 100:
            (x, y), part = f.corners[0], SMALL_COPY_DIVISOR
            for shape in (q, (q[0], {**q[1], **{a: {"b": 0, "k": [0], "n": 1, "e": 0} for a in lists}})):
                jobs.append((f, [{**p, "shape": shape} for p in f.sized((max(1, x // part), y if x >= part else max(1, x * y // part)))], shape))

    def costs(job):
        f, phases, _ = job
        before, body, _ = Way(e, phases, f.cost).program((phases[0]["rounds"], phases[0]["inner"]))
        a = whole(e.ask({"steps": before + body, "digest": "none", "tries": [{"steps": [z], "digest": "none", "max_ins": int(f.cost / SMALL_COPY_DIVISOR + TRY_SLACK)} for z in probes(s)]}, 4 * f.cost + 1e9, state=named(before + body)))
        out = collections.Counter()
        for t in a["tries"] if a else ():
            out |= collections.Counter({n: c["max"] for n, c in t.get("calls", {}).items() if n not in s.build})
        return a and a["setup"], out

    got, best = e.map(costs, jobs), (2, None)
    for (f, _, _), (paid, old), (_, _, shape), (price, new) in zip(jobs[::2], got[::2], jobs[1::2], got[1::2]):
        gain = max((c / max(NEGLIGIBLE_COST, old[n]) for n, c in new.items()), default=0)
        if price and paid and gain > best[0]:
            best = gain, Way(e, [{**p, "shape": shape} for p in f.phases], COST_GUESS_MARGIN * f.cost), f
    if best[1]:
        best[1].corners, best[1].levels = best[2].corners[:1], best[2].levels
    return [w for w in best[1:2] if w]


def on(e, way, climb, money):
    end, most, shapes, seed = e.spent + money, climb.most, climb.shapes, climb.seed
    expensive = way.cost > min(most, money) / 2
    phase, cost, _ = (None, 0, 0) if expensive else climb.stretch([way.phases], min(most, money) / 2)
    way = Way(e, [phase], cost) if phase else way
    state = filled(e, way, over=LOOSE_CAP_MARGIN if expensive else 3)
    if not state:
        return None
    if expensive:
        way.cost, way.levels = state[3], climb.levels(state[2])
        return way
    while state:
        climb = Climb(e, shapes, most, seed, *state)
        way.cost, best = state[3], climb.worth(climb.full)
        way.levels = climb.full
        others = [way, *spread(e, way)] if climb.table else []
        part = 1 if len(others) * way.cost < (end - e.spent) / 4 else SMALL_COPY_DIVISOR
        got = [(climb.worth(climb.levels(s[2])) if s else 0, -i) for i, s in enumerate(e.map(lambda w: filled(e, w, part), others))]
        better = filled(e, others[-max(got)[1]]) if got and max(got)[0] > got[0][0] + SLIGHT_LEVEL_GAIN else None
        if better:
            way, state = others[-max(got)[1]], better
            continue
        if not climb.table or e.spent + 2 * way.cost > end:
            break
        ways = climb.tidied(sorted(climb.climb(money / 32, way.phases).ways(1), key=lambda t: -climb.worth(t[2]))[:2])
        phase, cost, v = climb.stretch(ways, min(most / 2, max(1.5 * way.cost, money / 64))) if ways else (None, 0, climb.full)
        if not phase or climb.worth(v) < best + SLIGHT_LEVEL_GAIN or way.cost + cost > most:
            break
        new = Way(e, [*way.phases, phase], way.cost + cost)
        state = filled(e, new)
        if state and climb.worth(climb.levels(state[2])) > best + SLIGHT_LEVEL_GAIN:
            way = new
        else:
            break
    return way


def solve(e, seed=0):
    all_shapes, most = shapes(e.schema), STATE_SHARE * e.budget
    learn = LEARN_SHARE * min(e.budget, LEARN_BUDGET_CAP)
    empty = e.ask({"steps": [], "digest": "none"}, 1e8)["meters"]
    climb, twins = Climb(e, all_shapes[:1] or [None], most, seed, base=empty).climb(learn), {}
    owned = {}
    for p in climb.best(48):
        for part in p["parts"] if all_shapes else ():
            q = climb.plain({**p, "parts": [[0, part[1], {k: {**v, "by": 1} if numbering(v) else v for k, v in part[2].items()}]], "inner": 1})
            if any(n > 1 for k, n in reach(e, q, 2, {}).items() if k in e.schema.owned):
                owned.setdefault(climb.key(q), (q, p))
    runs = e.map(lambda x: whole(e.ask(single(e, x[0], all_shapes[0], 4), SHORT_RUN_CAP)), owned.values())
    owned = {k: x for (k, x), a in zip(owned.items(), runs) if a and a["steps"][-1]["calls"] and not a["steps"][-1]["skipped"] and any(a["meters"][m] > empty[m] for m in e.schema.maxima)}
    if owned:
        single_parts, whole_phases = zip(*list(owned.values())[:8])
        apart = list({q["parts"][0][1]: q for q in reversed(single_parts)}.values())[:2]
        all_shapes = largest(e, single_parts[0], all_shapes)
        twins = price(e, apart, all_shapes, probes(e.schema))
        used = list(dict.fromkeys([*twins, *(j for j, _ in twins.values())]))
        climb.shapes = [all_shapes[i] for i in used]
        climb.table = {m: {k: t for k, t in l.items() if not set(reach(e, t[1], 1, {})) & e.schema.owned} for m, l in climb.table.items()}
        climb.climb(learn, [{**p, "shape": all_shapes[i]} for p in whole_phases for i in used], (1,), 1)
    left, out = FURTHER_SHARE * e.budget, []
    climb.sure(learn / 2, learn / PHASES_PER_BATCH)
    ways = climb.chosen(climb.tidied(climb.chosen(climb.ways())))
    ways += climb.others(ways)
    for again in range(FILL_ROUNDS):
        for p, cost, *_ in ways:
            spent = e.spent
            out += [f for f in [on(e, Way(e, [p], cost), climb, 0.75 * left)] if f]
            left -= e.spent - spent
        tried = [*(tried if again else ()), *(p for p, *_ in ways)]
        top = {m: max([f.levels[m] for f in out], default=x) for m, x in climb.full.items()}
        ways, left = climb.chosen([t for t in climb.ways(PHASES_PER_KIND) if t[0] not in tried], top), max(left, FURTHER_SHARE * e.budget / 4)
    most = max(e.budget / 100, LARGE_STATE_COST)
    out = different([*out, *cheaper(e, out, climb, most), *turned(e, out, climb, FURTHER_SHARE * e.budget / 4)], most)
    for f in out:
        for i, (j, part) in twins.items():
            if i != j and f.phases[0]["shape"] == all_shapes[i] and not any(alike(f, g) and g.cost < f.cost for g in out):
                twin = Way(e, [{**p, "shape": all_shapes[j]} for p in f.phases], part * f.cost)
                state = filled(e, twin)
                if state and alike(f, types.SimpleNamespace(levels=climb.levels(state[2]))):
                    f.twin, twin.cost = twin, state[3]
    named = [q for q in all_shapes if named_by(e.schema, q)] if owned else []
    large = [min(named, key=lambda q: named_by(e.schema, q))] if named else [all_shapes[i] for i in list(twins)[:1]]
    return [*out, *heavier(e, out, climb, large), *tied(e, out, climb, TIED_SHARE * e.budget, all_shapes), *shared(e, out), *linkers(e)]
