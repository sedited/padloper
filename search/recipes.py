from __future__ import annotations

import collections
import itertools
import json
import math
import random

from engine import LARGEST_RUN_DIVISOR, LEARNED_PER_ARGUMENT, PLACES_PER_CALL, Shared, is_plain_list, whole
from steps import bounds, copied_all, is_object, objects, rename_objects

WALK_STEPS, WALK_SHARE = 60, 0.35
PROGRAMS_PER_GROUP, COVERAGE_RUN_CAP = 16, 30_000_000
STEP_FIELDS = "calls", "skipped", "ins"
NEXT_COUNT_FACTOR, COUNTED_METER_TOP = 4, 1000
LEAST_PAYMENT_DIVISOR, LONG_LIST_SHARE = 1000, 0.3
FITTED_STEPS, FITTED_FORMS, FITTED_VALUES, FITTED_RUN_CAP = 3, 4, 8, 1e9
CELL_NEED, CELL_LENGTH, CELL_SEEN, CELL_TAKEN = range(4)


def number(schema, r, a):
    lo, hi = a["lo"], a["hi"]
    m = r.random()
    if m < 0.35:
        return lo
    if m < 0.55:
        return min(hi, lo + 1)
    if m < 0.8:
        return min(hi, lo + int(math.exp(r.random() * math.log(min(hi - lo, 1000) + 1))))
    if m < 0.93:
        return schema.limit(r, a, lo)
    return hi


def value(schema, r, a, few, big, long=True):
    if a["kind"] == "id":
        return a["lo"] + r.randrange(few[a["of"]])
    if a["kind"] == "choice":
        return r.randrange(len(a["options"]))
    if a["kind"] == "int":
        v = number(schema, r, a)
        return v if big or v - a["lo"] <= 100 or v in a.get("learned", ()) else a["lo"]
    if long and is_plain_list(a) and r.random() < LONG_LIST_SHARE:
        return schema.long_list(r, a)
    n = min(a["max_len"], r.choice([1, 1, 2, 3]))
    if a.get("options"):
        return [r.randrange(len(a["options"]))] * n
    return [a["lo"] + r.randrange(3 if a["of"] == "int" else few[a["of"]]) for _ in range(n)]


def walk(schema, r, known=()):
    few = {k: r.choice([2, 3, 4]) for k in sorted(schema.top)}
    calls = [c for c in schema.raw["calls"] if c["name"] not in schema.outside and not c.get("auto")]
    weight = [r.choice([0, 1, 1, 3]) for _ in calls]
    if not any(weight):
        weight[0] = 1
    big = r.random() < 0.05
    share = r.choice([0, 0.2, 0.5, 1]) if known else 0
    out = []
    while len(out) < WALK_STEPS:
        if r.random() < share:
            out += varied(schema, r, r.choice(known)[1], few, big)
            continue
        c = r.choices(calls, weight)[0]
        out.append({"c": c["name"], "a": {a["name"]: value(schema, r, a, few, big, len(out) == WALK_STEPS - 1) for a in c["args"]}})
    return out[:WALK_STEPS]


def varied(schema, r, steps, few, big):
    to = {}
    steps = rename_objects(schema, steps, lambda k, x: to.setdefault((k, x), r.randrange(few[k])))
    for s in steps:
        for a in schema.calls[s["c"]]["args"]:
            if not is_object(a) and r.random() < 0.2:
                s["a"][a["name"]] = value(schema, r, a, few, big, False)
    return steps


def wanted(before, after, by):
    old, new, out = set(map(tuple, before)), set(map(tuple, after)), {}
    for at, x, y in before[::-1]:
        for there, more in (((at, x + by, y), y - x), ((at, x - by, y), x - y), ((at, x, y + by), x - y), ((at, x, y - by), y - x)):
            if there in new and there not in old:
                out.setdefault(more)
    return list(out)


def undamaged(program, a):
    return bool(a) and a.get("ok") and all(k in z for z in a.get("steps", [{}]) for k in STEP_FIELDS if k in program["only"])


def finished_steps(a):
    n = a["cut"][0] if "cut" in a else sum(bool(z["calls"] or z["skipped"]) for z in a["steps"])
    return {**a, "steps": a["steps"][:n]} if a.get("stopped") else a


class Recipes:
    def __init__(self, engine, seed, compared=False):
        self.compared, self.e, self.seed, self.table, self.journal = compared, engine, seed, engine.places, engine.journal
        self.row = {n: PLACES_PER_CALL * i for i, n in enumerate(engine.schema.calls)}
        self.cells = collections.defaultdict(dict)
        self.sums = Shared({"ins": 0, "steps": 0, "turn": 0, "level": 0, "old": 0, "paid": 0, "money": engine.budget / 1000, "walks": 0, "walked": 0, "cuts": 0, "cut": 0, "apart": 0, **{(k, n): 0 for n in self.row for k in ("ins", "steps")}})
        self.jobs, self.own, self.together = engine.jobs, 0, None
        self.known, self.out, self.by, self.raising = set(), [], collections.defaultdict(list), {}
        self.initial_learned = {(n, a["name"]): frozenset(a.get("learned", ())) for n, c in engine.schema.calls.items() for a in c["args"]}
        self.meters = {m: PLACES_PER_CALL - 1 - i for i, (m, top) in enumerate(engine.schema.maxima.items()) if top <= COUNTED_METER_TOP}
        self.journal.on.update(cells=self.open, recipe=self.keep)
        for n, c in engine.schema.calls.items():
            if not c.get("auto") and n not in engine.schema.build:
                self.keep(n, [{"c": n, "a": {a["name"]: [bounds(a)[0]] if a["kind"] == "list" else bounds(a)[0] for a in c["args"]}}])

    def keep(self, call, steps, raised=()):
        key = json.dumps(steps)
        for m in raised:
            self.raising.setdefault(m, steps)
        if key not in self.known:
            self.known.add(key)
            self.out.append((call, steps))
            self.by[call].append(steps)
            if self.compared:
                found = [[s["c"], a["name"], v] for s in steps for a in self.e.schema.calls[s["c"]]["args"] if a["kind"] == "int" and not a.get("options") for v in [s["a"].get(a["name"])] if type(v) is int and v not in (*self.usual(a), *self.e.schema.limits, *a.get("learned", ()))]
                if found:
                    self.e.schema.learn(found)

    def open(self, steps, found):
        for call, edge, need, length in found:
            old = self.cells[call].get(edge)
            if not old or need > old[0] or length < old[1]:
                self.cells[call][edge] = (need, length, steps)

    def at(self, call, edge):
        return 4 * (self.row[call] + edge)

    def need(self, call, edge):
        return max(1, self.table[self.at(call, edge) + CELL_NEED])

    def trace(self, programs, group, exe="worker_cov", stopped=False):
        programs = [{"digest": "none", "only": ["steps", "calls", "skipped", "ins", "cut", *["meters"] * bool(self.meters)], **p} for p in programs]
        if group and len(programs) > 1:
            a = self.e.ask({"group": [{**p, "max_ins": COVERAGE_RUN_CAP} for p in programs]}, COVERAGE_RUN_CAP * len(programs), exe=exe)
            answers = a["group"] if a else [None] * len(programs)
        else:
            answers = [self.e.ask(p, COVERAGE_RUN_CAP, exe=exe) for p in programs]
        return [(finished_steps(a) if stopped else whole(a)) if undamaged(p, a) else None for p, a in zip(programs, answers)]

    def places(self, steps, i):
        now, old = (steps[k].get("meters", {}) if k >= 0 else {} for k in (i, i - 1))
        return [*steps[i].get("cov", ()), *[(at, now[m]) for m, at in self.meters.items() if now.get(m, 0) > old.get(m, 0)]]

    def alike(self):
        programs = [{"steps": self.random(turn), "cov": "each"} for turn in self.turns(PROGRAMS_PER_GROUP)]
        one, other = ([a and [[z["calls"], z["skipped"], sorted(z.get("cov", ()))] for z in a["steps"]] for a in self.trace(programs, group, stopped=True)] for group in (False, True))
        return all(bool(a) == bool(b) and all(x == y for x, y in zip(a or (), b or ())) for a, b in zip(one, other))

    def grouped(self):
        if self.together is None:
            self.together = self.alike()
            self.sums.add("apart", not self.together)
            self.own = self.e.own
        return self.together and not self.sums["apart"]

    def pay(self, kind, least=0):
        own, self.own = self.e.own - self.own, self.e.own
        self.sums.add(kind, own)
        self.sums.add("paid", max(own, least))

    def wide(self, share, paid, done):
        w = self.sums
        return min(PROGRAMS_PER_GROUP, max(1, int((share * w["money"] - w["paid"]) / self.jobs * w[done] / max(1, w[paid]))))

    def random(self, turn):
        return walk(self.e.schema, random.Random(f"{self.seed}/{turn}"), self.out)

    def longer(self, r):
        schema, few = self.e.schema, {k: r.choice([2, 3, 4]) for k in sorted(self.e.schema.top)}
        calls = [c for c in schema.raw["calls"] if c["name"] not in schema.outside and not c.get("auto")]
        steps = copied_all(r.choice(self.by[r.choice(sorted(self.by))]))
        for _ in range(r.choice((0, 1, 1, 2))):
            c = r.choice([*calls, *(schema.calls[s["c"]] for s in steps)])
            steps.insert(r.randrange(len(steps)), {"c": c["name"], "a": {a["name"]: value(schema, r, a, few, False, False) for a in c["args"]}})
        return steps

    def usual(self, a):
        return [a["lo"], min(a["hi"], a["lo"] + 1), a["hi"]]

    def learned(self):
        opened, out = collections.Counter(), collections.defaultdict(list)
        for _, steps in self.out:
            opened.update({(s["c"], a["name"], v) for s in steps for a in self.e.schema.calls[s["c"]]["args"] if a["kind"] == "int" for v in [s["a"][a["name"]]] if v not in (*self.usual(a), *self.e.schema.limits, *self.initial_learned.get((s["c"], a["name"]), ()))})
        for (call, name, v), _ in opened.most_common():
            out[call, name].append([call, name, v])
        return [row for rows in out.values() for row in rows[:LEARNED_PER_ARGUMENT]]

    def fitted(self, turn):
        r = random.Random(f"{self.seed}/{turn}/fitted")
        front, out = [self.longer(r)], []
        for again in range(FITTED_STEPS):
            forms = []
            for steps in front:
                spots = [(i, a, v) for i, s in enumerate(steps) for a in self.e.schema.calls[s["c"]]["args"] if a["kind"] == "int" for v in [s["a"][a["name"]]]]
                spots = r.sample(spots, min(len(spots), FITTED_VALUES))

                def put(i, a, v):
                    new = copied_all(steps)
                    new[i]["a"][a["name"]] = v
                    return new
                tries = [steps, *(put(i, a, v + (1 if v < a["hi"] else -1)) for i, a, v in spots)]
                first, *others = self.trace([{"steps": t, "compared": True, "only": ["steps", "calls", "compared"]} for t in tries], self.grouped(), "worker_cmp")
                if not first or again and first["steps"][-1]["calls"]:
                    continue
                for (i, a, v), other in zip(spots, others):
                    if other:
                        more = wanted(first["steps"][-1]["compared"], other["steps"][-1]["compared"], 1 if v < a["hi"] else -1)[:FITTED_VALUES]
                        forms += [put(i, a, w) for w in dict.fromkeys(v + m + d for m in more for d in (0, 1, -1)) if a["lo"] <= w <= a["hi"] and w != v]
            forms = [f for f in {json.dumps(f): f for f in forms}.values() if f not in out]
            out += forms
            front = r.sample(forms, min(len(forms), FITTED_FORMS))
        return out

    def walk(self, turns):
        group = [p for turn in turns for p in self.fitted(turn)] if self.compared else [self.random(turn) for turn in turns]
        parts = [group[i:i + PROGRAMS_PER_GROUP] for i in range(0, len(group), PROGRAMS_PER_GROUP)]
        for p, a in ((p, a) for part in parts for p, a in zip(part, self.trace([{"steps": p, "cov": "new"} for p in part], self.grouped(), stopped=True))):
            if not a or a.get("stopped"):
                if self.compared and (text := json.dumps(p)) not in self.known:
                    self.known.add(text)
                    self.e.ask({"steps": p, "digest": "none"}, min(FITTED_RUN_CAP, self.e.budget / LARGEST_RUN_DIVISOR))
            if not a:
                continue
            self.sums.add("ins", sum(z["ins"] for z in a["steps"]))
            self.sums.add("steps", len(a["steps"]))
            for s, z in zip(p, a["steps"]):
                self.sums.add(("ins", s["c"]), z["ins"])
                self.sums.add(("steps", s["c"]), 1)
            alive, found = [], []
            for i, (s, z) in enumerate(zip(p, a["steps"])):
                if z["calls"]:
                    alive.append(s)
                    found += [(s["c"], edge, need, len(alive)) for edge, n in self.places(a["steps"], i) for need in [self.need(s["c"], edge)] if n >= need]
            if found:
                self.journal.add("cells", alive, found)
        self.sums.add("walks", len(turns))

    def rarest(self, turn):
        while calls := sorted(c for c in self.cells if self.cells[c]):
            call = calls[turn % len(calls)]
            cells, order = self.cells[call], []
            for edge, (need, *_) in list(cells.items()):
                at = self.at(call, edge)
                if self.table[at + CELL_TAKEN] or self.table[at + CELL_NEED] > need:
                    del cells[edge]
                else:
                    order.append((need == 1, self.table[at + CELL_SEEN], edge))
            with self.journal.lock:
                for *_, edge in sorted(order):
                    if not self.table[self.at(call, edge) + CELL_TAKEN]:
                        self.table[self.at(call, edge) + CELL_TAKEN] = 1
                        need, length, steps = cells.pop(edge)
                        return call, edge, need, steps[:length]
        return None

    def weights(self, usual):
        return {c: max(1, self.sums["ins", c] / max(1, self.sums["steps", c]) / usual) for c in self.row}

    def each(self):
        return self.sums["ins"] / max(1, self.sums["steps"])

    def reduce(self, call, edge, need, steps):
        schema = self.e.schema

        def ok(steps):
            return (yield steps, edge).get(edge, 0) >= need

        def drop(steps, size):
            while True:
                i, cut = 0, False
                while i < len(steps) - 1:
                    n = steps[:i] + steps[min(i + size, len(steps) - 1):]
                    if len(n) < len(steps) and (yield from ok(n)):
                        steps, cut = n, True
                    else:
                        i += size
                if size == 1 and not cut:
                    return steps
                size = max(1, size // 2)

        if not (yield from ok(steps)):
            return
        steps = yield from drop(steps, max(1, (len(steps) - 1) // 2))
        for p, q in itertools.combinations(objects(schema, steps), 2):
            if p[0] == q[0]:
                n = rename_objects(schema, steps, lambda k, x: p[1] if (k, x) == q else x)
                if n != steps and (yield from ok(n)):
                    steps = n
        for i, s in enumerate(steps):
            for a in schema.calls[s["c"]]["args"]:
                v = s["a"].get(a["name"])
                simpler = []
                if a["kind"] == "int" and v is not None:
                    simpler = list(itertools.takewhile(lambda w: w != v, self.usual(a) if self.compared else [a["lo"]]))
                elif isinstance(v, list) and len(v) > 1:
                    simpler = [v[:1]]
                elif isinstance(v, dict):
                    simpler = [[v.get("b", 0)]]
                for w in simpler:
                    n = copied_all(steps)
                    n[i]["a"][a["name"]] = w
                    if (yield from ok(n)):
                        steps = n
                        break
        steps = (yield from drop(steps, 1)) if len(steps) > 2 else steps
        num, count = {}, collections.Counter()

        def first(k, x):
            if (k, x) not in num:
                num[k, x] = count[k]
                count[k] += 1
            return num[k, x]

        n = rename_objects(schema, steps, first)
        steps = n if (yield from ok(n)) else steps
        last = yield steps, "last"
        for x, n in last.items():
            at = self.at(call, x)
            if NEXT_COUNT_FACTOR * n > self.table[at + CELL_NEED]:
                self.table[at + CELL_NEED] = NEXT_COUNT_FACTOR * n
                self.table[at + CELL_LENGTH] = self.table[at + CELL_TAKEN] = 0
        self.journal.add("recipe", call, steps, [m for m, at in self.meters.items() if at in last])

    def cut(self, cell):
        going = []
        while cell or going:
            if cell:
                work = self.reduce(*cell)
                going.append([cell, work, next(work)])
            answers = self.trace([{"steps": steps, "cov": cov} for *_, (steps, cov) in going], self.grouped())
            for job, a in list(zip(going, answers)):
                try:
                    job[2] = job[1].send(dict(self.places(a["steps"], len(a["steps"]) - 1)) if a and a["steps"] else {})
                except StopIteration:
                    self.sums.add("cuts", 1)
                    going.remove(job)
            going = [job for job in going if job[2][1] == "last" or self.need(*job[0][:2]) <= job[0][2]]
            self.pay("cut", 0 if any(answers) else self.sums["money"] / LEAST_PAYMENT_DIVISOR)
            cell = None
            if len(going) < self.wide(1, "cut", "cuts") and self.sums["paid"] < self.sums["money"]:
                self.journal.read()
                cell = self.rarest(self.turns(1)[0])

    def turns(self, n):
        with self.sums.lock:
            self.sums["turn"] += n
            return range(int(self.sums["turn"]) - n + 1, int(self.sums["turn"]) + 1)

    def learn(self, level, share):
        w = self.sums
        while w["level"] <= level:
            self.own = self.e.own
            self.journal.read()
            cell = self.rarest(self.turns(1)[0]) if w["paid"] >= WALK_SHARE * w["money"] else None
            if cell:
                self.cut(cell)
            else:
                self.walk(self.turns(self.wide(WALK_SHARE, "walked", "walks")))
                self.pay("walked", w["money"] / LEAST_PAYMENT_DIVISOR)
            if w["paid"] < w["money"]:
                continue
            with self.journal.lock:
                if w["paid"] < w["money"] or w["level"] > level:
                    continue
                self.journal.read()
                new, (each, left) = len(self.out) - w["old"], share()
                going = w["paid"] < new * each
                w["money"] = max(0, min(w["money"] * (2 if going else 0.5), left / 4))
                w["paid"], w["old"] = 0, len(self.out)
                w["level"] += not going
                self.e.log(f"{new:.0f} new recipes, {len(self.out)} in all, spent {self.e.spent:.3g}")
