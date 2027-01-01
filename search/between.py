from __future__ import annotations

import collections
import itertools
import math
import statistics

import pairs
from engine import CLEARLY_MORE, COST_FIELDS, COST_GUESS_MARGIN, LARGEST_RUN_DIVISOR, LEAST_FIND_COST, caller, in_turns, named
from steps import arg_variants, is_object, nodes, text, wait_steps

BETWEEN_SHARE, SCREEN_SHARE, MOST_STATES = 0.03, 0.3, 16
FEW, MANY, BESIDE = 8, 16, 64
RISE_SHARE, RISE_FACTOR = 0.25, 2
STEPS_PER_ASK, LOOKS_PER_STATE, LEAST_REPEATS, DEAR_FACTOR = 8, 50, 2 * MANY, 30


def lines(schema, steps, count):
    along, others = {}, {}
    for levels, z in pairs.leaves(steps):
        for a in schema.calls[z["c"]]["args"]:
            v = z["a"].get(a["name"])
            if not is_object(a) or not isinstance(v, dict):
                continue
            rows = [*zip(levels, v.get("k", ())), *([(v["n"], v.get("e", 0))] if a["kind"] == "list" and v.get("n") else ())]
            for n, by in rows:
                if n > 1 and by and v.get("b", 0) + by * (n - 1) <= a["hi"]:
                    row = v.get("b", 0), by, n
                    if n == count:
                        along.setdefault(a["of"], row)
                    if n > others.get(a["of"], (0, 0, 0))[2]:
                        others[a["of"]] = row
    return along, {**others, **along}


def kinds_of(schema, call):
    return dict.fromkeys(a["of"] for a in schema.calls[call]["args"] if is_object(a))


def over_all_but_one(schema, rows, call, change, q, lists):
    args, loops = {}, []
    first = next((a["name"] for kind in ("id", "list") for a in schema.calls[call]["args"] if is_object(a) and a["of"] == q and a["kind"] == kind), None)
    for a in sorted(schema.calls[call]["args"], key=lambda a: a["name"] != first):
        low = 0 if a.get("options") else a["lo"]
        line = rows.get(a["of"]) if is_object(a) else None
        if not is_object(a):
            args[a["name"]] = [low] if a["kind"] == "list" else low
        elif a["name"] != first and (a["of"] == q or not line):
            args[a["name"]] = [] if a["kind"] == "list" else line[0] if line else a["lo"]
        elif not line:
            return None
        else:
            b, e, n = line
            n -= a["name"] == first
            if a["kind"] == "list":
                args[a["name"]] = {"b": b, "k": [0], "n": min(n, a["max_len"]), "e": e} if lists or a["name"] == first else []
            else:
                args[a["name"]] = {"b": b, "k": [0] * len(loops) + [e]}
                loops.append(n)
    step = {"c": call, "a": {**args, **change}, "n": loops[-1] if loops else 1}
    for n in reversed(loops[:-1]):
        step = {"n": n, "s": [step]}
    return [step]


def ways(schema, kinds):
    for call, c in schema.calls.items():
        if c.get("auto") or c.get("finish") or call in schema.build or call in schema.settings or call in schema.outside:
            continue
        chosen = {a["name"] for a in c["args"] if a.get("options")}
        for q in kinds_of(schema, call):
            others = any(is_object(a) and a["kind"] == "list" and a["of"] != q for a in c["args"])
            for change in arg_variants(schema, call) if q in kinds else ():
                if not change or len(change) == 1 and {*change} <= chosen:
                    yield from ((call, change, q, lists) for lists in ((True, False) if others else (True,)))


def after(schema, steps, rows):
    numbers = pairs.ObjectNumbers(schema, steps)
    numbers.used |= {q: [b + by * i for i in range(n)] for q, (b, by, n) in rows.items()}
    out = {f.keys[0]: f for f in pairs.plain_calls(schema, numbers)}
    wait = wait_steps(schema)
    if wait:
        out["wait"] = pairs.Form("wait", wait[-1]["c"], wait[-1]["a"], wait[:-1], collections.Counter(), "wait")
    return out


def cut_down(steps, count_of, length_of=None):
    length_of = length_of or count_of
    value = lambda v: {**v, "n": length_of(v["n"])} if isinstance(v, dict) and v.get("n") else v
    return [{**z, "n": count_of(z.get("n", 1)), **({"s": cut_down(z["s"], count_of, length_of)} if "s" in z else {"a": {k: value(v) for k, v in z["a"].items()}})} for z in steps]


def filled(schema, way):
    return Filled(way) if len(way.phases) == 1 else Head(schema, [z for part in way.steps(way.corners[0]) for z in part], way.cost)


class Filled:
    def __init__(self, way):
        self.way, self.price = way, way.cost
        self.axes = {i: n for i, n in enumerate(way.corners[0]) if n >= LEAST_REPEATS}

    def small(self, axis, n, beside):
        size = tuple(n if i == axis else min(x, beside) for i, x in enumerate(self.way.corners[0]))
        return cut_down([z for part in self.way.steps(size) for z in part], lambda c: c, lambda c: min(c, beside))

    def beside(self, axis):
        return max(self.way.corners[0][1 - axis], longest([z for part in self.way.steps(self.way.corners[0]) for z in part]))

    def full(self, axis, n):
        return [z for part in self.way.steps(tuple(n if i == axis else x for i, x in enumerate(self.way.corners[0]))) for z in part]


class Head:
    def __init__(self, schema, steps, price):
        self.steps, self.price = steps, price
        self.counts = collections.Counter(x.get("n", 1) for z in steps for x in nodes(z) if x.get("c") not in schema.build)
        self.axes = {n: n for n in self.counts if n >= LEAST_REPEATS}

    def small(self, axis, n, beside):
        return cut_down(self.steps, lambda c: n if c == axis else min(c, beside))

    def beside(self, axis):
        return max(1, longest(self.steps), *(self.counts - collections.Counter([axis])))

    def full(self, axis, n):
        return cut_down(self.steps, lambda c: n if c == axis else c)


def longest(steps):
    return max((v["n"] for z in steps for x in nodes(z) if "a" in x for v in x["a"].values() if isinstance(v, dict) and v.get("n")), default=1)


def heads(engine):
    out = {}
    for _, f in in_turns(((caller(n), f) for n, l in engine.finds().items() for f in l if f.at), lambda t: t[0]):
        steps = f.program["steps"][:f.at[0]]
        if steps:
            out.setdefault(text(cut_down(steps, lambda c: min(c, BESIDE))), Head(engine.schema, steps, f.spent - f.cost))
    return list(out.values())


def parts_of(items):
    return [items[i:i + STEPS_PER_ASK] for i in range(0, len(items), STEPS_PER_ASK)]


class Between:
    def __init__(self, engine, log):
        self.e, self.s, self.log, self.seen = engine, engine.schema, log, set()
        self.inner = {n for n, c in self.s.calls.items() if c.get("auto") or c.get("finish")}

    def ask(self, steps, jobs, cap, each):
        tries = [{"steps": z, "digest": "none", "only": COST_FIELDS, "max_ins": int(each), "tries": [{"steps": f.steps, "digest": "none", "only": COST_FIELDS, "max_ins": int(each)} for f in later]} for z, later in jobs]
        a = self.e.ask({"steps": steps, "digest": "none", "only": COST_FIELDS, "tries": tries}, int(cap), state=named(steps))
        return [*(a.get("tries") or ()), *[{}] * len(jobs)][:len(jobs)] if a else [{}] * len(jobs)

    def costs(self, steps, count, some, keys=None):
        along, rows = lines(self.s, steps, count)
        later = {k: f for k, f in after(self.s, steps, rows).items() if keys is None or k in keys}
        jobs = [(way, z) for way in some for z in [[] if way is None else over_all_but_one(self.s, rows, *way)] if z is not None]
        out, paid = {}, {}
        for part in parts_of(jobs):
            for (way, z), a in zip(part, self.ask(steps, [(z, later.values()) for _, z in part], self.share / 2, self.share / LOOKS_PER_STATE)):
                if a.get("ok") and not a.get("stopped") and (not z or pairs.step_ran(a, 0)):
                    costs = {(key, t): v for (key, f), b in zip(later.items(), a.get("tries", ())) if b.get("ok") and not b.get("stopped") for t, v in pairs.cost_by_part(b, f.call, self.inner).items()}
                    out[text(way)] = way, a["spent"], costs
                    paid = {key: b["spent"] for key, b in zip(later, a.get("tries", ())) if b.get("ok")}
        return out, along, paid

    def looked(self, job):
        state, axis = job
        end = self.e.own + self.share
        small, large, full, other = state.small(axis, FEW, BESIDE), state.small(axis, MANY, BESIDE), state.axes[axis], state.beside(axis)
        few, *_ = self.costs(small, FEW, [None])
        many, kinds, paid = self.costs(large, MANY, [None])
        keys = {k for k, v in paid.items() if v <= DEAR_FACTOR * statistics.median(paid.values())}
        some = in_turns(ways(self.s, kinds), lambda way: way[0])
        for part in parts_of(some):
            if self.e.own > end:
                break
            new = self.costs(small, FEW, part, keys)[0]
            few |= new
            many |= self.costs(large, MANY, [way for way, *_ in new.values()], keys)[0]
        _, _, before = few.get(text(None), (None, 0, {}))
        _, _, plain = many.get(text(None), (None, 0, {}))
        good, in_line_with = {}, lambda now, then: now + max(0, now - then) / (MANY - FEW) * (full - MANY)
        for k, (way, paid, rows) in many.items():
            for row, v in rows.items() if way else ():
                then, usual = few[k][2].get(row, v), plain.get(row, 0)
                if v - then >= max(1, RISE_SHARE * v) and in_line_with(v, then) >= RISE_FACTOR * in_line_with(usual, before.get(row, usual)):
                    good.setdefault(k, {})[row] = in_line_with(v, then)
        wide = self.costs(state.small(axis, MANY, 2 * BESIDE), MANY, [many[k][0] for k in good], keys)[0] if other > BESIDE and good else {}

        def wider(at_full, now, more):
            return at_full * (1 + max(0, more - now) / max(1, now) * (other / BESIDE - 1)) if more is not None else at_full
        out = []
        for k, rows in good.items():
            way, paid, costs = many[k]
            _, more, also = wide.get(k, (None, None, {}))
            out.append((way, wider(in_line_with(paid, few[k][1]), paid, more), {row: wider(v, costs[row], also.get(row)) for row, v in rows.items()}))
        return out

    def run(self, states, money):
        start, end, jobs = self.e.spent, self.e.spent + money, []
        for state, axis in ((state, axis) for state in states if not self.s.finish for axis in state.axes):
            k = text(state.small(axis, MANY, BESIDE))
            if k not in self.seen and len(jobs) < MOST_STATES:
                self.seen.add(k)
                jobs.append((state, axis))
        if not jobs:
            return
        self.share = SCREEN_SHARE * money / len(jobs)
        found = [(*job, *x) for job, l in zip(jobs, self.e.map(self.looked, jobs)) for x in l]
        screened, open_ones, tried, ran, known = self.e.spent - start, {}, collections.Counter(), 0, {n: l[0].cost for (n, odd), l in self.e.best.items() if l and not odd}
        for state, axis, way, price, costs in found:
            whole = state.price + price + sum(max(v for _, v in l) for _, l in itertools.groupby(costs.items(), lambda t: t[0][0]))
            one, best = (id(state), axis, way[0], way[2]), collections.Counter()
            for (_, target), v in costs.items():
                best |= collections.Counter({target: v} if v > CLEARLY_MORE * known.get(target, 0) else {})
            if max(best.values(), default=0) > max(open_ones.get(one, ({},))[0].values(), default=LEAST_FIND_COST):
                open_ones[one] = best, state, axis, way, whole, costs
        promise = lambda k: max(math.log2(max(1, v / LEAST_FIND_COST)) / (1 + tried[target]) for target, v in open_ones[k][0].items())
        while open_ones:
            plan, left = [], end - self.e.spent
            while some := [k for k, (*_, whole, _) in open_ones.items() if whole <= min(left, self.e.budget / LARGEST_RUN_DIVISOR)]:
                best, state, axis, way, whole, costs = open_ones.pop(max(some, key=promise))
                left -= whole
                plan.append((state.full(axis, state.axes[axis]), state.axes[axis], way, COST_GUESS_MARGIN * whole, costs))
                tried.update(best.keys())
            if not plan:
                best, state, axis, way, whole, costs = open_ones[max(open_ones, key=promise)]
                size, open_ones = int(state.axes[axis] * min(left, self.e.budget / LARGEST_RUN_DIVISOR) / whole), {}
                plan = [(state.full(axis, size), size, way, left, costs)] if size >= LEAST_REPEATS else []
            self.e.map(self.at_full_size, plan)
            ran += len(plan)
        self.log(f"one call for all objects but one: {len(jobs)} small states, {len(found)} ways after which a call gets more expensive with their number, {ran} of them at full size; spent {screened:.3g} and {self.e.spent - start - screened:.3g}")

    def at_full_size(self, job):
        steps, size, way, price, costs = job
        rows = lines(self.s, steps, size)[1]
        later, z = after(self.s, steps, rows), over_all_but_one(self.s, rows, *way)
        if z:
            self.ask(steps, [(z, [later[k] for k in dict.fromkeys(k for k, _ in costs) if k in later])], price, price)
