from __future__ import annotations

import argparse
import collections
import copy
import heapq
import itertools
import json
import math
import os
import pickle
import random
import statistics
import sys
import time
from functools import cached_property
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))

import heap
import measure
import parts
import replay
import take
import wake
from engine import (
    ANSWER_FIELDS, CLEARLY_MORE, CONFIRM_SEEDS, COST_FIELDS, COST_GUESS_MARGIN, INSTRUCTIONS_PER_SECOND, LEAST_RATE, LONG_LOOP_ROUNDS, LOOP_ROUNDS,
    LOOP_TIMES, LOOP_TOTALS, MICROSECONDS_PER_SECOND, OUTSIDE, REFUSED, STEADY_SHARE, UNLIMITED_BUDGET, Budget, Engine, Schema, Shared, caller,
    in_turns, is_plain_list, later_refused, long_lists, loop_columns, loop_drifts, loop_key, loop_left, loop_payer, loop_period, loop_rare,
    loop_rates, loop_seconds, loop_settled, loop_span, most_expensive, named,
)
from project import place
from steps import (
    bound, bounds, copied, copied_all, count, counts, deeper, finished, flat, is_object, last_call, later, names,
    nodes, object_refs, outside, renamed, split, spread, times_called, without, wrapped_leaves,
)

FIRST_ROUNDS = 5
FEW_CHOICES, SOME_CHOICES, TAILS_PER_RUN = 5, 9, 6
# where a part of the cost stays the same, twice as many repeats bring little at first and eight times as many show it, but may be too many
GROWTH_FACTORS = 8, 2, 0.5
# every try copies the whole program, and one of very many steps weighs little
COUNTS_TRIED, STEPS_TRIED = 6, 60
USUAL_NUMBER, LARGEST_REPEAT, CARRIED_REPEATS = 1000, 1000, 6
SAME_RATE_SHARE, EQUAL_RATE_SHARE = 0.97, 0.998
LOOPS_KEPT, DENSE_PROGRAMS = 3, 8
KNOWN_LOOP_CAP_FACTOR, STEADY_RUN_CAP_FACTOR, HEAVY_LOOP_DIVISOR = 10, 5, 10
EVERY_CALL_ALIKE, MIDDLE = "every call alike", "_middle"
COMBED_WAYS, COMBED_LEAD, COMB_RUNS = 1000, 1.2, 20
# about what these changes took before slices held them to a share; with 0.3 one of two searches lost most of its rate (one seed)
COMB_TIME_SHARE = 0.65
CONFIRMED_FIELDS = [*ANSWER_FIELDS, *LOOP_TIMES, "held", *heap.PEAK_FIELDS.values()]
# short, so that a heavy loop does not use up the share of a light one
COMB_SLICE_S = 2
TIMED_WORK, LAST_PRIORITY, CYCLE_PRIORITY = ("mix", "saved", "unfold", "known", "carry", "judge", "cycles", "wind", "late", "comb", "climb"), 1e9, 1e8
UNFOLD_CAP_SHARES = 0.1, 0.6
START_END, MIX_END, SEARCH_END, GROW_END, PROVE_END, RESTART_END, POLISH_END, SHAKE_END = 0.25, 0.42, 0.5, 0.6, 0.77, 0.83, 0.92, 0.97
GIVEN_TIME_SHARE, WAKE_TIME_SHARE, MIX_TIME_SHARE, MIX_JUDGE_SHARE, SHRINK_TIME_SHARE, GROUPS_TIME_SHARE, GROUPS_END = 0.5, 0.1, 0.42, 0.12, 0.1, 0.5, 0.7
# proofs of loops that had waited took 140 to 200 s each with three processes, in a job of 15 minutes this leaves as much for seven
WAITING_TIME_SHARE = 0.25
# a proof takes what time it gets: without a limit the first two used up a whole short job
LEAST_WAITING_S = 30
# a loop is rated with and without time going by in a round, the better one counts
PASS_S = 22, 0
# the last one only if a loop does not last without time going by
PROOF_PASS_S = 0, 60, 1
WRITE_PAUSE_S = 5
# what a process did in a second of ordinary runs (5e9 to 1.5e10), so that slices and single runs of a budget are as large as by seconds
PROCESS_SPEED = 1e10
# starting copies and judging in Python took 2.5 to 7 ms for each request, or a search with many small tries would get far more than its share
REQUEST_COST = 4e7


def placed(step, depth=0):
    yield depth, step
    for s in step.get("s", []):
        yield from placed(s, depth + 1)


def once(step):
    step = copied(step)
    path = list(nodes(step))
    for i, s in enumerate(path):
        if not any(v.get("k", [])[i:i + 1] > [0] for v in path[-1]["a"].values() if isinstance(v, dict)):
            s["n"] = 1
    return step


def fixed(step, level, at):
    path = [step]
    while "s" in path[-1]:
        path.append(path[-1]["s"][0])
    if level == len(path) - 1:
        inner = {**bound(path[-1], level, at, True), "n": 1}
    else:
        inner = bound(path[level + 1], level, at)
    for outer in reversed(path[:level]):
        inner = {"n": outer.get("n", 1), "s": [inner]}
    return inner


def about(schema, step, kind, value):
    leaf = step
    while "s" in leaf:
        leaf = leaf["s"][0]
    levels = [s.get("n", 1) for s in nodes(step)]
    for a in schema.calls[leaf["c"]]["args"]:
        if a["kind"] != "id" or a["of"] != kind:
            continue
        v = leaf["a"].get(a["name"], a["lo"])
        if not isinstance(v, dict):
            return step if v == value else None
        moving = [i for i, k in enumerate(v.get("k", [])) if k and i < len(levels)]
        if not moving:
            return step if v.get("b", 0) == value else None
        k = v["k"][moving[0]]
        at = (value - v.get("b", 0)) // k
        if len(moving) == 1 and not v.get("m") and v.get("b", 0) + k * at == value and 0 <= at < levels[moving[0]]:
            return fixed(copied(step), moving[0], at)
    return None


def moved(schema, steps, kind, by, cycle=0):
    return renamed(schema, steps, lambda k, v: {"r": by, "m": cycle} if k == kind else {})


def shifted(schema, steps, by):
    return renamed(schema, steps, lambda k, v: {"b": max(0, v.get("b", 0) + by[k])} if k in by else {})


def resized(schema, steps, old, new):
    steps = copied_all(steps)
    for n in (n for s in steps for n in nodes(s)):
        if n.get("n") == old:
            n["n"] = new
        for a in schema.calls[n["c"]]["args"] if "c" in n else ():
            v = n["a"].get(a["name"])
            if isinstance(v, dict) and v.get("n") == old:
                v["n"] = min(new, a["max_len"])
    return steps


def enlarged(schema, steps, way, by):
    kind, at = way
    if kind == "count":
        new = max(1, int(by * at))
        return resized(schema, steps, at, new), (kind, new)
    steps = copied_all(steps)
    leaf = [n for s in steps for n in nodes(s)][at]
    leaf["n"] = max(1, int(by * leaf.get("n", 1)))
    return steps, way


def bodies(steps, path=()):
    yield path, steps
    for i, s in enumerate(steps):
        if len(s.get("s", ())) > 1:
            yield from bodies(s["s"], (*path, i))


def put_back(steps, path, body):
    if not path:
        return body
    i, *rest = path
    return [*steps[:i], {**steps[i], "s": put_back(steps[i]["s"], rest, body)}, *steps[i + 1:]]


def shrunk(steps, part):
    steps = copied_all(steps)
    for n in (n for s in steps for n in nodes(s)):
        n["n"] = max(1, int(n.get("n", 1) * part)) if n.get("n", 1) > 1 else n.get("n", 1)
    return steps


def sizes_in(schema, steps):
    for i, step in enumerate(steps):
        for j, n in enumerate(nodes(step)):
            yield i, j, None, n.get("n", 1), None
            for a in schema.calls[n["c"]]["args"] if "c" in n else ():
                v = n["a"].get(a["name"], a.get("lo"))
                if a["kind"] == "int" and isinstance(v, int):
                    yield i, j, a["name"], v, (a["lo"], a["hi"])


def resized_at(steps, changes):
    steps = copied_all(steps)
    for i, j, name, value in changes:
        n = list(nodes(steps[i]))[j]
        if name is None:
            n["n"] = value
        else:
            n["a"][name] = value
    return steps


def altered(steps, i, j, args):
    new = copied(steps[i])
    list(nodes(new))[j]["a"].update(args)
    return [*steps[:i], new, *steps[i + 1:]]


def multiplied(schema, step, kind, value, by, along=None):
    out, hit, wide = copied(step), False, []
    for leaf, a, v in object_refs(schema, [out]):
        here = a["of"] == kind and v.get("b", 0) == value
        if here and a["kind"] == "list" and v.get("n", 1) == 1:
            leaf["a"][a["name"]] = {**v, "n": min(by, a["max_len"]), "e": 1}
            continue
        hit |= here
        far = max(1, v.get("n", 1) * v.get("e", 0), *(leaf.get("n", 1) * k for k in v.get("k", [])[-1:])) if here or a["of"] == along else 0
        if "k" in v or far:
            wide.append((leaf["a"], a["name"], {**v, "k": [far, *v.get("k", [])], "r": v.get("r", 0) * (by if here and not v.get("m") else 1)}))
    if not hit:
        return out
    for args, name, v in wide:
        args[name] = v
    return {"n": by, "s": [out]}


def lessened(step, most):
    return {**step, "n": min(most, step.get("n", 1)), **({"s": [lessened(s, most) for s in step["s"]]} if "s" in step else {})}


def looped(before, tail, rounds, digest="none", life=None):
    loop = {"from": len(before), "to": len(before) + len(tail) - 1, "rounds": rounds}
    return {"steps": before + tail, "loop": loop if life is None else {**loop, "pass": life}, "digest": digest}


def ran(a, refused=False):
    l, whole = a["loop"], len(a["loop"]["ins"])
    n = whole - bool(a.get("stopped"))
    while not refused and later_refused(l, n):
        n = next(i for i in range(n // 2, n) if l["refused"][i])
    return l if n == whole else {**{k: v[:n] if k in (*LOOP_TOTALS, "pass", "meters", "refused") else v for k, v in l.items()}, "paid": {k: v[:n] for k, v in l["paid"].items()}}


def typical(l):
    if not l["ins"] or "l2" not in l:
        return {}
    n, p = len(l["ins"]), loop_period(l) or 1
    return {k: statistics.median(sum(l.get(k, [0] * n)[i - p:i]) / p for i in range(n, n // 2 + min(p, n - n // 2) - 1, -p)) for k in LOOP_TIMES}


def is_refused(who):
    return who.endswith(REFUSED)


def turns(tail):
    return max((n.get("n", 1) for s in tail for n in nodes(s) if n.get("pass")), default=1)


def scaled(n, tail):
    return max(FIRST_ROUNDS, n // turns(tail))


def rounds_in_one(tail, rounds, on=True):
    inner = copied_all(tail)
    for leaf in (x for s in inner for x in nodes(s) if "c" in x):
        for name, v in leaf["a"].items():
            if isinstance(v, dict):
                leaf["a"][name] = {**v, "k": [v.get("r", 0), *v.get("k", [])], "r": v.get("r", 0) * rounds * on}
    return inner


def wound(schema, tail, rounds, event, refill, by, on):
    inner = rounds_in_one(tail, rounds, on)
    inner = renamed(schema, inner, lambda k, v: {"r": v.get("r", 0) + by[k]} if k in by else {})
    between = renamed(schema, [*event, *shifted(schema, refill, by)], lambda k, v: {"r": by.get(k, 0)})
    return flat([{"n": rounds, "s": inner, "pass": True}]) + between


def shape(call):
    return [[a["kind"], a.get("of"), a.get("options")] for a in call["args"]]


def takes(call):
    return {a["of"] if is_object(a) else "int" for a in call["args"] if is_object(a) or a["kind"] == "int"}


def fair(before, tail, rounds, digest="none", life=None):
    p = looped(before, tail, rounds, digest, life)
    if digest != "none":
        p["loop"]["looks"] = looks(rounds)
    return {**p, "odd": 0}


def looks(n):
    size = math.isqrt(n)
    return sorted({*range(0, n, size), *(max(0, n * k // 4 - i) for k in range(1, 5) for i in range(1, size + 1))})


def sought(a, target):
    calls = most_expensive(a)
    return calls.get(target) or max((c for n, c in calls.items() if caller(n) == caller(target)), key=lambda c: c["max"], default=None)


def worth(row, name):
    return row[name] * (STEADY_SHARE if row.get("lasts") else 1)


def chosen(rows, name, other):
    top = max((worth(row, name) for row in rows), default=0)
    return max((row for row in rows if worth(row, name) >= EQUAL_RATE_SHARE * top), key=lambda row: worth(row, other), default=None)


def reached(key):
    return OUTSIDE in key[3:]


def alike(a, b):
    return min(a, b) > EQUAL_RATE_SHARE * max(a, b)


class Loop:
    plain, checked, at_the_end = (0, 0), False, None

    def __init__(self, before, tail, key, values, answer):
        self.key, self.values, self.rows, self.lives, self.id, self.later = key, values, None, set(), os.urandom(8), False
        self.top, self.packed = self.value, pickle.dumps((before, tail), -1)
        self.setup, self.paid, self.turn = answer["setup"], answer["paid"], sum(answer["loop"]["ins"]) / len(answer["loop"]["ins"])
        self.each = max(self.turn, answer.get("spent", 0) / len(answer["loop"]["ins"]))
        self.weight, self.length, self.name = self.setup + FIRST_ROUNDS * self.turn, len(json.dumps([before, tail])), named([before, tail])
        self.calls = frozenset().union(*map(names, before + tail))

    @property
    def value(self):
        return self.values[self.key[2]]

    @cached_property
    def steps(self):
        return pickle.loads(self.packed)

    def __getstate__(self):
        return {k: v for k, v in vars(self).items() if k != "steps"}

    def many(self, n):
        return scaled(n, self.tail)

    @property
    def long(self):
        return self.many(LONG_LOOP_ROUNDS if turns(self.tail) == 1 else 8 * LOOP_ROUNDS)

    before, tail = property(lambda self: self.steps[0]), property(lambda self: self.steps[1])

    def on(self, rate):
        x = copy.copy(self)
        x.key = (*self.key[:2], rate, *self.key[3:])
        return x

    def smaller(self, x):
        return self.key == x.key and self.value >= SAME_RATE_SHARE * x.top and (self.weight < SAME_RATE_SHARE * x.weight or SAME_RATE_SHARE * self.weight <= x.weight and self.length < x.length)


class Loops:
    on = ()

    def __init__(self, engine, cap, seconds, out=None, seed=0, given=GIVEN_TIME_SHARE, timed=True, money=None):
        self.timed = timed
        self.e, self.s, self.cap, self.out, self.seed, self.given = engine, engine.schema, cap, out, seed, given
        self.start = self.begun = time.time()
        self.balanced, self.confirmed_before, self.looked_at = False, [], []
        self.width, self.by_money = engine.jobs, bool(money)
        self.seconds = money / self.width / PROCESS_SPEED if money else seconds
        self.slack = seconds / self.seconds
        self.aside, self.combs, self.pool, self.done, self.todo, self.lost, self.ways, self.old, self.hand, self.first, self.rest, self.failed, self.open, self.waiting, self.turn_s, self.answered, self.lacked_time = {}, {}, {}, {}, [], [], {}, {}, set(), None, [], set(), [], {}, {}, set(), False
        self.sums, self.journal = Shared({"tried": 0, "steady": 0, "written": 0, "aside": 0, "second": 0, "given": 0, "busy": 0}), engine.journal
        self.budget = Budget(engine, money, deadline=self.start + self.seconds, clock=self.now, phases=(*TIMED_WORK, "waiting", "groups", "wake", "search", "grow", "prove", "restart", "polish", "shake", "measure", "held"))
        self.journal.on.update({f.__name__: f for f in (self.plan, self.take, self.add, self.settle, self.note, self.comb_of, self.paid_for, self.fail, self.had_turn)}, judged=lambda steps: self.waiting.pop(steps, None), answered=self.answered.add)
        self.lock, self.tell = self.journal.lock, self.journal.tell
        self.calls = [n for n in self.s.calls if n not in self.s.outside and not self.s.calls[n].get("auto") and n not in self.s.build]
        self.rates, self.often = self.s.rates, [t for t, apart in self.s.triggers.items() if not apart]
        self.paid = {n for n in self.calls if {*self.s.triggers} & set(self.s.calls[n]["trigger"])}
        self.rare = loop_rare(self.s)
        self.free = [[{"c": n, "a": {a["name"]: a["hi"] for a in self.s.calls[n]["args"] if a["kind"] == "int"}, "n": 1}] for n in self.calls if not any(a["kind"] == "id" for a in self.s.calls[n]["args"])]

    def drawn(self, what):
        return random.Random(f"{self.seed}/{what}" if self.seed else what)

    def soon(self, price, origin, what, args, kind=None):
        self.tell("plan", price, origin, what, self.journal.put(args), *[kind] * (kind is not None))

    def plan(self, *job):
        heapq.heappush(self.aside.setdefault(job[4], []) if job[4:] else self.todo if job[0] < LAST_PRIORITY else self.rest, job[:4])

    def take(self, kind=None, ahead=True):
        line = self.aside[kind] if kind is not None else self.todo if ahead else self.rest
        heapq.heappop(line)
        if kind is not None and not line:
            del self.aside[kind]

    def paid_for(self, how, kind, seconds):
        for k in (how, kind, kind[:3]) if how == EVERY_CALL_ALIKE else (how,):
            self.combs[k] = self.combs.get(k, 0) + seconds

    def turn(self):
        if not self.aside:
            return None, None
        if self.combs.get(EVERY_CALL_ALIKE, 0) <= self.combs.get(None, 0):
            return EVERY_CALL_ALIKE, min(self.aside, key=lambda kind: (self.combs.get(kind[:3], 0), self.combs.get(kind, 0), self.aside[kind][0][0]))
        return None, min(self.aside, key=lambda kind: self.aside[kind][0][0])

    def add(self, x, old):
        have = self.pool.setdefault(x.key, [])
        have[:] = [h for h in have if h.id != old and not alike(h.value, x.value)] + [x]
        have.sort(key=lambda h: -h.value)
        del have[LOOPS_KEPT:]

    def leads(self, x):
        return [h.id for h in self.pool.get(x.key, ())[:1]] == [x.id]

    def settle(self, key, x):
        self.done[key] = x

    def note(self, key, more):
        self.done[key].rows[key[2]].update(more)

    def cut_off(self, f, *args):
        before = getattr(self.e, "not_run", 0)
        out = f(*args)
        return out, getattr(self.e, "not_run", 0) > before or self.budget.exhausted()

    def fail(self, x):
        self.failed.add(x)

    def now(self):
        return self.begun + max((time.time() - self.begun) / self.slack, (self.e.spent + REQUEST_COST * self.e.runs) / self.width / PROCESS_SPEED) if self.by_money else time.time()

    def late(self, share):
        return self.budget.clock() - self.start > share * self.seconds

    def _left(self, share):
        return max(0.0, self.start + share * self.seconds - self.budget.clock())

    def money(self):
        left = self.budget.remaining_s()
        return max(1, int(min(self.budget.remaining_ins(), self.width * PROCESS_SPEED * left) / 2 if self.balanced and self.by_money else (PROCESS_SPEED if "waiting" in self.budget.stack else INSTRUCTIONS_PER_SECOND) * left / 2))

    def closing(self, name, share):
        left = self._left(share)
        return self.budget.phase(name, seconds=left, ins=self.width * PROCESS_SPEED * left if self.balanced and self.by_money else None)

    def run(self, before, tails, rounds=FIRST_ROUNDS, cap=None, life=None, odd=False):
        cap = int(cap or self.cap)
        tries = [{**fair([], t, rounds, "none", life), "max_ins": cap} for t in tails]
        a = self.e.ask({**(fair([], before, 1) if before else {"steps": []}), "digest": "none", "tries": tries}, cap)
        got = a.get("tries", []) if a else []
        paid = [sum(v) for v in loop_columns(a["loop"])[1:]] if got and before else [0] * (2 + len(self.s.prices))
        return [{**x, "setup": a["setup"], "paid": paid} if x.get("ok") and (not x.get("stopped") or odd and x.get("odd")) else None for x in got] or [None] * len(tails)

    def room(self, x):
        price = x.setup + FIRST_ROUNDS * x.each
        return min(max(self.cap, 2 * price), 5 * price + self.cap / 40)

    def ending(self, tail, a):
        n, long = len(a["loop"]["ins"]), scaled(LONG_LOOP_ROUNDS, tail)
        return min([long, *(n + rest * (n // 4) / -fall for fall, rest in loop_drifts(a["loop"]["meters"][n // 2:]) if fall < 0)])

    def valued(self, before, tail, a):
        now, n = loop_left(a, len(a["loop"]["ins"]) // 2), self.ending(tail, a)
        if not now or n >= scaled(LONG_LOOP_ROUNDS, tail):
            return loop_rates(*now, loop_span(self.s, tail), self.s.speed) if now else (0, 0)
        return loop_rates(n * now[0], *(n * x + p for x, p in zip(now[1:], a["paid"])), n * loop_span(self.s, tail) + loop_span(self.s, before), self.s.speed)

    def rated(self, before, tail, origin, answers, parent=None):
        found, runs = [], [a for a in answers if a and a["loop"]["calls"]]
        self.journal.read()
        values = tuple(map(max, zip(*(self.valued(before, tail, a) for a in runs)))) or (0, 0)
        for rate, v in enumerate(values) if min(values) else ():
            x = Loop(before, tail, self.key(before, tail, runs[0], rate, origin), values, runs[0])
            x.top = max(v, parent.top) if parent and parent.key == x.key else v
            have = self.pool.get(x.key, [])
            known = any(alike(h.value, v) and h.length <= x.length and h.weight <= x.weight for h in have)
            low = len(have) >= LOOPS_KEPT and EQUAL_RATE_SHARE * v <= have[-1].value and not (parent and x.smaller(parent))
            found += [] if known or low else [x]
        return found

    def inside(self, steps):
        return without(steps, self.s.outside)

    def key(self, before, tail, a, *more):
        return *loop_key(self.s, tail, a), *more, *[OUTSIDE] * bool(outside(self.s, before))

    def allowed(self, before, tail, parent=None):
        return not self.s.outside or not outside(self.s, tail) and (not parent or times_called(before, self.s.outside) <= times_called(parent.before, self.s.outside))

    def judge(self, origin, before, tails, parent=None, cap=None):
        before, tails, given = flat(before), [flat(t) for t in tails if self.allowed(before, t, parent)], len(tails)
        if given and not tails:
            return
        cap = cap or (self.room(parent) if parent else self.cap)
        self.sums.add("tried", len(tails))
        for tail, a in zip(tails, self.run(before, tails, cap=cap, life=PASS_S[parent.key[2] if parent else 0])):
            if not self.rated(before, tail, origin, [a], parent):
                continue
            runs = [self.run(before, [tail], scaled(LOOP_ROUNDS, tail), cap=STEADY_RUN_CAP_FACTOR * cap, life=pace)[0] for pace in PASS_S]
            found = self.sifted(self.rated(before, tail, origin, runs, parent))
            self.sums.add("steady", bool(found))
            for x in found:
                old = parent and parent.key[2] == x.key[2] and (x.smaller(parent) or x.value > parent.value)
                self.tell("add", x, parent.id if old else None)
                self.combed(x)
            life = min(int(self.ending(tail, a)) for a in runs if a) if found and turns(tail) == 1 else LONG_LOOP_ROUNDS
            for x in [x for x in found if life < LONG_LOOP_ROUNDS and FIRST_ROUNDS * life * x.turn < self.cap and x.values[0] >= LEAST_RATE and self.leads(x)][:1]:
                self.soon(1, origin, "wind", (x, life))
            self.write(WRITE_PAUSE_S)

    def lighter(self, program, share, whole_front=False):
        steps, target = program
        steps = steps if whole_front else [s for s in steps if not names(s) & self.s.outside]
        cap, sizes = share * self.cap, counts(steps)
        a = self.e.ask({"steps": steps, "digest": "none"}, cap) if steps else None
        while a and a.get("stopped") and sizes and not self.late(START_END):
            steps = resized(self.s, steps, sizes[0], (sizes[0] + 1) // 2)
            sizes = counts(steps)
            a = self.e.ask({"steps": steps, "digest": "none"}, cap)
        expensive_call = a and sought(a, target)
        if not expensive_call or not expensive_call["max"] or a.get("stopped"):
            return None
        done, one = split(steps[expensive_call["max_step"]], expensive_call["max_at"])
        before = steps[: expensive_call["max_step"]] + done
        known = {}
        if outside(self.s, [one]) or whole_front and (not outside(self.s, before) or self.as_expensive(self.inside(before), before, one, cap, known)):
            return None

        def cost(before, tail):
            return (self.last_step(before + tail, cap, known) or (0,))[0]
        made = lambda steps: [json.dumps(l) for s in steps for l in wrapped_leaves(s) if names(l) & self.s.outside] if whole_front else None
        whole = now = most = cost(before, [one])
        front = made(before)
        plain = cost(self.inside(before), [one]) if whole_front else 0
        plain *= CLEARLY_MORE * plain < whole

        def good(b, t):
            nonlocal now, most, plain, front
            new, own = cost(b, t), made(b)
            if new < share * whole or own != front and (CLEARLY_MORE * new < most or new <= CLEARLY_MORE * plain):
                return False
            most, plain = (v * new / max(1, now) if own == front else v for v in (most, plain))
            now, front = new, own
            return True
        ways = lambda b, t: self.less(b, t) if not whole_front or outside(self.s, b) else ()
        before, (one,) = self.walked((before, [one]), ways, good)
        if whole_front and (not outside(self.s, before) or self.as_expensive(self.inside(before), before, one, cap, known, most)):
            return None
        return before, one, steps[expensive_call["max_step"]]

    def last_step(self, steps, cap, known):
        text = json.dumps(steps)
        if text not in known:
            a = self.e.ask({"steps": steps, "digest": "none"}, cap)
            if not a:
                return None
            known[text] = None if a.get("stopped") else (a["steps"][-1]["ins"], bool(a["steps"][-1].get("refused")))
        return known[text]

    def as_expensive(self, less, before, one, cap, known, most=0):
        new, old = (self.last_step([*steps, one], cap, known) for steps in (less, before))
        return bool(new and old) and new[1] == old[1] and CLEARLY_MORE * new[0] >= max(old[0], most)

    def seeds(self, front, one, whole):
        before = front
        before, (whole,) = self.inside(before), self.inside([whole])
        parts, tails = [l for s in before for l in wrapped_leaves(s)] + [one], []
        refill = [l for l in parts[:-1] if names(l) & self.paid]
        for a in self.s.calls[one["c"]]["args"]:
            v = one["a"].get(a["name"], a.get("lo"))
            near = [x for x in (about(self.s, l, a["of"], v.get("b", 0) if isinstance(v, dict) else v) for l in refill) if x] if a["kind"] == "id" else []
            some = near[:SOME_CHOICES] + near[SOME_CHOICES:][-SOME_CHOICES:]
            for call in self.calls if some else ():
                undo, cheap = self.swapped(one, call), [self.swapped(x, call) for x in some]
                tails += [[undo, *some, one]] if undo else []
                tails += [[one, *cheap]] if all(cheap) else []
        some = [[one], [*wrapped_leaves(whole)][-1:] + refill, *(parts[-2 ** k:] for k in range(1, len(parts).bit_length() + 1))]
        groups = [i for i, s in enumerate(before) if len([*wrapped_leaves(s)]) > 1]
        some += [[*before[-2 ** k:], one] for k in range(max(0, len(before) - 1).bit_length() + 1) if any(i >= len(before) - 2 ** k for i in groups)]
        tails += some + [moved(self.s, t, k, self.s.top[k] // (2 * LOOP_ROUNDS)) for t in some for k in self.kinds(parts)]
        return [(front, tails[i:i + TAILS_PER_RUN]) for i in range(0, len(tails), TAILS_PER_RUN)]

    def swapped(self, step, call, source=None, given=None):
        path = list(nodes(step))
        if any(len(p.get("s", [0])) > 1 for p in path):
            return None
        old, new, inner = path[-1], {}, 0
        have = {k: [{"b": b}] for k, b in (given or {}).items()}
        numbers = [old["a"].get(a["name"], a["lo"]) * 1.0 / a["hi"] for a in source.calls[old["c"]]["args"] if a["kind"] == "int"] if source else []
        for a in (source or self.s).calls[old["c"]]["args"][given is not None:]:
            if is_object(a):
                v = spread(old["a"].get(a["name"], a["lo"] if a["kind"] == "id" else []))
                if v is None:
                    return None
                have.setdefault(a["of"], []).append(v)
        for a in self.s.calls[call]["args"]:
            if not is_object(a):
                new[a["name"]] = [] if a["kind"] == "list" else 0 if a.get("options") else round(numbers.pop(0) * a["hi"]) if numbers else a["lo"]
                continue
            if not have.get(a["of"]):
                if a["kind"] == "list" and call in self.s.build:
                    new[a["name"]] = []
                    continue
                return None
            v = have[a["of"]].pop(0)
            if a["kind"] == "list":
                v.setdefault("n", 1)
            elif "n" in v:
                inner = v.pop("n")
                v["k"] = (v.get("k", []) + [0] * len(path))[: len(path)] + [v.pop("e", 0)]
            new[a["name"]] = v
        out = copied(step)
        last = last_call(out)
        last.update(c=call, a=new)
        if inner:
            last["s"] = [{"c": last.pop("c"), "a": last.pop("a"), "n": inner}]
        return out if new else None

    def options(self, call):
        if call not in self.ways:
            ways, seen = [{}], {}
            for a in self.s.calls[call]["args"]:
                ways += [{a["name"]: [o] if a["kind"] == "list" else o} for o in range(len(a.get("options") or ()))]
            for args in ways:
                a = self.e.ask({"steps": [{"c": call, "a": args}]}, self.cap) if ways[1:] and call not in self.s.build else None
                seen.setdefault(a["digest"] if a else str(args), args)
            self.ways[call] = list(seen.values())
        return self.ways[call]

    def others(self, step, calls, given=None):
        for call in calls:
            for args in self.options(call):
                new = self.swapped(step, call, given=given)
                if new:
                    last_call(new)["a"].update(args)
                    yield new

    def number(self, r, n, hi=None):
        hi = hi or r.choice(sorted(self.s.top.values()) or [USUAL_NUMBER])
        return max(1, r.choice((n // 2, n * 2, n - 1, n + 1, 1, hi, int(math.exp(r.uniform(0, math.log(hi + 1)))))))

    def kinds(self, steps):
        return sorted({a["of"] for n in set().union(*map(names, steps)) for a in self.s.calls[n]["args"] if is_object(a)})

    def sized(self, before, tail, old, new):
        return resized(self.s, before, old, new), resized(self.s, tail, old, new)

    def resize(self, r, before, tail):
        old = r.choice(counts(before + tail) or [1])
        return self.sized(before, tail, old, self.number(r, old))

    def cut(self, r, before, tail):
        part = r.choice((before, tail, tail, tail))
        size = int(len(part) * 2 ** -r.uniform(0, 6)) or 1
        i = r.randrange(max(1, len(part) - size + 1))
        rest = part[:i] + part[i + size:]
        return (rest, tail) if part is before else (before, rest) if rest else None

    def swap(self, r, before, tail):
        i, call = r.randrange(len(tail)), [r.choice(self.calls)]
        ways = [(before, tail[:i] + [new] + tail[i + 1:]) for new in self.others(tail[i], call)]
        more = [(before + shifted(self.s, [tail[i]], {k: r.choice((1, -1, r.randint(1, self.s.top[k])))}), after) for _, after in ways for k in self.kinds([tail[i]])]
        return r.choice(r.choice([w for w in (ways, more, self.brought(r, before, tail, call)) if w] or [[None]]))

    def brought(self, r, before, tail, calls):
        made = [l for s in before for l in wrapped_leaves(s) if names(l) & set(self.s.build)]
        given = {k: self.object(r, before + tail, k)[1] or 0 for k in self.s.top if k not in self.s.owned}
        calls = [n for n in calls if takes(self.s.calls[n]) & self.s.owned]
        return [(before + [new], tail) for step in r.sample(made, min(FEW_CHOICES, len(made))) for new in self.others(step, calls, given)]

    def object(self, r, steps, kind=None):
        used = [(a["of"], v.get("b", 0)) for _, a, v in object_refs(self.s, steps) if kind in (None, a["of"])]
        return r.choice(used) if used else (None, None)

    def multiply(self, r, before, tail):
        fixed = r.choice((0, len(before)))
        steps = (before + tail)[fixed:]
        kind, value = self.object(r, r.choice((steps, tail)))
        if not kind:
            return None
        by, along = self.number(r, 1, self.s.top[kind]) + 1, r.choice([None, *(k for k in sorted(self.s.top) if k != kind)])
        steps = before[:fixed] + [multiplied(self.s, s, kind, value, by, along) for s in steps]
        return steps[:len(before)], steps[len(before):]

    def rename(self, r, before, tail):
        i, kinds = r.randrange(len(tail)), self.kinds(tail)
        if not kinds:
            return None
        k, some = r.choice(kinds), r.choice((slice(i, i + 1), slice(None)))
        by, cycle = r.choice(((0, 0), (1, 0), (count(tail[i]), 0), (self.s.top[k] // (2 * LOOP_ROUNDS), 0), (1, 2), (1, r.randint(2, self.s.top[k] + 1))))
        tail = list(tail)
        tail[some] = moved(self.s, tail[some], k, by, cycle)
        return before, tail

    def tweak(self, r, before, tail):
        part = r.choice((before or tail, tail, tail, tail))
        steps = [copied(s) for s in part]
        depth, at = r.choice(list(placed(r.choice(steps))))
        a = r.choice([None, *self.s.calls[at["c"]]["args"]] if "c" in at else [None])
        if not a:
            at["n"] = self.number(r, at.get("n", 1))
        elif is_plain_list(a) and r.random() < 0.5:
            old = at["a"].get(a["name"])
            at["a"][a["name"]] = {**old, "n": min(a["max_len"], max(1, round(old.get("n", 1) * 2 ** r.uniform(-1, 1))))} if isinstance(old, dict) and r.random() < 0.5 else self.s.long_list(r, a, old)
        elif a["kind"] == "list" and a.get("options"):
            at["a"][a["name"]] = [r.randrange(len(a["options"]))]
        elif is_object(a) or a["kind"] == "list":
            lo = a.get("lo", 0)
            v = spread(at["a"].get(a["name"], lo if a["kind"] == "id" else []))
            if v is None:
                return None
            v["b"] = max(lo, v.get("b", lo))
            if a["kind"] == "list" and r.random() < 0.5:
                v["n"] = min(a["max_len"], self.number(r, v.get("n", 1), a["max_len"]))
            elif r.random() < 0.5:
                v["k"] = [*v.get("k", []), *[0] * (depth + 1)][: depth + 1]
                v["k"][depth] = r.choice((0, 1, max(1, v.get("n", 1))))
                at["n"] = max(at.get("n", 1), self.number(r, at.get("n", 1), a["hi"]))
            else:
                same = [b for k, b in (self.object(r, before + tail) for _ in range(3)) if k == a["of"]]
                v["b"] = min(a["hi"], max(lo, r.choice([v.get("b", lo) + 1, v.get("b", lo) - 1, r.randint(lo, a["hi"]), *same])))
            at["a"][a["name"]] = v
        else:
            lo, hi = bounds(a)
            v = at["a"].get(a["name"], lo)
            b = v.get("b", 0) if isinstance(v, dict) else v
            at["a"][a["name"]] = min(hi, max(lo, r.choice((lo, hi, r.randint(lo, hi), b // 2, b * 2 + 1, int(math.exp(r.uniform(0, math.log(hi + 1))))))))
        return (before, steps) if part is tail else (steps, tail)

    def events(self, steps):
        made = (self.swapped(s, call) for s in steps for call in self.calls)
        return self.free + [[json.loads(s)] for s in dict.fromkeys(json.dumps(once(s)) for s in made if s)]

    def shifts(self, steps, rounds):
        far = {k: self.s.top[k] + 1 + rounds * max((v.get("r", 0) for _, a, v in object_refs(self.s, steps) if a["of"] == k), default=0) for k in self.kinds(steps)}
        return [{k: far[k] for k in some} for n in range(len(far) + 1) for some in itertools.combinations(far, n)]

    def wind(self, origin, x, life):
        for y in self.endless(x, life, PASS_S[x.key[2]]) if self.leads(x) else ():
            for z in self.sifted([y.on(rate) for rate in range(len(self.rates))]):
                self.tell("add", z, None)

    def nest(self, r, before, tail):
        i = r.randrange(len(before) + 1)
        part, event = self.inside(before[i:i + r.randint(0, SOME_CHOICES)]), r.choice([[], *self.events([r.choice(before + tail)])])
        if turns(tail) == 1 and part + event:
            rounds = self.number(r, LOOP_ROUNDS, LONG_LOOP_ROUNDS) + 1
            return before, wound(self.s, tail, rounds, event, part, r.choice(self.shifts(before + tail, rounds)), r.random() < 0.5)

    def variants(self, call):
        for args in self.options(call):
            base = {"c": call, "a": {a["name"]: [] if a["kind"] == "list" else 0 if a.get("options") else a["lo"] for a in self.s.calls[call]["args"]} | args, "n": 1}
            yield base
            for a in self.s.calls[call]["args"]:
                if a["kind"] == "int" and args == self.options(call)[0]:
                    for v in {min(a["hi"], a["lo"] + 1), a["hi"], *a.get("learned", ())} - {a["lo"]}:
                        yield {**base, "a": {**base["a"], a["name"]: v}}
                elif is_plain_list(a) and args == self.options(call)[0]:
                    for v in long_lists(a):
                        yield {**base, "a": {**base["a"], a["name"]: v}}

    def again(self, body, j, call):
        one = body[j]
        shared = list(self.others(one, [call])) if len(one.get("s", ())) < 2 and self.s.objects[last_call(one)["c"]] else []
        copies = [copied(one)]
        for args in self.options(last_call(one)["c"]) if len(one.get("s", ())) < 2 else ():
            other = copied(one)
            last_call(other)["a"].update(args)
            copies += [other] if other != copies[0] and other not in copies else []
        for new in shared or self.variants(call):
            yield [*body[:j], new, *body[j:]]
            for copy in copies:
                yield [*body[:j], new, copy, *body[j:]]
                yield [*body[:j + 1], new, copy, *body[j + 1:]]

    def together(self, steps):
        spots = list(sizes_in(self.s, steps))
        for (i, j, name, v, range_), (k, l, other, w, wide) in itertools.combinations(spots, 2):
            if (name, other) == (None, None) and v != w:
                continue
            for size in {2, 3, v + 1, w + 1, 2 * v, 2 * w, *(x for x in self.s.limits if x <= LARGEST_REPEAT)}:
                for a, b in {(size, size), (size, size + w - v), (size + v - w, size)}:
                    if all(x > 0 if of is None else of[0] <= x <= of[1] for x, of in ((a, range_), (b, wide))) and (a, b) != (v, w):
                        yield resized_at(steps, [(i, j, name, a), (k, l, other, b)])

    def repeated(self, body, j, level):
        sizes = sorted({2 ** k for k in range(1, 11)} | {x for x in self.s.limits if 2 < x <= LARGEST_REPEAT})
        for i in range(j, max(-1, j - FEW_CHOICES), -1):
            run = [deeper(z, level) for z in body[i:j + 1]]
            spots = [(None, None)] + [(k, a) for k, z in enumerate(run) if "c" in z for a in self.s.calls[z["c"]]["args"] if a["kind"] in ("id", "int")]
            for k, a in spots:
                made = [copied(z) for z in run]
                if a:
                    v = made[k]["a"].get(a["name"], a["lo"])
                    v = dict(v) if isinstance(v, dict) else {"b": v}
                    v["k"] = (v.get("k", []) + [0] * (level + 1))[:level + 1]
                    v["k"][level] = max(1, v.get("n", 1) * v.get("e", 0), made[k].get("n", 1))
                    made[k]["a"][a["name"]] = v
                for n in sizes:
                    yield [*body[:i], {"n": n, "s": made}, *body[j + 1:]]

    def fitting(self, before, tail):
        a = self.e.ask({"steps": before + tail, "digest": "none", "only": [*COST_FIELDS, "meters"]}, self.cap)
        if not a or a.get("stopped"):
            return
        seen = [s.get("meters", {}) for s in a["steps"]]
        for i, step in enumerate(tail):
            if "c" not in step:
                continue
            near = seen[len(before) + i - 1] if len(before) + i else {}
            numbers = {n for v in near.values() for n in (v - 1, v, v + 1)} | {count(z) for z in (before + tail)[:len(before) + i]}
            for a in self.s.calls[step["c"]]["args"]:
                old = step["a"].get(a["name"])
                for v in sorted(n for n in numbers if a["kind"] == "int" and a["lo"] <= n <= a["hi"] and n != old):
                    yield [*tail[:i], {**step, "a": {**step["a"], a["name"]: v}}, *tail[i + 1:]]

    def comb(self, origin, x, part, path, j, price=0, at=0, turns=1):
        if self.beaten(x):
            return
        steps = x.steps[part]
        if path == "fit":
            ways = self.fitting(*x.steps)
        elif path == "pair":
            ways, part = iter([[*x.tail, *copied_all(j)]]), 1
        elif path is None:
            ways = self.together(steps)
        else:
            body = dict(bodies(steps))[path]
            ways = (put_back(steps, path, new) for new in itertools.chain(self.repeated(body, j, len(path)), (z for call in self.calls for z in self.again(body, j, call))))
        size = TAILS_PER_RUN * (8 if part else 1)
        ways = list(itertools.islice(ways, COMBED_WAYS * SOME_CHOICES))
        random.Random(f"{x.id}/{path}/{j}").shuffle(ways)
        ways, end = ways[:max(size * FEW_CHOICES, int(COMB_RUNS * self.cap / max(1, x.weight)))], self.budget.clock() + COMB_SLICE_S
        for i in range(at, len(ways), size):
            if self.late(SEARCH_END) or self.budget.exhausted():
                return
            if i > at and self.budget.clock() > end:
                return self.soon((turns + 1) * price, origin, "comb", (x, part, path, j, price, i, turns + 1), (*x.key[:3], *sorted(x.calls)))
            some = ways[i:i + size]
            if part:
                self.judge(origin, x.before, some, x)
            else:
                for new in some:
                    if self.late(SEARCH_END) or self.budget.exhausted():
                        return
                    self.judge(origin, new, [x.tail], x)

    def combed(self, x):
        kind = (*x.key[:3], *sorted(x.calls))
        pool = {k: l for k, l in self.pool.items() if reached(k) == reached(x.key)}
        if x.weight > self.cap / HEAVY_LOOP_DIVISOR or self.beaten(x, COMBED_LEAD) or any(h.value > x.value and h.calls <= x.calls for k, l in pool.items() if k[:3] == kind[:3] for h in l):
            return
        self.tell("comb_of", kind, x.value)
        best = max(l[0].value for k, l in pool.items() if k[2] == x.key[2] and l)
        price = x.weight / self.cap * (best / x.value) ** 2
        for part, steps in enumerate(x.steps):
            jobs = [(path, j) for path, body in bodies(steps) for j in range(len(body))]
            for job in [(None, 0), *jobs, *[("fit", 0)] * part] if len(jobs) <= SOME_CHOICES * FEW_CHOICES else ():
                self.soon(price, x.key[3], "comb", (x, part, *job, price), kind)
        for other, l in pool.items() if x.key[2] == 0 else ():
            y = l[0] if l else None
            if y and other[2] == 0 and other[1] != x.key[1] and y.weight <= self.cap / HEAVY_LOOP_DIVISOR:
                self.soon(price, x.key[3], "comb", (x, 1, "pair", y.tail, price), kind)

    def beaten(self, x, by=1):
        return any(x.value < by * value and x.calls.issuperset(kind[3:]) for kind, value in self.old.items() if kind[:3] == x.key[:3] and self.s.outside.isdisjoint(kind[3:]) != reached(x.key))

    def comb_of(self, kind, value):
        self.old[kind] = max(value, self.old.get(kind, 0))

    def change(self, r, before, tail):
        moves = self.resize, self.cut, self.swap, self.multiply, self.rename, self.tweak, self.nest
        return r.choice(moves)(r, before, tail)

    def mends(self, before, tail):
        steps = before + tail
        for i, step in enumerate(steps):
            for j, n in enumerate(nodes(step)):
                for args in self.options(n["c"]) if "c" in n else ():
                    new = altered(steps, i, j, args)
                    yield new[:len(before)], new[len(before):]
        for make in (m for step in steps for m in self.others(step, self.s.build)):
            yield [make, *before], tail

    def mended(self, before, tail):
        def run(before, tail):
            a = self.e.ask({"steps": before + tail, "digest": "none"}, self.cap)
            return (a["odd"], sum(s["ins"] for s in a["steps"][-len(tail):])) if a and not a.get("stopped") else (math.inf, 0)

        def good(before, tail):
            nonlocal odd
            now, ins = run(before, tail)
            better = now < odd and ins >= cost / 2
            odd = now if better else odd
            return better
        odd, cost = run(before, tail)
        return self.walked((before, tail), lambda *steps: self.mends(*steps) if 0 < odd < math.inf else (), good)

    def renewed(self, before, tail):
        made = [s for s in before if names(s) <= set(self.s.build)]
        return [moved(self.s, made + tail[i:] + tail[:i], k, self.s.top[k] // (2 * LOOP_ROUNDS)) for i in range(min(SOME_CHOICES, len(tail))) for k in self.kinds(tail)]

    def known(self, origin, before, tail):
        before, tail = flat(before), flat(tail)
        before, tail = self.mended(before, tail)
        for setup, _ in self.brought(self.drawn(str(origin)), before, tail, self.calls):
            self.soon(1, origin, "judge", (setup, [tail]))
        self.soon(1, origin, "judge", (before, self.renewed(before, tail)))
        self.judge(origin, before, [tail], cap=KNOWN_LOOP_CAP_FACTOR * self.cap)
        self.journal.read()
        for n in counts(before + tail)[:1] if any(k[3] == origin and x.weight > self.cap / 20 for k, l in self.pool.items() for x in l) else ():
            self.soon(0, (*origin, n), "known", self.sized(before, tail, n, n // 2))

    def carry(self, origin, before, tail, source):
        before, tail = flat(before), flat(tail)
        used = sorted(set().union(*map(names, before + tail)))

        def matches(name):
            c = source.calls[name]
            if name in source.outside:
                return [None] + [(name, None)] * (name in self.s.outside and shape(self.s.calls[name]) == shape(c))
            if name in source.build:
                return [(n, None) for n in self.s.build if shape(self.s.calls[n]) == shape(c)][:1] or [None]
            return [None] + [(n, args) for n in self.calls if takes(self.s.calls[n]) == takes(c) for args in self.options(n)]

        def put(step, way):
            if "s" in step and len(step["s"]) > 1:
                body = [x for x in (put(s, way) for s in step["s"]) if x]
                return {**step, "s": body} if body else None
            to = way[last_call(step)["c"]]
            out = to and (copied(step) if to[1] is None else self.swapped(step, to[0], source))
            if out:
                last_call(out).update(c=to[0], a={**last_call(out)["a"], **(to[1] or {})})
            return out

        def translated(steps, way):
            return [x for x in (put(s, way) for s in steps) if x]
        ways, groups, kept = [matches(n) for n in used], {}, {}
        for way in (dict(zip(used, w)) for w in itertools.product(*ways)) if math.prod(map(len, ways)) <= 1e5 else ():
            if self.late(START_END):
                break
            a, b = (translated([lessened(s, CARRIED_REPEATS) for s in part], way) for part in (before, tail))
            if b and self.allowed(a, b):
                groups.setdefault(json.dumps(a), {}).setdefault(json.dumps(b), (a, b, way))
        jobs = [l[i:i + 8 * TAILS_PER_RUN] for l in (list(g.values()) for g in groups.values()) for i in range(0, len(l), 8 * TAILS_PER_RUN)]
        found = [(self.valued(*t[:2], a)[0], *t[1:], a) for job in jobs for t, a in zip(job, self.run(job[0][0], [t[1] for t in job])) if a and a["loop"]["calls"]]
        for _, b, way, a in sorted((f for f in found if f[0] >= LEAST_RATE), key=lambda f: -f[0]):
            whole = translated(before, way), translated(tail, way)
            best = kept.setdefault((*loop_key(self.s, b, a), bool(outside(self.s, whole[0]))), [])
            best += [whole] if len(best) < 2 * LOOPS_KEPT else []
        for j, new in enumerate(x for l in kept.values() for x in l):
            self.soon(0, (*origin, j), "known", new)

    def unfold(self, origin, program, share, whole_front=False):
        x = self.lighter(program, share, whole_front)
        if x:
            before, (one,) = self.mended(x[0], [x[1]])
            for i, group in enumerate(self.seeds(before, one, x[2])):
                self.soon((i + 1) * 10 * share, origin, "judge", group)
            self.soon(CYCLE_PRIORITY, origin, "cycles", (before, one))

    def moved_levels(self, before, steps):
        only = [*COST_FIELDS, "meters"]
        a = self.e.ask({"steps": before, "digest": "none", "only": only, "tries": [{"steps": [z], "digest": "none", "max_ins": int(self.cap), "only": only} for z in steps]}, self.cap)
        for step, x in zip(steps, a.get("tries", ()) if a else ()):
            if x.get("ok") and not x.get("stopped") and not x["odd"] and not x["steps"][0]["skipped"]:
                yield step, {m: x["meters"][m] - a["meters"][m] for m in self.s.maxima}

    def closed(self, some, moved, step, back):
        a, b = next(((moved[m], back[m]) for m in moved if moved[m] or back[m]), (1, 1))
        times, again = abs(b) // math.gcd(a, b), abs(a) // math.gcd(a, b)
        fits = a * b < 0 and max(times, again) <= LARGEST_REPEAT and all(times * moved[m] + again * back[m] == 0 for m in moved)
        return [[*([{"n": times, "s": some}] if times > 1 else some), {**step, "n": again}]] if fits else []

    def cycles(self, origin, before, one):
        call = last_call(one)["c"]
        if self.late(SEARCH_END):
            return
        have = any(call in names(step) for l in self.pool.values() for x in l[:1] for step in x.tail)
        near = [z for c in self.calls if c not in self.s.settings for z in (list(self.others(one, [c])) or self.variants(c))]
        for _, first in self.moved_levels(before, [one]):
            if have and not any(first.values()):
                continue
            seconds = list(self.moved_levels([*before, one], near))
            tails = [t for step, more in seconds for t in self.closed([one], first, step, more)]
            for step, more in () if have else list({str(more): (step, more) for step, more in seconds if any(more.values())}.values())[:SOME_CHOICES]:
                both = {m: v + more[m] for m, v in first.items()}
                tails += [t for last, back in self.moved_levels([*before, one, step], near) if any(back.values()) for t in self.closed([one, step], both, last, back)]
            for i in range(0, len(tails), TAILS_PER_RUN):
                self.judge(origin, before, tails[i:i + TAILS_PER_RUN])

    def work(self, process):
        r = self.drawn(process)
        while not self.late(SEARCH_END) and not self.budget.exhausted():
            job = None
            self.journal.read()
            with self.lock:
                self.journal.read()
                spent = (self.budget.clock() - self.start) * self.width
                if not self.todo and not self.sums["second"]:
                    self.sums["second"] = self.budget.clock() - self.start
                ahead = self.ahead(spent)
                how, kind = self.turn() if not ahead and self.sums["aside"] < COMB_TIME_SHARE * (spent - self.sums["given"]) else (None, None)
                pool = {k: l for k, l in self.pool.items() if k[3][0] != self.first} if ahead else self.pool
                line = self.todo if ahead else self.rest
                if kind is not None or line and (not pool or r.random() < 0.7):
                    job = (self.aside[kind] if kind is not None else line)[0]
                    self.tell("take", kind, ahead)
                    self.sums.add("busy", 1)
                elif self.by_money and not pool and not self.sums["busy"]:
                    return
            begun = self.budget.clock()
            if job:
                slot = "comb" if kind is not None else job[2] if ahead else "late"
                with self.budget.account(slot):
                    getattr(self, job[2])(job[1], *self.journal.get(job[3]))
                    if kind is not None:
                        self.sums.add("aside", self.budget.clock() - begun)
                        self.tell("paid_for", how, kind, self.budget.clock() - begun)
            elif pool:
                with self.budget.account("climb"):
                    self.climb(r, pool)
            else:
                time.sleep(0.05)
            self.sums.add("given", (self.budget.clock() - begun) * bool(job and ahead))
            self.sums.add("busy", -bool(job))

    def ahead(self, spent):
        return bool(self.todo) and (self.sums["given"] <= self.given * spent or not (self.pool or self.rest))

    def climb(self, r, pool):
        part = r.choice((slice(0, 3), slice(3, 4)))
        this = r.choice(sorted({k[part] for k in pool}))
        x = r.choice([x for k, l in pool.items() if k[part] == this for x in l])
        tails = []
        for i in range(int(min(8 * TAILS_PER_RUN, max(TAILS_PER_RUN, x.setup / (FIRST_ROUNDS * x.turn))))):
            got = self.change(r, x.before, x.tail)
            while got and r.random() < 0.4:
                got = self.change(r, *got)
            if got and got[0] == x.before:
                tails.append(got[1])
            elif got and i < TAILS_PER_RUN and not self.late(SEARCH_END) and not self.budget.exhausted():
                self.judge(x.key[3], got[0], [got[1]], x)
        self.judge(x.key[3], x.before, tails, x)

    def rerun(self, x, before, tail):
        if not self.allowed(before, tail, x):
            return None
        a, = self.run(before, [tail], scaled(LOOP_ROUNDS, tail), cap=STEADY_RUN_CAP_FACTOR * self.room(x), life=PASS_S[x.key[2]])
        return self.like(x, before, tail, a)

    def like(self, x, before, tail, a):
        values = self.valued(before, tail, a) if a else (0, 0)
        return Loop(before, tail, self.key(before, tail, a, *x.key[2:4]), values, a) if min(values) and a["loop"]["calls"] else None

    def tried(self, x, ways, by):
        out, tails = [], {}
        for way in ways:
            steps, then = enlarged(self.s, x.before + x.tail, way, by)
            before, tail = steps[:len(x.before)], steps[len(x.before):]
            if self.allowed(before, tail, x) and not any((before, tail) == t[:2] for l in tails.values() for t in l):
                tails.setdefault(json.dumps(before), []).append((before, tail, then))
        for l in tails.values():
            for i in range(0, len(l), TAILS_PER_RUN):
                some = l[i:i + TAILS_PER_RUN]
                out += [(y, then) for (before, tail, then), a in zip(some, self.run(some[0][0], [tail for _, tail, _ in some], cap=min(self.room(x), 2 * max(1, by) * (x.setup + FIRST_ROUNDS * x.each)), life=PASS_S[x.key[2]])) if (y := self.like(x, before, tail, a))]
        return out

    def grow(self, x):
        more = lambda y, than: y.value > CLEARLY_MORE * than
        found = [y for a in self.run(x.before, [x.tail], cap=self.room(x), life=PASS_S[x.key[2]]) if (y := self.like(x, x.before, x.tail, a))]
        trail, apart = [y for y in found if y.key == x.key], {}
        for by in GROWTH_FACTORS:
            while trail and by * trail[-1].each <= self.most and not self.budget.exhausted():
                now = trail[-1]
                steps = now.before + now.tail
                places = sum(1 for s in steps for _ in nodes(s))
                got = self.tried(now, [*(("count", n) for n in counts(steps)[:COUNTS_TRIED]), *(("step", i) for i in range(places) if places <= STEPS_TRIED)], by)
                for y, _ in got:
                    if y.key != x.key and more(y, max(now.value, self.best(y.key)[y.key[2]], apart[y.key].value if y.key in apart else 0)):
                        apart[y.key] = y
                y, way = max(((y, way) for y, way in got if y.key == x.key and more(y, now.value)), key=lambda t: t[0].value, default=(None, None))
                if not y:
                    break
                while y and y.key == x.key and more(y, trail[-1].value):
                    trail.append(y)
                    (y, way), = by * y.each <= self.cap / (2 * FIRST_ROUNDS) and self.tried(y, [way], by) or [(None, None)]
        fits = [y for y in trail[:0:-1] if y.each <= self.most]
        for some in (fits, [y for y in trail[:0:-1] if y not in fits], *([y] for y in apart.values())):
            for y in some:
                z = self.rerun(y, y.before, y.tail)
                if not z and self.budget.exhausted():
                    z = y
                if z and z.key == y.key and z.value >= SAME_RATE_SHARE * y.value:
                    for same in self.sifted([z.on(rate) for rate in range(len(self.rates))]):
                        same.top, same.later = same.value, y.each > self.most
                        self.tell("add", same, None)
                    break

    def sizes(self, x):
        sizes = counts(x.before + x.tail)[:COUNTS_TRIED]
        base, *found = self.e.aside(lambda t: self.rerun(x, *self.sized(x.before, x.tail, *t)), [(0, 0)] + [(n, new) for n in sizes for new in (n // 2, n * 2)])
        ratio = lambda y: round(y.value / base.value, 2) if y and base else None
        better = sorted((y for y in found if (ratio(y) or 0) > 1.02), key=lambda y: -y.value)
        return [{"size": n, "half": ratio(h), "double": ratio(d)} for n, h, d in zip(sizes, found[::2], found[1::2])], better

    def less(self, before, tail):
        for part in (before, tail):
            for size in (len(part) >> k for k in range(len(part).bit_length())):
                for i in range(0, len(part), size):
                    rest = part[:i] + part[i + size:]
                    if part is before or rest:
                        yield (rest, tail) if part is before else (before, rest)
        for old in counts(before + tail):
            for new in sorted({1, old // 8, old // 2, old * 3 // 4} - {0}):
                yield self.sized(before, tail, old, new)
        for i, step in enumerate(before + tail):
            for j, n in enumerate(nodes(step)):
                for a in self.s.calls[n["c"]]["args"] if "c" in n else ():
                    v = n["a"].get(a["name"])
                    for w in sorted({a["lo"], max(a["lo"], v // 2)}) if a["kind"] == "int" and isinstance(v, int) else ():
                        if w >= v:
                            continue
                        steps = altered(before + tail, i, j, {a["name"]: w})
                        yield steps[:len(before)], steps[len(before):]

    def walked(self, steps, ways, good):
        at, end = 0, self.budget.clock() + SHRINK_TIME_SHARE * self.seconds
        while True:
            for at, way in itertools.chain(itertools.islice(enumerate(ways(*steps)), at, None), itertools.islice(enumerate(ways(*steps)), at)):
                if self.budget.clock() > end or self.budget.exhausted():
                    return steps
                if good(*way):
                    steps = way
                    break
            else:
                return steps

    def lean(self, x):
        low, now = min(x.value, x.rows[x.key[2]][self.rates[x.key[2]]]) if x.rows else x.value, x.value

        def good(before, tail):
            nonlocal now
            y = self.rerun(x, before, tail)
            if not y or y.key != x.key or y.value < EQUAL_RATE_SHARE * (low if tail == x.tail else now):
                return False
            now = min(now, y.value) if tail == x.tail else now
            return True
        return self.rerun(x, *self.walked((x.before, x.tail), self.less, good)) or x

    def ranked(self):
        out = {}
        for x in sorted((x for l in self.pool.values() for x in l), key=lambda x: -x.value):
            out.setdefault(self.listed(x.key), []).append(x)
        return out

    def listed(self, key, rate=None):
        return (*key[:2], key[2] if rate is None else rate, *[True] * (key[3][0] == self.first), *key[4:])

    def measured(self, x, l, paid):
        n, each, first, end, out = len(l["ins"]), loop_span(self.s, x.tail), loop_span(self.s, x.before), loop_settled(l, x.long), []
        seldom = typical(l)
        whole = list(zip(*(itertools.accumulate(v, initial=s) for v, s in zip(loop_columns(l), (0, *paid[:2], *(0 if p.get("assumed") else v for p, v in zip(self.s.prices, paid[2:])))))))
        ways = [(None, loop_rates(*end[:3], each, self.s.speed), end)] if end else []
        ways += [(i, loop_rates(*whole[i][:3], i * each + first, self.s.speed), [v / i for v in whole[i]]) for i in range(min(n, x.many(LOOP_ROUNDS)), n + 1)]
        for rate in range(len(self.rates)):
            high = EQUAL_RATE_SHARE * max(values[rate] for i, values, _ in ways if i)
            top = ways[:bool(end)] + [[w for w in ways if w[0] and w[1][rate] >= high][-1]]
            out.append([{**dict(zip(self.rates, values)), "ins": round(ins), self.s.sent: round(sent), **{p["name"]: round(v, 2) for p, v in zip(self.s.prices, beside)}, "wait_s": round(waited / MICROSECONDS_PER_SECOND, 1), "period": loop_period(l), "rounds": n, "lasts": i, **({"sent": sent, "idle_s": loop_seconds(0, sent, waited, self.s.speed), "apart_s": each if i is None else each + first / i, **seldom} if seldom else {})}
                        for i, values, (ins, sent, waited, *beside) in sorted(top, key=lambda w: -w[1][rate] * (SAME_RATE_SHARE if w[0] else 1))])
        return out, n >= x.long or end and n >= x.many(8 * LOOP_ROUNDS)

    def inner(self, x, a, rounds):
        for s, whole in zip(x.tail, a["steps"][len(x.before):]):
            if s.get("pass"):
                return {"inner": {"rounds": s["n"], "ins": round(whole["ins"] / rounds / s["n"]), self.s.sent: round(whole["sent"] / rounds / s["n"])}}
        return {}

    def paced(self, x, pace, least):
        found, n = None, 2 * LOOP_ROUNDS if turns(x.tail) == 1 else x.long
        while True:
            a = self.e.ask({**fair(x.before, x.tail, n, "end", pace), "only": CONFIRMED_FIELDS}, self.money() // (2 if found else 1))
            l = a and ran(a, is_refused(x.key[0]))
            if a and a.get("odd"):
                return None, (0, 0)
            seen = len(l["ins"]) if a else 0
            if seen < x.many(LOOP_ROUNDS) or found and seen <= found[0][0]["rounds"]:
                return found, (0, 0) if a and not a.get("stopped") else None
            if min(l["sent"]) <= 0:
                return None, (0, 0)
            found, clear = self.measured(x, l, x.paid)
            now = loop_rates(*(sum(l[k][seen // 2:]) for k in LOOP_TOTALS), (seen - seen // 2) * loop_span(self.s, x.tail), self.s.speed)
            most = [max(v, rows[0][name]) for v, name, rows in zip(now, self.rates, found)]
            if most[0] < LEAST_RATE or all(v < low for v, low in zip(most, least)):
                return None, (0, 0)
            more = {"pass_s": pace, "pass_ins": max(l["pass"][seen // 2:]), **self.inner(x, a, seen), **heap.listened(self.e, lambda: heap.confirmed(a, l, seen, self.s, len(x.before)), {})}
            found = [[{**row, **more} for row in rows] for rows in found]
            ends, enough = all(v < STEADY_SHARE * max(row[name] for row in rows) for v, name, rows in zip(now, self.rates, found)), x.many(8 * LOOP_ROUNDS)
            if clear or a.get("stopped") or ends and n >= enough:
                used_up = any(low < 0 for low, _ in loop_drifts(l["meters"][seen // 5:]))
                return found, None if a.get("stopped") and not clear else [rows[0][name] for name, rows in zip(self.rates, found)] if used_up else now
            n = enough if (ends or loop_period(l)) and n < enough else x.long
            if x.setup + 2 * seen * x.each > self.money() // 2:
                return found, None

    def checked(self, x, pace):
        def run(tail, seed):
            a = self.e.ask({**fair(x.before, tail, x.many(2 * LOOP_ROUNDS), "end", pace), "seed": seed}, self.money())
            l = a and not a["odd"] and ran(a, is_refused(x.key[0]))
            return l if l and len(l["ins"]) >= x.many(LOOP_ROUNDS) and min(l["sent"]) > 0 else None
        return self.e.aside(lambda t: run(*t), zip((x.tail, later(self.s, x.tail)), CONFIRM_SEEDS))

    def proved(self, x, least=(LEAST_RATE, 0)):
        (first, *ends), (second, late) = self.e.aside(lambda pace: self.paced(x, pace, least), PROOF_PASS_S[:2])
        rows, bar = [], [max(low, second[i][0][name] / SAME_RATE_SHARE) if second and not second[i][0]["lasts"] else low for i, (low, name) in enumerate(zip(least, self.rates))]
        third, last = self.paced(x, PROOF_PASS_S[2], bar) if not first or first[0][0]["lasts"] else (None, (0, 0))
        x.at_the_end = [*map(max, zip(*ends, late, last))] if None not in (*ends, late, last) else None
        paces = [found for found in (first, second, third) if found]
        for i, name in enumerate(self.rates):
            some = [row for found in paces for row in found[i] if row[self.rates[0]] >= LEAST_RATE and row[name] >= least[i]]
            row = chosen([row for row in some if row["lasts"] in (None, row["rounds"])], name, self.rates[1 - i])
            ends = max((other for other in some if other["lasts"]), key=lambda row: row[name], default=None)
            if ends and (not row or worth(ends, name) >= worth(row, name)):
                x.lives.add((ends["lasts"], ends["pass_s"]))
            rows += [row] if row else []
        runs = {pace: self.checked(x, pace) for pace in {row["pass_s"] for row in rows}}

        def held(row, i, name):
            again, ins = [self.measured(x, l, [0] * len(x.paid))[0][i][0] for l in runs[row["pass_s"]]], runs[row["pass_s"]][0]["calls"]
            low = min([row, *again], key=lambda row: row[name])
            slow = {}
            if "l2" in row:
                fast, middle, *_ = sorted([row, *again], key=lambda row: take.timed(row)[take.TIME_COLUMN + name])
                slow = {**{k: low[k] for k in ("sent", "idle_s", "apart_s")}, **{k: fast[k] for k in LOOP_TIMES}, **{k + MIDDLE: middle[k] for k in LOOP_TIMES}}
            return take.timed({"list": name, "who": loop_payer(self.s, x.key[0], low), "call": x.key[1], **row, **{k: low[k] for k in (*self.rates, "ins", self.s.sent, *(p["name"] for p in self.s.prices), "wait_s")}, **slow, "seeds": [round(r[name]) for r in again], f"setup_{self.s.sent}": x.paid[0], **{f"setup_{p['name']}": v for p, v in zip(self.s.prices, x.paid[2:]) if not p.get("assumed")}, **self.source(x), **self.turned(x, low, runs[row["pass_s"]][0]),
                    "share": {n: round(v / sum(ins.values()), 2) for n, v in ins.items() if v >= 0.01 * sum(ins.values())}, "paces": [found[i][0] for found in paces], "program": looped(x.before, x.tail, x.many(LOOP_ROUNDS))})
        rows = [[held(row, i, name) for row in rows if all(runs[row["pass_s"]])] for i, name in enumerate(self.rates)]
        rows = [chosen([row for row in some if row[self.rates[0]] >= LEAST_RATE], self.rates[i], self.rates[1 - i]) for i, some in enumerate(rows)]
        return rows if all(rows) else None

    def turned(self, x, row, l):
        half, more = len(l["ins"]) // 2, [p for p in self.s.prices if p.get("ins")]
        if not more:
            return {}
        each = {p["name"]: sum(l["paid"][p["name"]][half:]) / (len(l["ins"]) - half) for p in more}
        ins = row["ins"] + sum(each[p["name"]] * p["ins"] for p in more)
        return {"turns": {**{n: round(v, 2) for n, v in each.items()}, "what": ", ".join(p["what"] for p in more), "ins": round(ins), **dict(zip(self.rates, loop_rates(ins, row[self.s.sent], row["wait_s"] * MICROSECONDS_PER_SECOND, loop_span(self.s, x.tail), self.s.speed)))}}

    def best(self, key):
        have = [self.done.get(self.listed(key, i)) for i in range(len(self.rates))]
        return [EQUAL_RATE_SHARE * worth(h.rows[i], name) if h else 0 for i, (name, h) in enumerate(zip(self.rates, have))]

    def check(self, x):
        (y, lacking), cut = self.cut_off(self.plainly, x)
        y = y if y and y.key[0] == x.key[0] else None
        x.plain = y.values if y else (0, 0)
        if lacking and self.needed(x) and not cut:
            self.e.not_run, cut = getattr(self.e, "not_run", 0) + 1, True
        x.checked = not cut
        return y, cut

    def needed(self, x):
        return CLEARLY_MORE * x.plain[x.key[2]] < x.value

    def sifted(self, found):
        if not found or not reached(found[0].key):
            return found
        y, cut = self.check(found[0])
        for x in found:
            x.plain, x.checked = found[0].plain, found[0].checked
        known = lambda y: max((h.value for k, l in self.pool.items() if k[:3] == y.key[:3] and not reached(k) for h in l), default=0)
        plain = [] if cut or not y else [y.on(x.key[2]) for x in found if not self.needed(x)]
        for z in plain:
            z.top = z.value
        return [*(x for x in found if not cut and self.needed(x)), *(y for y in plain if y.value > known(y) / EQUAL_RATE_SHARE)]

    def plainly(self, x):
        before = self.inside(x.before)
        runs = [self.run(before, [x.tail], x.many(LOOP_ROUNDS), cap=STEADY_RUN_CAP_FACTOR * self.room(x), life=pace, odd=True)[0] for pace in PASS_S]
        ways = [y for a in runs if a and not a.get("odd") and (y := self.like(x, before, x.tail, a))]
        for y in ways[:1]:
            y.values = tuple(map(max, zip(*(z.values for z in ways))))
        return ways[0] if ways else None, not all(runs)

    def keep(self, x):
        good, lives = self.tested(x)
        return good + self.restarted(x, lives)

    def tested(self, x):
        self.journal.read()
        good = []
        if x.rows is None and reached(x.key) and self.places()(self.listed(x.key), x.value)[0]:
            return good, set()
        if x.rows is None and reached(x.key) and not x.checked and x.value >= self.best(x.key)[x.key[2]]:
            y, cut = self.check(x)
            if y and any(CLEARLY_MORE * v >= w for v, w in zip(y.values, x.values)):
                self.tell("add", y, None)
                good = self.tested(y)[0]
            if not cut and not self.needed(x):
                self.tell("fail", x.id)
            if cut or not self.needed(x):
                return good, set()
        if x.rows is None and x.value >= self.best(x.key)[x.key[2]]:
            x.rows, cut = self.cut_off(self.proved, x, self.best(x.key))
            if x.rows:
                answers = self.answers(x)
                for rate, answer in enumerate(answers):
                    if answer:
                        self.tell("answered", (x.key[1], rate, x.name))
                self.lacked_time |= None in answers and not cut
            elif not cut and self.money() >= x.setup + x.many(2 * LOOP_ROUNDS) * x.each:
                self.tell("fail", x.id)
            elif not cut:
                self.lacked_time = True
        lives, x.lives = x.lives, set()
        good = [*good, *self.place(x)]
        self.write(WRITE_PAUSE_S)
        return good, lives

    def answers(self, x):
        least, ends, n = [v / CLEARLY_MORE for v in x.values], x.at_the_end, x.many(LONG_LOOP_ROUNDS)
        out = [True if row[name] >= low else None if ends is None else ends[i] < low for i, (row, name, low) in enumerate(zip(x.rows, self.rates, least))]
        if False not in out or n <= x.long:
            return out
        most = [0, 0]
        for pace in PASS_S:
            a = self.e.ask(fair(x.before, x.tail, n, life=pace), self.money())
            if not a or a.get("stopped") and not a.get("odd"):
                return [known or None for known in out]
            l, half = ran(a, is_refused(x.key[0])), n // 2
            if not a.get("odd") and len(l["ins"]) >= n:
                most = [*map(max, most, loop_rates(*(sum(l[k][half:]) for k in LOOP_TOTALS), (n - half) * loop_span(self.s, x.tail), self.s.speed))]
        return [known or v < low for known, v, low in zip(out, most, least)]

    def restarted(self, x, lives):
        good = []
        for y in (z for life in lives for y in self.endless(x, *life) for z in self.sifted([y])[:1]):
            y.rows = self.proved(y, self.best(y.key))
            if y.rows and not any(row["lasts"] for row in y.rows):
                good += self.place(y)
                break
        self.write(WRITE_PAUSE_S)
        return good

    def place(self, x):
        good = []
        with self.lock:
            self.journal.read()
            for i, name in enumerate(self.rates) if x.rows else ():
                key = loop_payer(self.s, x.key[0], x.rows[i]), *x.key[1:]
                value, low, have = worth(x.rows[i], name), self.best(key)[i], self.done.get(self.listed(key, i))
                if CLEARLY_MORE * x.plain[i] >= value:
                    continue
                if not have or EQUAL_RATE_SHARE ** 2 * value > low or value >= low and x.weight < have.weight:
                    good.append(i)
                    self.tell("settle", self.listed(key, i), x)
        return good

    def endless(self, x, life, pace):
        shifts, refill = self.shifts(x.before + x.tail, life), self.inside(x.before)
        events = self.events(sorted(x.before, key=count)[-FEW_CHOICES:])
        ways = [([], refill, by) for by in shifts] + [(event, refill, by) for event in events for by in (shifts[0], shifts[-1])]
        tails = [wound(self.s, x.tail, life, *way, False) for _, way in self.back(x, pace, ways, life)[:2]]
        runs = self.run(x.before, tails, FIRST_ROUNDS, self.money(), pace) if tails else ()
        return [y for tail, a in zip(tails, runs) if (y := self.like(x, x.before, tail, a))]

    def polish(self, key):
        self.keep(self.lean(self.done[key].on(key[2])))
        better = True
        while better:
            sizes, some = self.sizes(self.done[key].on(key[2]))
            self.tell("note", key, {"sizes": sizes})
            some = [z for y in some for z in self.sifted([y])]
            for y in some:
                self.tell("add", y, None)
            better = not self.late(POLISH_END) and any(key[2] in self.keep(y) for y in some)

    def after(self, x, pace, ways, life=None):
        rounds = life or x.many(LOOP_ROUNDS)
        going, more, part = (x.tail, FIRST_ROUNDS, slice(0, FIRST_ROUNDS)) if life else (later(self.s, x.tail, rounds), rounds, slice(rounds // 2, None))
        tries = [{**fair([*event, *shifted(self.s, refill, by)], shifted(self.s, going, by), more, "none", pace), "max_ins": int(min(self.money(), self.room(x) * more / FIRST_ROUNDS))} for event, refill, by in ways]
        a = self.e.ask({**fair(x.before, x.tail, rounds, "none", pace), "tries": tries}, self.money())

        def value(a):
            if a.get("odd") or not a.get("ok") or a.get("stopped"):
                return 0 if a.get("odd") else None
            ins, sent, waited = (a["loop"][k][part] for k in LOOP_TOTALS)
            return loop_rates(sum(ins), sum(sent), sum(waited), len(ins) * loop_span(self.s, x.tail), self.s.speed)[x.key[2]]
        def off(b):
            return sum(round(abs(v - w) / max(v, w, 1), 1) for v, w in zip(a["loop"]["meters"][0], b["loop"]["meters"][0])) if life else 0
        got = a and a.get("tries") or [{}] * len(ways)
        return value(a or {}), [(v, off(b) if v else 0, sum(s["sent"] for s in b.get("steps", ())[len(event):len(event) + len(refill)])) for (event, refill, _), b in zip(ways, got) for v in [value(b)]]

    def back(self, x, pace, ways, life=None):
        base, got = self.after(x, pace, ways, life)
        good = [(off, sent, way) for (value, off, sent), way in zip(got, ways) if base and value and value >= STEADY_SHARE * base and (sent or way[0])]
        return [(sent, way) for _, sent, way in sorted(good, key=lambda t: t[:2])]

    def least(self, x, pace, event):
        found = self.back(x, pace, [(event, self.inside(x.before), by) for by in self.shifts(x.before + x.tail, x.many(LOOP_ROUNDS))])
        for single in (False, True) if found and found[0][0] else ():
            _, part, by = found[0][1]
            part = [split(s, at)[1] for s in part for at in range(count(s))] if single and sum(map(count, part)) < LONG_LOOP_ROUNDS else part
            while len(part) > 1:
                less = self.back(x, pace, [(event, half, by) for half in (part[:len(part) // 2], part[len(part) // 2:])])
                if not less:
                    break
                found, part = less, less[0][1][1]
        return found[0] if found else (None, None)

    def average(self, x, row, way):
        n = x.many(LOOP_ROUNDS)
        a, = self.run(x.before, [wound(self.s, x.tail, n, *way, True)], cap=self.money(), life=row["pass_s"])
        outer = a and loop_left(a, 1)
        if not outer:
            return {}
        each = [min(row["ins"], outer[0] / n), row[self.s.sent], row["wait_s"] * MICROSECONDS_PER_SECOND]
        *rest, gone = [max(0, whole - n * v) for whole, v in zip(outer, each)]
        span = max((self.rare[c] for s in way[0] for c in names(s) & {*self.rare}), default=gone / MICROSECONDS_PER_SECOND)
        n = max(1, min(int((span - loop_seconds(*rest, 0, self.s.speed)) / loop_seconds(*each, self.s.speed)), row["lasts"] or math.inf))
        whole = [v + n * w for v, w in zip((*rest, 0), each)]
        return {"inner": {"rounds": n, "ins": round(each[0]), self.s.sent: round(each[1])}, "ins": round(whole[0]), self.s.sent: round(whole[1]), "span_s": round(span), **dict(zip(self.rates, loop_rates(*whole, loop_span(self.s, way[0]) + n * loop_span(self.s, x.tail), self.s.speed)))}

    def shake(self, key):
        x = self.done[key].on(key[2])
        row, name = x.rows[key[2]], self.rates[key[2]]
        events = [event for event in self.free if {"clock", *(t for t, apart in self.s.triggers.items() if apart)} & set(self.s.calls[event[0]["c"]]["trigger"])]
        base, values = self.after(x, row["pass_s"], [(event, [], {}) for event in events])
        breaks = []
        for event, (value, *_) in zip(events, values) if base else ():
            if value is not None and value < STEADY_SHARE * base:
                sent, way = self.least(x, row["pass_s"], event)
                breaks.append({"after": event[0]["c"], name: value, f"again_{self.s.sent}": sent, "average": self.average(x, row, way) if way else {}})
        if base:
            self.tell("note", key, {"breaks": breaks})

    def write(self, pause=0):
        if not self.out or time.time() < self.sums["written"] + pause:
            return
        self.sums["written"] = time.time()
        told = self.told(self.standing())
        rough = [{**self.rough(k, x), "unconfirmed": True} for k, x in self.waiting_ones().items() if k not in self.done and (k in told or not reached(k))] + self.open
        in_one_piece(self.out, json.dumps([{**row, "component": self.s.raw["component"], "seed": self.seed, **({"on": self.on} if self.on else {})} for row in self.results() + rough]))

    def rough(self, key, x):
        return {"list": self.rates[key[2]], "who": key[0], "call": key[1], **dict(zip(self.rates, x.values)), "rounds": LOOP_ROUNDS, **self.source(x), "program": looped(x.before, x.tail, LOOP_ROUNDS)}

    def told(self, found):
        best = collections.Counter()
        for key, value in found.items():
            best[key[:3]] = max(best[key[:3]], value * (not reached(key)))
        return {key for key, value in found.items() if not reached(key) or value > CLEARLY_MORE * best[key[:3]]}

    def waiting_ones(self):
        return {k: x for k, l in self.ranked().items() for x in [next((x for x in l if x.id not in self.failed and (*x.key[1:3], x.name) not in self.answered), None)] if x}

    def standing(self):
        found = {k: x.value for k, x in self.waiting_ones().items()}
        return {**found, **{k: max(x.rows[k[2]][self.rates[k[2]]], found.get(k, 0)) for k, x in self.done.items()}}

    def places(self):
        standing = self.standing()
        top = [max((v for k, v in standing.items() if k[2] == rate and not reached(k)), default=0) for rate in range(len(self.rates))]
        return lambda key, value: (key not in self.told({**standing, key: value}), value <= CLEARLY_MORE * top[key[2]]) if reached(key) else (False, False)

    def unconfirmed(self):
        self.journal.read()
        out, told = [], self.told(self.standing())
        for k, x in self.waiting_ones().items():
            have = self.done[k].rows[k[2]][self.rates[k[2]]] if k in self.done else 0
            if k in told and x.values[0] >= LEAST_RATE and x.value > CLEARLY_MORE * have:
                out.append({**self.rough(k, x), "unconfirmed": True})
        return out

    def results(self):
        rows = {key: x.rows[key[2]] for key, x in self.done.items()}
        told = self.told({key: row[self.rates[key[2]]] for key, row in rows.items()})
        rows = {key: row for key, row in rows.items() if key in told}
        often = lambda key: max((row[self.rates[key[2]]] for k, row in rows.items() if reached(k) == reached(key) and (k[0] in self.often or is_refused(key[0]) and k[0] == key[0].removesuffix(REFUSED)) and k[1:3] == key[1:3]), default=0)
        late = lambda row: any(row[p["name"]] > 0 for p in self.s.prices if p.get("assumed"))
        return [row for i, name in enumerate(self.rates) for key, row in sorted(rows.items(), key=lambda t: (reached(t[0]), is_refused(t[0][0]), not i and late(t[1]), -t[1][name])) if key[2] == i and (key[0] in self.often or row[name] > often(key))]

    def dense(self, origin, programs):
        for i, steps in enumerate(self.densest(programs)):
            self.soon(LAST_PRIORITY, (*origin, i), "known", ([], steps))
        for i, halves in enumerate(self.densest_behind(programs)):
            self.soon(LAST_PRIORITY, (*origin, 2 * DENSE_PROGRAMS + i), "known", halves)

    def densest_behind(self, programs):
        ways = {json.dumps(p): (p[:at], p[at:]) for p, _ in programs for at in [max((i for i, z in enumerate(p, 1) if outside(self.s, [z])), default=0)] if 0 < at < len(p)}

        def rate(halves):
            front, tail = halves
            a = self.e.ask({"steps": [*front, *tail], "digest": "none", "only": [*COST_FIELDS, "sent"]}, KNOWN_LOOP_CAP_FACTOR * self.cap)
            late = a["steps"][len(front):] if a and not a.get("stopped") and not a.get("odd") else ()
            sent = sum(s["sent"] for s in late)
            return sum(s["ins"] for s in late) / sent if sent else 0
        found = sorted(zip(self.e.map(rate, ways.values()), ways.values()), key=lambda t: -t[0]) if ways else ()
        return [halves for v, halves in found[:DENSE_PROGRAMS] if v]

    def densest(self, programs):
        def rate(steps):
            a = self.e.ask({"steps": steps, "digest": "none", "only": [*COST_FIELDS, "sent"]}, KNOWN_LOOP_CAP_FACTOR * self.cap)
            sent = a and sum(s["sent"] for s in a["steps"])
            return (sum(s["ins"] for s in a["steps"]) / sent, a["spent"]) if sent and not a.get("stopped") and not a.get("odd") else (0, 0)
        whole = list({json.dumps(p): [z for z in p if not names(z) & self.s.outside] for p, _ in programs}.values())
        out = []
        for (v, spent), p in sorted(zip(self.e.map(rate, whole), whole), key=lambda t: -t[0][0])[:DENSE_PROGRAMS]:
            part = self.cap / FIRST_ROUNDS / max(1, spent)
            out += [p] * bool(v) + [shrunk(p, part)] * bool(v and part < 1)
        return out

    def source(self, x):
        front = {"settings": outside(self.s, x.before), "setup_settings": times_called(x.before, self.s.outside)} if reached(x.key) else {}
        return {**{k: True for k, by in (("hand", x.key[3][0] in self.hand), ("saved", x.key[3][0] == self.first)) if by}, **front}

    def saved(self, origin, before, tail):
        _, cut = self.cut_off(lambda: self.judge(origin, before, [tail], cap=KNOWN_LOOP_CAP_FACTOR * self.cap))
        if not cut:
            self.tell("judged", json.dumps([*before, *tail]))
        self.soon(LAST_PRIORITY, origin, "known", (before, tail))

    def worth_a_turn(self, ahead, seconds, one=False):
        tried = lambda p: self.turn_s.get(json.dumps(p["steps"]), (0,))[0]
        for n in range(len(ahead), 0, -1):
            some = sorted(ahead, key=tried)[:n]
            each = max(LEAST_WAITING_S, seconds * max(1, self.width // len(CONFIRM_SEEDS)) / n)
            if take.worth_a_turn({"tried_s": tried(some[-1])}, min(each, seconds)) or one and n == 1:
                return [p for p in ahead if p in some], each
        return [], 0

    def had_turn(self, steps, seconds, ended):
        if round(seconds) >= self.turn_s.get(steps, (0,))[0]:
            self.turn_s[steps] = round(seconds), ended

    def confirmed(self, steps, at):
        before, tail = flat(steps[:at]), flat(steps[at:])
        runs, cut = self.cut_off(lambda: [self.run(before, [tail], cap=KNOWN_LOOP_CAP_FACTOR * self.cap, life=pace)[0] for pace in PASS_S])
        (found, late), good = self.cut_off(self.sifted, self.rated(before, tail, (self.first, 0), runs)), []
        for x in found:
            self.tell("add", x, None)
            good += self.keep(x)
        if good or not cut and not late:
            self.tell("judged", json.dumps(steps))
        return bool(good)

    def judge_all(self, forms, waker):
        def cut_off(t):
            if not self.budget.exhausted():
                self.judge((self.first + 1, t[0]), [], [finished(self.s, waker.with_makers(t[1]))])
            return self.budget.exhausted()
        forms = wake.unlike(forms)
        if left := sum(self.e.map(cut_off, enumerate(forms))):
            self.e.log(f"{left} of {len(forms)} groups were not judged to the end, their time was over")

    def groups(self, setups=1, balance=False):
        self.first = 0
        waker = wake.Waker(self.e, self.budget)
        emitted = []

        def found(path, forms):
            emitted.extend(forms)

        if self.s.finish:
            total = min(GROUPS_END * self.seconds, self._left(GROUPS_END))
            with self.budget.phase("groups", seconds=total, workers=self.width):
                inner = (1 - MIX_JUDGE_SHARE) * total
                with self.budget.phase("", seconds=inner):
                    p = parts.Parts(self.e, self.budget, waker)
                    p.balancing(found, self.seed) if balance else p.groups(self.cap / (2 * FIRST_ROUNDS), min(GROUPS_TIME_SHARE * self.seconds, inner), found, self.seed, setups)
                with self.budget.phase("", seconds=(self.budget.clock() - self.start) * MIX_JUDGE_SHARE / (1 - MIX_JUDGE_SHARE)):
                    self.judge_all(emitted, waker)
        else:
            self.e.log("groups: no call ends a program here, nothing was tried")
        now = self.budget.clock()
        self.seconds = max(0.0, min(self.seconds - (now - self.start), (now - self.start) * (1 if balance else 1 / GROUPS_END - 1)))
        self.start = now
        if balance:
            self.balanced = True
            self.seconds /= 1 - SEARCH_END
            self.start -= SEARCH_END * self.seconds
        if self.pool:
            return self.search_on()
        self.write()
        return self.results()

    def mix(self, programs, waker, woken=()):
        emitted = []
        def found(path, forms):
            emitted.extend(forms)
        total = min(MIX_TIME_SHARE * self.seconds, self._left(MIX_END))
        with self.budget.phase("mix", seconds=total, workers=self.width):
            with self.budget.phase("", seconds=(1 - MIX_JUDGE_SHARE) * total):
                parts.Parts(self.e, self.budget, waker).search([flat(p) for p in programs], self.cap / (2 * FIRST_ROUNDS), found, woken=woken)
            self.judge_all(emitted, waker)

    def search(self, programs, loops=(), inner=(), hand=(), saved=((), ()), others=(), woken=(), waiting=(), ahead=(), only=False):
        self.waiting = {steps: [{**{k: v for k, v in d.items() if k != "n"}, "unconfirmed": True} for d in waiting if json.dumps(d["program"]["steps"]) == steps] for steps in dict.fromkeys(json.dumps(p["steps"]) for p in saved[1])}
        self.hand, self.first = set(hand), len(programs) + len(loops) + 1
        self.turn_s = {steps: max(((d.get("tried_s", 0), d.get("ended_s")) for d in l), key=lambda t: t[0]) for steps, l in self.waiting.items() if any("tried_s" in d for d in l)}
        time_for_it = self._left(1 if only else WAITING_TIME_SHARE)
        ahead, each = self.worth_a_turn(ahead, time_for_it, only)
        if ahead:
            def confirm(p):
                with self.budget.phase("waiting", seconds=each):
                    given, self.lacked_time = self.budget.remaining_s(), False
                    good = self.confirmed(p["steps"], p["loop"]["from"])
                    self.tell("had_turn", json.dumps(p["steps"]), given, 0 if self.lacked_time or self.budget.exhausted() else math.ceil(given - self.budget.remaining_s()))
                    return good
            with self.budget.phase("waiting", seconds=time_for_it):
                good = self.e.map(confirm, ahead, len(CONFIRM_SEEDS))
            self.journal.read()
            self.e.log(f"{sum(good)} of {len(good)} loops that waited were confirmed")
        if only:
            return self.ended()
        fronts = lambda p: (False, True) if outside(self.s, p[0]) else (False,)
        self.todo = [(10 * share, (origin, share), "unfold", self.journal.put((p, share, *[True] * front))) for origin, p in enumerate(programs) for share in UNFOLD_CAP_SHARES for front in fronts(p)]
        for i, p in enumerate(loops):
            used, at = set().union(*map(names, p["steps"])), p["loop"]["from"]
            halves = p["steps"][:at], p["steps"][at:]
            own = used <= set(self.s.calls)
            job = halves if own else (*halves, next(s for s in inner if used <= set(s.calls)))
            self.todo.append((0, (len(programs) + i, 0), "known" if own else "carry", self.journal.put(job)))
        self.todo.append((LAST_PRIORITY, (len(programs) + len(loops), 0), "dense", self.journal.put((programs,))))
        for p in saved[1]:
            at = p["loop"]["from"]
            self.todo.append((-1, (self.first, 0), "saved", self.journal.put((p["steps"][:at], p["steps"][at:]))))
        self.todo += [(LAST_PRIORITY - 1, (self.first, 0), "unfold", self.journal.put((p, share, *[True] * front))) for p in saved[0] for share in UNFOLD_CAP_SHARES for front in fronts(p)]
        all_progs = [*(p for p, _ in programs), *(p["steps"] for p in loops), *(p for p, _ in saved[0]), *(p["steps"] for p in saved[1]), *others]
        covered = {caller(target) for _, target in programs}
        awake = {caller(target) for p, target in programs if sum(z.get("c") not in self.s.build for z in flat(p)) == 1}
        waker = wake.Waker(self.e, self.budget)
        fresh_woken = []
        if self.s.finish or not (programs or woken):
            with self.budget.phase("wake", seconds=min(WAKE_TIME_SHARE * self.seconds, self._left(MIX_END))):
                fresh_woken = waker.run([flat(p) for p in all_progs], known=woken, covered=covered, awake=awake)
        all_woken = [*woken, *fresh_woken]
        for i, w in enumerate(fresh_woken):
            steps = finished(self.s, w["program"]["steps"])
            target = self.s.finish[0]["c"] if self.s.finish else w["call"]
            for share in UNFOLD_CAP_SHARES:
                self.todo.append((10 * share, (self.first + 2 + i, share), "unfold", self.journal.put(((steps, target), share))))
        self.todo, self.rest = [job for job in self.todo if job[0] < LAST_PRIORITY], [job for job in self.todo if job[0] >= LAST_PRIORITY]
        heapq.heapify(self.todo)
        heapq.heapify(self.rest)
        if self.s.finish:
            self.mix(all_progs, waker, woken=all_woken)
        return self.search_on()

    def search_on(self):
        if self._left(SEARCH_END):
            with self.budget.phase("search", seconds=self._left(SEARCH_END)):
                self.e.map(self.work, range(self.e.jobs))
        place = self.places()
        kept = [sorted(((i > 0, place(k, x.value), x.setup + FIRST_ROUNDS * x.each, x) for k, l in self.ranked().items() if k[2] == rate for i, x in enumerate(l) if (not rate or INSTRUCTIONS_PER_SECOND > CLEARLY_MORE * x.value) and not place(k, x.value)[0]), key=lambda t: t[:3]) for rate in range(len(self.rates))]
        self.most = INSTRUCTIONS_PER_SECOND * (PROVE_END - GROW_END) * self.seconds / 2 / (2 * LOOP_ROUNDS)
        if some := list({json.dumps(x.steps): x for *_, x in reversed([*itertools.chain(*kept)])}.values())[::-1]:
            with self.closing("grow", GROW_END):
                self.e.map(self.grow, some)
        queue, seen, place = [], set(), self.places()
        for key, found in self.ranked().items():
            near = sorted(found, key=lambda x: (x.later, *((0, x.weight) if x.value >= EQUAL_RATE_SHARE * found[0].value else (1, -x.value))))
            queue += [((held, i, late), key[2], -x.value, x) for i, x in enumerate(near) for held, late in [place(key, x.value)]]
        orders = sorted(queue, key=lambda t: t[:3]), sorted(queue, key=lambda t: (t[0], t[3].setup + t[3].long * t[3].each))
        queue = [x for both in zip(*orders) for *_, x in both if (text := json.dumps([x.before, x.tail, self.listed(x.key)[3:]])) not in seen and not seen.add(text)]
        ends = []
        if queue:
            with self.closing("prove", 1 if self.balanced else PROVE_END):
                ends = [(x, lives) for x, (_, lives) in zip(queue, self.e.map(self.tested, queue, self.width if self.balanced else len(CONFIRM_SEEDS))) if lives]
        if ends:
            with self.closing("restart", RESTART_END):
                self.e.map(lambda t: self.restarted(*t), ends, len(CONFIRM_SEEDS))
        self.lost = [f"{r['who']} {r['call']} {r[self.rates[0]]:,.0f}" for r in self.unconfirmed() if r["list"] == self.rates[0]]
        if self.done:
            order = self.in_order(lambda key: self.done[key].on(key[2]).value)
            with self.closing("polish", POLISH_END):
                self.e.map(self.polish, in_turns(order, lambda key: key[2]))
            with self.closing("shake", SHAKE_END):
                place = self.places()
                self.e.map(self.shake, sorted((key for key, x in self.done.items() if not place(key, x.on(key[2]).value)[0]), key=reached))
            if self.timed:
                with self.budget.phase("measure", seconds=self._left(1)):
                    best = sorted(self.in_order(lambda key: self.done[key].rows[key[2]][self.rates[key[2]]]), key=lambda key: key[2])
                    for key, m in zip(best, measure.measured(self.e, [(key[1], self.done[key].rows[key[2]]["program"], self.money()) for key in best], math.inf)):
                        heap.highest([m])
                        self.tell("note", key, {"measured": m} if m else {})
        return self.ended()

    def in_order(self, value):
        self.journal.read()
        place = self.places()
        places = {key: place(key, value(key)) for key in self.done}
        return sorted((key for key, (held, _) in places.items() if not held), key=lambda key: (places[key][1], -value(key)))

    def ended(self):
        tried = lambda d: {k: v for k, v in zip(("tried_s", "ended_s"), self.turn_s[steps]) if v is not None} if (steps := json.dumps(d["program"]["steps"])) in self.turn_s else {}
        self.open, self.pool = [{**d, **tried(d)} for d in [*self.unconfirmed(), *(d for l in self.waiting.values() for d in l)]], {}
        self.write()
        self.look_at_heap()
        return self.results()

    def look_at_heap(self):
        text, begun = lambda row: json.dumps(row["program"]["steps"]), time.time()
        before, rows = {text(row): row for row in self.confirmed_before if "heap_rise" in row}, collections.defaultdict(list)
        for row in (row for row in self.results() if "heap_rise" in row):
            rows[text(row)].append(row)
            row.update({k: before[text(row)][k] for k in heap.RESULTS if k in before.get(text(row), {})})
        if not before and not rows:
            return
        time_for_it = min(self._left(1), (1 / SHAKE_END - 1) * (self.budget.clock() - self.start))
        with self.budget.phase("", seconds=time_for_it):
            self.most_money = self.money()
        spent, self.most_heap, found = self.e.spent, int(max(heap.LEAST_LOOK_HEAP, self.e.sums["heap"])), {}
        value = lambda row: -max(row["heap_rise"], row.get("heap_own", 0), row.get("heap_open", 0)) / min(self.price(row, heap.first_rounds(row)), self.most_money)
        fits = lambda row: heap.fits(row, self.most_heap, self.most_money)
        light = lambda l: sorted((row for row in l if heap.unseen(row) and fits(row)), key=value)
        some = [*light(before.values()), *light(l[0] for k, l in rows.items() if k not in before or not heap.unseen(before[k]))]
        long = lambda: sorted((row for row in {**before, **{k: l[0] for k, l in rows.items()}}.values() if heap.looks_on(row) and fits(row)), key=value)
        flat = lambda: sorted((row for row in {**before, **{k: l[0] for k, l in rows.items()}}.values() if heap.still(row) and fits(row)), key=lambda row: row["ins"])
        if not some and not long() and not flat():
            return

        def look(f, some):
            one = lambda row: heap.listened(self.e, lambda: f(row), {"heap_rounds": row.get("heap_rounds", 0), "heap_done": 1, "heap_long": 0})
            for k, x in [(text(row), x) for row, x in zip(some, self.e.map(one, some)) if x]:
                found[k] = {**found.get(k, {}), **x}
                for row in (*rows.get(k, ()), *([before[k]] if k in before else [])):
                    row.update(x)
        with self.budget.phase("held", seconds=time_for_it):
            look(self.kept_by_the_component, some)
            again = long()
            look(self.kept_for_long, again)
            look(lambda row: {"heap_lacks_time": 1} if heap.looks_on(row) and not heap.short(found.get(text(row), {})) else None, [row for row in again if heap.rounds_seen(row) < heap.LONG_ROUNDS])
            quiet = flat()
            look(self.kept_for_long, quiet)
        self.looked_at = [before[k] for k in found if k in before and k not in rows]
        self.e.log(f"{len(some)} confirmed loops whose heap rose: {sum('heap_rounds' in row for row in some)} ran again to see who made what stays, {sum(heap.unseen(row) and not heap.short(found.get(text(row), {})) for row in some)} had no turn or not all of it and come first next time; {sum(heap.rounds_seen(row) >= heap.LONG_ROUNDS for row in again)} of {len(again)} that grow or aren't decided ran for {heap.LONG_ROUNDS:,} rounds or more, and so did {sum('heap_rounds' in row for row in quiet)} of {len(quiet)} whose heap did not rise; spent {self.e.spent - spent:.3g} in {time.time() - begun:.1f} s")
        for k, lack in (("heap_short_of", f"heap for what stands in front of them, or for one round, than the {self.most_heap:,} bytes of this job"), ("heap_short_of_ins", "instructions for what stands in front of them, or for one round, than a look had here")):
            if n := sum(k in heap.short(x) for x in found.values()):
                self.e.log(f"{n} of these loops need more {lack}")
        self.write()
        if self.out:
            in_one_piece(Path(f"{self.out}.heap"), json.dumps({"seconds": round(time.time() - begun, 1), "found": found}))

    @staticmethod
    def price(row, rounds, size=1):
        return max(1, COST_GUESS_MARGIN * size * rounds * row["ins"])

    def look(self, row, rounds, size=1):
        at = row["program"]["loop"]["from"]
        before, tail = row["program"]["steps"][:at], row["program"]["steps"][at:]
        money = self.money()
        if self.price(row, rounds, size) > money or not heap.fits(row, self.most_heap, money):
            return None
        tail = tail if size == 1 else [{"n": size, "s": rounds_in_one(tail, size)}] if size > 1 else shrunk(tail, size)
        a, cut = self.cut_off(lambda: self.e.ask({**fair(before, tail, rounds, life=row.get("pass_s")), "only": heap.LOOK_FIELDS, "max_heap": self.most_heap}, money, exe="worker_full"))
        seen = max(0, len(a["loop"]["ins"]) - bool(a.get("stopped"))) if a else 0
        if a and a.get("heap_limit") and not seen:
            return {"heap_rounds": 0, "heap_short_of": self.most_heap}
        if a and a.get("stopped") and not seen and (a["spent"] >= money or a.get("full")):
            return {"heap_rounds": 0, "heap_short_of_ins": money} if a["spent"] >= money else None
        return heap.listened(self.e, lambda: heap.look(a["loop"], seen, self.s, heap.real_size(a["loop"], row.get(self.s.sent), size)), {"heap_rounds": 0}) if a else None if cut else {"heap_rounds": 0}

    def other_size(self, row, sizes):
        for size, rounds in sizes:
            if found := self.look(row, rounds, size):
                now = heap.after(row, found, size)
                if found["heap_rounds"] < rounds or size < 1 and "heap_other" not in now:
                    return {"heap_done": 1}
                return {"heap_done": 1, **({"heap_second": (1 if now.get("heap_by_round") else size) * rounds} if size > 1 else {"heap_quarter": 1}), **now}
        return {}

    def kept_by_the_component(self, row):
        known, wanted = {k: row[k] for k in heap.RESULTS if k in row}, heap.first_rounds(row)
        if known.get("heap_rounds", 0) < wanted:
            rounds, before = wanted, known.get("heap_rounds", 0)
            if self.price(row, rounds) > self.most_money:
                rounds = min(wanted, int(self.money() / self.price(row, 1)))
                if rounds < max(FIRST_ROUNDS, heap.WORTH_ANOTHER_LOOK * before):
                    return None
            found = self.look(row, rounds)
            if found and heap.short(found):
                return heap.short(found)
            if not found or rounds < wanted and found["heap_rounds"] <= max(2, before):
                return None
            if rounds < wanted:
                return found
            known = {"heap_rounds": found["heap_rounds"], **(heap.after(row, found) if found["heap_rounds"] >= rounds else found)}
        if known["heap_rounds"] < wanted or not heap.goes_on(known):
            return {**known, "heap_done": 1}
        tail = row["program"]["steps"][row["program"]["loop"]["from"]:]
        sizes = (4, max(heap.ROUNDS, math.ceil(wanted / 4))), *[(1 / 4, wanted)] * (shrunk(tail, 1 / 4) != tail)
        return {**known, **self.other_size({**row, **known}, sizes)}

    def kept_for_long(self, row):
        fit = int(self.money() / self.price(row, 1))
        rounds = next((n for n in heap.wanted_rounds(row) if n <= fit), fit)
        if rounds < heap.LONG_ROUNDS and (heap.still(row) or rounds < max(FIRST_ROUNDS, heap.WORTH_ANOTHER_LOOK * heap.rounds_seen(row))):
            return None
        found = self.look(row, rounds)
        if not found or heap.short(found):
            return found and heap.short(found)
        out = {"heap_long": found["heap_rounds"], "heap_lacks_time": int(rounds < heap.LONG_ROUNDS), **({} if "heap_rounds" in row else {"heap_rounds": found["heap_rounds"], "heap_done": 1}), **heap.after(row, found)}
        both = {**row, **out}
        return {**out, **(self.other_size(both, [(4, max(heap.ROUNDS, math.ceil(rounds / 4)))]) if heap.goes_on(both) and not both.get("heap_other") else {})}


def in_one_piece(path, text):
    part = Path(f"{path}.{os.getpid()}.part")
    part.write_text(text)
    part.replace(path)


def given(files, schema, least):
    found = {(json.dumps(r["program"]["steps"]), caller(r["target"][5:])): r["target"][5:] for f in files if isinstance(f, dict) for r in [*f.get("results", ()), *f.get("variants", ())] if r["claim"] >= least and caller(r["target"][5:]) not in schema.outside}
    for f in files:
        if isinstance(f, dict):
            for r in f.get("woken", ()):
                steps = (r.get("program") or {}).get("steps")
                if steps and r.get("call") in schema.calls and r["call"] not in schema.outside:
                    target = schema.finish[0]["c"] if schema.finish else r["call"]
                    found.setdefault((json.dumps(finished(schema, steps)), target), target)
    searched = {json.dumps(r["program"]["steps"]) for f in files if isinstance(f, dict) and "seed" in f for r in [*f.get("results", ()), *f.get("variants", ())]}
    searched |= {json.dumps(finished(schema, r["program"]["steps"])) for f in files if isinstance(f, dict) and "seed" in f for r in f.get("woken", ()) if (r.get("program") or {}).get("steps")}
    rows, loops, marks = sorted((r for f in files if isinstance(f, list) for r in f), key=lambda r: -r[schema.rates[0]]), {}, {}
    for r in rows:
        k = json.dumps(r["program"]["steps"])
        loops[k], marks[k] = r["program"], marks.get(k, True) and r.get("hand", False)
    hand = [i for i, by in enumerate([*(steps not in searched for steps, _ in found), *marks.values()]) if by]
    return [(json.loads(steps), target) for (steps, _), target in found.items()], list(loops.values()), hand


def ahead_of_all(known, saved):
    best, out, fits = collections.Counter(), {}, {json.dumps(p["steps"]) for p in saved}
    for d in known:
        if take.steady(d):
            best |= collections.Counter({take.kind_of_loop(d): d["cost"]})
    for d in sorted((d for d in known if d["what"] == "open"), key=lambda d: (d.get("tried_s", 0), -d["cost"])):
        key = take.kind_of_loop(d)
        if d["cost"] > CLEARLY_MORE * best[key] and json.dumps(d["program"]["steps"]) in fits:
            out.setdefault(key, (key[-1], d["list"] == "per_second", -d["cost"] / max(LEAST_RATE, best[key]), d["program"]))
    return list({json.dumps(p["steps"]): p for *_, p in sorted(out.values(), key=lambda t: t[:3])}.values())


def given_woken(files, schema):
    out = []
    for f in files:
        if isinstance(f, dict):
            for r in f.get("woken", ()):
                steps = (r.get("program") or {}).get("steps")
                if steps and r.get("call") in schema.calls and r["call"] not in schema.outside and set().union(*map(names, steps)) <= set(schema.calls):
                    out.append(r)
    return out


def remembered(schema, saved, rows, given):
    known = {json.dumps(p["steps"]) for p in given}
    programs = [d["program"] for d in saved] + [r["program"] for r in rows if "share" in r or r.get("unconfirmed")]
    fits = [p for p in programs if set().union(*map(names, p["steps"])) <= set(schema.calls) and not (p.get("loop") and outside(schema, p["steps"][p["loop"]["from"]:]))]
    loops = {json.dumps(p["steps"]): p for p in fits if p.get("loop") and p["loop"]["to"] == len(p["steps"]) - 1}
    alone = [(d["program"]["steps"], max(d["costs"], key=d["costs"].get)) for d in saved if d["program"] in fits and not d["program"].get("loop")]
    return [t for t in alone if caller(t[1]) in set(schema.calls) - schema.outside], [p for k, p in loops.items() if k not in known]


def front_told(o, schema):
    chosen = [n for n in o.get("settings", ()) if n in schema.settings or n not in schema.outside]
    made = [f"{times_called(o['program']['steps'][:o['program']['loop']['from']], {n}):,} {n}" for n in o.get("settings", ()) if n not in chosen]
    return ["with the setting " + ", ".join(chosen)] * bool(chosen) + [f"after {', '.join(made)}, which nobody outside can bring about"] * bool(made)


def print_loops(out, schema, looked_at=()):
    sent, one, beside = schema.sent, schema.one, [p["name"] for p in schema.prices]
    slow = [take.TIME_COLUMN + rate for rate in schema.rates]
    titles = [(name, False, title) for name, title in zip(schema.rates, (f"most work per {one}", "most work per second"))]
    for name, apart, title in [*titles, *((name, True, f"{title}, after calls that nobody outside can bring about") for name, _, title in titles if any(o["list"] == name and "settings" in o for o in out))]:
        print(title)
        for o in (o for o in out if o["list"] == name and ("settings" in o) == apart):
            more = front_told(o, schema) + ["from a program written by hand"] * o.get("hand", False) + ["from a saved loop or program"] * o.get("saved", False)
            more += [f"estimated time {o[slow[0]]:,.0f} per {one} {o[slow[1]] / take.ESTIMATE_PER_SECOND:.3%} busy" + (f", in the middle {m[slow[0]]:,.0f} and {m[slow[1]] / take.ESTIMATE_PER_SECOND:.3%}" if m else "") for m in [take.timed({**o, **{k: o[k + MIDDLE] for k in LOOP_TIMES}}) if "l2" + MIDDLE in o else None]] if slow[0] in o else []
            more += [f"with {t['what']} for {', '.join(f'{t[p]:g} {p}' for p in beside if p in t)} {t[schema.rates[0]]:,.0f} per {one}, {t['per_second'] / INSTRUCTIONS_PER_SECOND:.1%} busy" for t in [o.get("turns")] if t]
            more += [f"mean of {o['lasts']:,} rounds with the setup, not at its end"] if o["lasts"] else []
            more += [f"{i['rounds']:,} inner rounds of {i['ins']:,} for {i[sent]:,} {sent}, and {o[sent] - i['rounds'] * i[sent]:,} {sent} between them" for i in [o.get("inner")] if i]
            for b in o.get("breaks") or ():
                m = b["average"]
                more += [f"{b[name]:,.0f} after {b['after']}, " + ("stays there" if b[f"again_{sent}"] is None else f"{b[f'again_{sent}']:,} {sent} bring it back")]
                more += [f"{m['inner']['rounds']:,} rounds and one {b['after']} every {m['span_s']:,} s: {m[schema.rates[0]]:,.0f} per {one} {m['per_second'] / INSTRUCTIONS_PER_SECOND:.3%} busy on average, {m[sent]:,} {sent}"] if m else []
            more += [f"size {z['size']} doubled x{z['double']}" for z in o.get("sizes", ()) if z["double"]]
            paid = [" ".join(f"{o[k + p]:>9,} {p}" for p in (sent, *beside) if k + p in o) for k in ("", "setup_")]
            paid[1] += "".join(f" {o[k]:>9,} calls by nobody outside" for k in ["setup_settings"] if k in o)
            print(f"  {o['who']:6} {o['call']:28} {o[schema.rates[0]]:>10,.0f} per {one} {o['per_second'] / INSTRUCTIONS_PER_SECOND:>8.3%} busy {o['ins']:>14,} per round {paid[0]} {o['wait_s']:>6} s wait {paid[1]} setup  " + "; ".join(more))
            if "measured" in o:
                print(f"         a round takes {measure.told(o['measured'])}")
    print(*measure.loaded([o.get("measured") for o in out]), *heap.told(lambda: heap.peaks_told(heap.largest(heap.peak_of_loop(o, sent) for o in out if "heap_peak" in o), sent)), *heap.told(lambda: heap.loops_told([*out, *looked_at], sent)), sep="\n")


def main():
    ap = argparse.ArgumentParser(prog="loops")
    ap.add_argument("component", help="name of the adapter")
    ap.add_argument("results", nargs="+", help="files that find.py or loops.py wrote, or a memory of rounds.py (.jsonl)")
    ap.add_argument("--adapter", help="folder of a worker that is built already")
    ap.add_argument("--from-cost", type=float, default=1e5, help="leave out results below this cost")
    ap.add_argument("--cap", type=float, default=4e10, help="instructions that one try may normally cost")
    ap.add_argument("--seconds", type=float, default=780, help="time for the whole run")
    ap.add_argument("--budget", type=float, help=f"instructions for the whole run, all processes together, with {REQUEST_COST:.0e} for each request; --seconds is then only the most time that it may take")
    ap.add_argument("--jobs", type=int, default=os.cpu_count() or 1, help="processes")
    ap.add_argument("--out", help="file for the results; a further run with the same file goes on from it")
    ap.add_argument("--forget", action="store_true", help="leave out saved programs and what the file of --out has")
    ap.add_argument("--untimed", action="store_true", help="instructions only, for development")
    ap.add_argument("--groups", action="store_true", help="only look for repeated groups around expensive calls, nothing given is used")
    ap.add_argument("--setups", type=int, default=1, choices=(1, 2), help="calls in a setup of --groups; with 2 only calls that get no place behind a single one are looked at")
    ap.add_argument("--balance", action="store_true", help="with --groups: put together groups that leave a level as it was, by how much each call moves it")
    ap.add_argument("--seed", type=int, default=0, help="what is drawn at random")
    ap.add_argument("--confirm", action="store_true", help="only confirm loops that are more expensive than the confirmed ones and were left open")
    ap.add_argument("--given", type=float, default=GIVEN_TIME_SHARE, help="share of the time for the programs that are given, while there is anything else to do")
    a = ap.parse_args()
    e = Engine(Path(a.adapter) if a.adapter else place("out") / a.component, UNLIMITED_BUDGET, a.jobs)
    inner = [Schema(json.loads(f.read_text())) for f in sorted(e.folder.parent.glob("*/schema.json"))]
    finds, known = take.read_memory_inputs(f for f in a.results if f.endswith(".jsonl"))
    all_files = [finds, *(json.loads(Path(f).read_text()) for f in a.results if not f.endswith(".jsonl"))]
    programs, loops, hand = given(all_files, e.schema, a.from_cost)
    woken = given_woken(all_files, e.schema)
    before = json.loads(Path(a.out).read_text()) if a.out and Path(a.out).exists() and not a.forget else []
    saved = remembered(e.schema, [*(() if a.forget else (d for _, d in replay.load([a.component]))), *known], before, loops)
    try:
        e.check_seeds()
        l = Loops(e, a.cap, a.seconds, a.out, a.seed, a.given, not a.untimed, a.budget)
        l.on = e.on
        l.confirmed_before = [] if a.groups else [d for d in [*before, *known] if "share" in d or d.get("what") == "loop" and take.steady(d) and not d.get("old")]
        out = l.groups(a.setups, a.balance) if a.groups else l.search(programs, loops, inner, hand, saved, [] if a.forget else [d["program"]["steps"] for _, d in replay.load([]) if d["component"] != a.component], woken=woken, waiting=[d for d in known if d["what"] == "open"], ahead=ahead_of_all(known, saved[1]), only=a.confirm)
    finally:
        e.close()
    print(f"{len(programs)} programs, {len(loops)} known loops, {len(saved[0])} saved programs, {len(saved[1])} saved loops, {l.sums['tried']:.0f} loops, {l.sums['steady']:.0f} steady, seed {l.seed}, {time.time() - l.begun:.0f}s, spent {e.spent:.3g}")
    print("time of the processes in the search: " + ", ".join(f"{k} {l.budget.proc_s(k):.0f}s" for k in TIMED_WORK) + (f"; the jobs from the results ended after {l.sums['second']:.0f}s" if l.sums["second"] else f"; {len(l.todo)} JOBS FROM THE RESULTS WERE LEFT OVER, they had {l.sums['given']:.0f}s"))
    print(l.budget.summary())
    print(e.told())
    if l.lost:
        print(f"found but not confirmed in time, per {e.schema.one} (the next run with this file starts from them): " + ", ".join(l.lost))
    print_loops(out, e.schema, l.looked_at)


if __name__ == "__main__":
    main()
