from __future__ import annotations

import argparse
import collections
import copy
import functools
import itertools
import json
import math
import os
import pickle
import random
import sys
import time
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))

import between
import fill
import heap
import measure
import pairs
import places
import replay
import shapes
import take
import waiting
from change import Changes, view
from combine import Combine
from engine import (
    CAP_MARGIN, CAUSE_COST, CLEARLY_MORE, CONFIRM_SEEDS, COST_FIELDS, COST_GUESS_MARGIN, COST_MARGIN, DEFAULT_BUDGET, HIGH_LEVEL_SHARE,
    LARGEST_BATCH_DIVISOR, LARGEST_RUN_DIVISOR, LEAST_FIND_COST, LEAST_TIME_LEAD, LOOSE_CAP_MARGIN, NEGLIGIBLE_COST, ODD_COST_WEIGHT, OUTSIDE, PART_SEPARATOR,
    SHARED_SLOTS, SLIGHTLY_MORE, STATE_SLACK, TRY_SLACK, USUAL_COST, Budget, Engine, Find, Schema, Shared, by_time, caller, causes,
    is_plain_list, least_time, most_expensive, named, refused, shown, target_name, untimed, weighed, whole,
)
from project import place
from recipes import Recipes
from steps import at_step, behind, bounds, by_operator, copied_all, count, finished, is_object, last_call, names, objects, rename_objects, until, without
from transfer import CARRY_ALONE_SHARE, CARRY_SHARE, carry_values, known_costs, states as carried_states

REPEATING_WAYS = ("each", "group", "many")
SEARCH_PHASES = "begin", "alone", "changes", "levels", "combine"
# when money for confirming was taken out of this share, one expensive call was found in 11 of 18 runs, without that in 22 of 22
SEARCH_SHARE = 0.9
CHANGE_SHARE, BEGIN_SHARE, EXPLORE_SHARE, PAIRS_SHARE, PLAIN_SHARE, SETTING_SHARE = 0.11, 0.04, 0.04, 0.2, 0.15, 0.1
COMBINE_SHARE, CLOSING_SHARE, CONFIRM_SHARE, LATE_SHARE, SLOWEST_SHARE, BEHIND_SHARE = 0.13, 0.2, 0.1, 0.05, 0.1, 0.05
PLACES_TIME_SHARE = 0.5  # of the time until then: calls with millions of parts took up to 2.7 times as long, nearly all others less than half
REPAIR_SHARE, SHORTEN_SHARE, LONGER_SHARE, LONGER_FINDS, LABEL_SHARE, BESIDE_SHARE = 0.04, 0.03, 0.06, 3, 0.2, 0.1
# chosen: a third goes on, and as all levels get the same money each survivor has three times more
SURVIVORS_PER_LEVEL = 81, 27, 9, 3
TRIES_PER_SURVIVOR, PIECES_PER_PROCESS, ASIDE_SHARE = 16, 4, 0.5
INSTANCES_PER_PROGRAM, COPIES_PER_STATE, FIRST_COPIES = 24, 16, 4
USUAL_CALL_COST, LATEST_SAMPLES, NEW_OBJECT_GAP = 5e3, 60, 100
BUILD_SHARE, FULL_STATE_DIVISORS, HEAVY_STATE_SHARE = 0.02, (64, 32), 0.5
SINGLE_TRY_DIVISOR, LEAST_CHARGE_DIVISOR = 50, 10
CUT_RUN_FACTOR, RETRY_CAP_FACTOR, PROOF_FACTOR = 10, 4, 2.7
PROMISING_SHARE, HOLDING_SHARE, KEPT_COST_SHARE, SAME_COST_SHARE = 0.5, 0.8, 0.97, 0.99
NO_COST, NO_FIND = {"max": 0}, Find(0, 0, None)


def fair(a):
    return whole(a) if a and not a.get("odd") else None


def orders(l):
    return [sorted(l, key=lambda root: -l[root][k]) for k in (0, 1)]


def ranked(l, width, by=None):
    rows = zip(*(by or orders(l)))
    return {root: l[root] for root in list(dict.fromkeys(root for row in rows for root in row))[:width]}


Plan = collections.namedtuple("Plan", "order front back", defaults=("", ""))
Entry = collections.namedtuple("Entry", "value ratio item spent cut")
SurvivorJob = collections.namedtuple("SurvivorJob", "call root entry money price tag")


def as_plan(way):
    return way if isinstance(way, Plan) else Plan(way)


def front(way):
    p = as_plan(way)
    return json.loads(p.front) if p.front else []


def back(way):
    p = as_plan(way)
    return json.loads(p.back) if p.back else ([], {})


def bare(way, first=""):
    p = as_plan(way)
    return Plan(p.order, first, p.back)


def exceptions(schema, steps, sizes):
    def plain(a, v):
        if not isinstance(v, dict):
            return v
        return [NEW_OBJECT_GAP + j if is_object(a) else v["b"] + j * v.get("e", 0) for j in range(min(v.get("n", 1), 2))]

    steps = [{"c": z["c"], "a": {a["name"]: plain(a, z["a"].get(a["name"], [] if a["kind"] == "list" else bounds(a)[0])) for a in schema.calls[z["c"]]["args"]}} for z in steps]
    own, out, where = objects(schema, steps), [], {}
    new = [(k, x) for k, x in own if schema.top[k] - sizes.get(k, (0,))[0] > NEW_OBJECT_GAP and x in (max((y for j, y in own if j == k and y < NEW_OBJECT_GAP), default=NEW_OBJECT_GAP), NEW_OBJECT_GAP, NEW_OBJECT_GAP + 1)]
    for i, z in enumerate(steps):
        for a in schema.calls[z["c"]]["args"]:
            old, few = z["a"][a["name"]], a.get("options")
            for v in [] if is_object(a) or a["kind"] == "list" and not few else range(len(few)) if few else sorted(set(bounds(a))):
                v = [v] if a["kind"] == "list" else v
                if v != (old[:1] if a["kind"] == "list" else old):
                    shift = 2 * NEW_OBJECT_GAP * (len(out) + 1)
                    made = rename_objects(schema, steps, lambda k, x: shift + x)
                    made[i]["a"][a["name"]] = v
                    out += made
                    where |= {(k, shift + x): ("new", 0, 0) if (k, x) in new else ("old", len(out) / max(1, sizes.get(k, (0,))[0]), 0) for k, x in own}
    return out, where


def size(recipes):
    return sum(map(len, recipes.values()))


class Instance:
    def __init__(self, steps, r, schema, bulk=0.35, front=((), {}), weight=None):
        self.schema, self.size, self.nest, self.weight = schema, [1, 1], None, weight or {}
        front, self.where = front[0], dict(front[1])
        for q in objects(schema, steps):
            if q not in self.where:
                self.place(q, r, bulk)
        self.led = bool(front)
        self.cut = len(front) or r.choice([0, 0, r.randrange(len(steps)), len(steps) - 1])
        self.size = [self.many(r) for _ in self.size]
        wide = r.random() < 0.5
        self.steps = [{**s, "wide": False, "own": None} for s in front] + [{**s, "wide": wide, "own": self.own(s, r, bulk)} for s in steps]

    def many(self, r):
        return r.choice(self.schema.tops) if self.schema.tops and r.random() < 0.15 else int(4 ** r.uniform(1, 7))

    def own(self, s, r, bulk):
        return r.randrange(len(self.size)) if not self.schema.objects[s["c"]] and r.random() < bulk else None

    def place(self, q, r, bulk=0.35):
        x = r.random()
        o = r.choice([0, 0, 1, 1, r.random()])
        if x < 0.4:
            self.where[q] = ("old", o, 0)
        elif x < 1 - bulk:
            self.where[q] = ("new", 0, 0)
        else:
            self.where[q] = (r.choice(["each", "group", "many", "many"]), r.randrange(len(self.size)), o)

    def signature(self):
        return json.dumps([[s["c"] for s in self.steps], sorted(b[0] for b in self.where.values()), self.cut > 0])

    def shape(self, sizes):
        full = frozenset(k for k, (n, _) in sizes.items() if n)
        if self.nest and self.nest[0] == full:
            return self.nest[1]
        out = []
        for s in self.steps:
            loops, first, c, lists, weight = set(), None, s["c"], [], 1
            for a, of, listed in self.schema.objects[c]:
                v = s["a"].get(a)
                if v is None:
                    continue
                for x in v if listed else (v,):
                    how, g, _ = self.where[of, x]
                    first = first or (how, of)
                    if how in REPEATING_WAYS and listed and s["wide"]:
                        lists.append((g, listed))
                    elif how in REPEATING_WAYS:
                        loops.add(g)
            if not loops and s["own"] is not None:
                loops.add(s["own"])
                weight = self.weight.get(c, 1)
            old = c in self.schema.build and first and first[0] in ("old", "each", "group") and first[1] in full
            out.append(None if old else (sorted(loops), lists, weight))
        self.nest = full, out
        return out

    def room(self, sizes, used):
        top, out = self.schema.top, list(self.size)
        for (k, _), (how, g, _) in self.where.items():
            if how in REPEATING_WAYS:
                n, wide = sizes.get(k, (0, 1))
                own = max(1, n // (wide if how == "group" else 1)) if how != "many" and n else max(1, top[k] - used.get(k, n) - 8)
                out[g] = min(out[g], own)
        return out

    def count(self, sizes, m, start=0):
        return self.total(self.shape(sizes)[start:], m)

    def total(self, shape, m):
        total = 0
        for loops, lists, weight in filter(None, shape):
            n = 1
            for g in loops:
                n *= m[g]
            n *= weight if n > 1 else 1
            total += n * max(1, *[min(m[g], longest) for g, longest in lists]) if lists else n
        return total

    def front(self):
        first = self.steps[:self.cut]
        places = [self.where[q] for q in objects(self.schema, first)]
        loops = {g for how, g, _ in places if how in REPEATING_WAYS} | {s["own"] for s in first}
        return json.dumps([first, places, [n for g, n in enumerate(self.size) if g in loops]]) if first else ""

    def shrink(self, sizes, room):
        most, shape, old = self.room(sizes, {}), self.shape(sizes), None
        while (top := max(self.size)) > 1:
            m = list(map(min, self.size, most))
            if m != old and self.total(shape, m) <= room:
                break
            old, self.size[self.size.index(top)] = m, top // 2
        return self

    def render(self, sizes, used, m, fronts):
        schema, front = self.schema, self.front()
        at, fresh = dict(fronts.get(front, ())), front not in fronts
        for q, (how, g, o) in self.where.items():
            if q in at:
                continue
            k, (n, wide) = q[0], sizes.get(q[0], (0, 1))
            used.setdefault(k, n + 1 if n else 0)
            if how == "old" and n:
                at[q] = int(g * (n - 1)), None, 1
            elif how == "each" and n:
                at[q] = 0, g, 1
            elif how == "group" and n:
                at[q] = int(o * (wide - 1)), g, wide
            elif how in REPEATING_WAYS:
                at[q] = used[k], g, 1
                used[k] += m[g]
            else:
                at[q] = used[k], None, 1
                used[k] += 1
        out, c = [], 0
        for i, (s, shape) in enumerate(zip(self.steps, self.shape(sizes))):
            if not shape:
                continue
            c += i < self.cut
            new, wide, loops = dict(s["a"]), s["wide"], shape[0]

            def one(p):
                return {"b": p[0], "k": [p[2] * (h == p[1]) for h in loops]} if p[1] in loops else p[0]

            for a, of, longest in schema.objects[s["c"]]:
                v = new.get(a)
                if v in (None, []):
                    continue
                if not longest:
                    new[a] = one(at[of, v])
                    continue
                ps = [at[of, x] for x in v]
                if len(ps) > 1:
                    new[a] = sorted({b + j * e for b, g, e in ps for j in range(min(m[g], longest) if g is not None and wide else 1)})[:longest]
                elif ps[0][1] is not None and wide:
                    new[a] = {"b": ps[0][0], "n": max(1, min(longest, m[ps[0][1]])), "e": ps[0][2]}
                else:
                    x = one(ps[0])
                    new[a] = {**(x if isinstance(x, dict) else {"b": x}), "n": 1}
            z = {"c": s["c"], "a": new, "n": m[loops[-1]] if loops else 1}
            for h in reversed(loops[:-1]):
                z = {"n": m[h], "s": [z]}
            out.append(z)
        if fresh and front:
            fronts[front] = {q: at[q] for q in objects(schema, self.steps[:self.cut])}
        c = min(c, max(0, len(out) - 1))
        return out[:c] if fresh else [], out[c:]




class Search:
    once = {}

    def __init__(self, engine, seed, groups=False, save=lambda best: None, leave=(), compared=False):
        self.leave = leave
        self.e, self.s, self.seed, self.groups, self.save = engine, engine.schema, seed, groups, save
        self.jobs, self.journal = engine.jobs, engine.journal
        self.table, self.floor = collections.defaultdict(dict), {}
        self.inside, self.first_things, self.named = (functools.lru_cache(n)(f) for n, f in ((64, self.inside), (None, self.first_things), (1 << 14, self.named)))
        self.usual, self.fresh = collections.defaultdict(list), collections.defaultdict(list)
        self.stat = Shared(dict.fromkeys(("programs", "cut off", "got more", "changed states"), 0))
        self.sums = Shared({"tries": 0, "open": 0, "kept": 0, **{k: 0 for level in range(len(SURVIVORS_PER_LEVEL)) for k in (level, ("out", level))}})
        self.taken = [Shared(at=range(SHARED_SLOTS)) for _ in SURVIVORS_PER_LEVEL]
        self.source = Recipes(engine, seed, compared)
        self.recipes = self.source.by
        self.part = collections.defaultdict(lambda: 1)
        self.call, self.task, self.searched, self.changes = USUAL_CALL_COST, "tries", SEARCH_SHARE, None
        self.before, self.odd, self.full, self.pack = {}, [], {}, 1 if self.s.finish else INSTANCES_PER_PROGRAM
        self.journal.on.update(top=self.before.update, put=self.hold, full=self.full.__setitem__, usual=self.learned, cut=self.table.update)

    def prepare(self):
        self.fills = fill.solve(self.e, self.seed)
        self.e.log(f"{len(self.fills)} ways to fill, spent {self.e.spent:.3g}")
        states = [None]
        for i, f in enumerate(self.fills):
            states += [(i, c, expensive) for c in range(len(f.corners)) for expensive in ((True, False) if f.twin is not f else (True,))]
        self.part[None] = max(1, sum(self.linked(s) for s in states))
        states = [s for s in states if not s or self.filling(s) <= self.e.budget / LARGEST_RUN_DIVISOR]
        odd = [(*s, "odd") for s in states if s]
        self.enter({s: self.known(s) if s else 0 for s in states + odd})
        self.changes = None if "changes" in self.leave else Changes(self)
        self.plain = self.states = [s for s in states if self.groups or not self.linked(s)]
        self.filled = [s for s in states if s]
        self.odd = [s for s in odd if (self.groups or not self.linked(s)) and self.first_things(s)[0]]
        self.part.update(dict.fromkeys(self.odd, 0.5))

    def levels_when_full(self, state):
        f = self.fills[state[0]]
        if not self.linked(state):
            return f.levels
        (x, y), small = self.sizes(state), []
        for part in FULL_STATE_DIVISORS:
            a = f.run((max(1, x // part), y))
            small.append((max(1, x // part), a["meters"] if a else {}))
        (a, low), (b, high) = small
        return {m: min(1, (v + (v - low.get(m, 0)) * (x - b) / max(1, b - a)) / self.s.maxima[m]) for m, v in high.items() if m in self.s.maxima}

    def one_state_of_each_kind(self):
        out, weight = {}, {}
        states = sorted(self.filled, key=lambda s: self.price[s])
        for state, levels in zip(states, self.e.map(self.levels_when_full, states)):
            high = frozenset(m for m, v in levels.items() if v >= HIGH_LEVEL_SHARE)
            if high not in out:
                before, body, _ = self.inside(state, fill.ROW_ORDER)
                out[high], weight[high] = (high, before + body, self.price[state]), sum(math.log2(self.s.maxima[m]) for m in high)
        return [out[k] for k in sorted(out, key=lambda k: -weight[k]) if k and weight[k] >= HEAVY_STATE_SHARE * max(weight.values())]

    def carry(self, given, aside):
        share = CARRY_ALONE_SHARE if "levels" in self.leave else CARRY_SHARE
        start = self.e.spent
        own_woken = take.read_woken_inputs(given, self.s.raw["component"])
        woken_end = start + (share / 2) * self.e.budget
        for steps in own_woken:
            if set().union(*map(names, steps)) <= set(self.s.calls):
                left = min(woken_end - self.e.spent, max(0.0, self.e.budget - self.e.spent), self.e.budget_ctl.remaining_ins() if getattr(self.e, "budget_ctl", None) else math.inf)
                cap = int(min(self.e.budget / LARGEST_RUN_DIVISOR, left))
                if cap < 1:
                    break
                prog = {"steps": finished(self.s, steps), "digest": "none", "only": COST_FIELDS}
                a = self.e.ask(prog, cap)
                if a and a.get("ok"):
                    for key, _, f in self.e.extract_finds(prog, a, a.get("setup", a["spent"])):
                        self.e.keep(key, f, aside)
        woken_spent = (self.e.spent - start) / max(1.0, self.e.budget)
        own = [f for f in given if Path(f).suffix == ".jsonl" and Path(f).stem == self.s.raw["component"]]
        given = [f for f in given if f not in own]
        val_share = max(0.0, share - woken_spent / 2)
        if given and self.s.taken and val_share > 0:
            carry_values(self.e, given, val_share, [json.loads(line) for f in own for line in Path(f).read_text().splitlines()])
        state_share = max(0.0, share - woken_spent / 2)
        new, more = carried_states(self.e, given, self.fills, aside, state_share) if given and state_share > 0 else ((), ())
        self.fills += new
        for i in more:
            self.price.grow((i, 0, True))
            self.price[i, 0, True] = self.fills[i].cost
        if more:
            self.once = {(i, 0, True): fill.FILL_ORDERS[:1] for i in more}
            self.plain = self.states = self.plain + list(self.once)
            self.changes = None if "changes" in self.leave else Changes(self)

    def fallback_states(self):
        seen, out = set(), []
        for st in sorted(self.states, key=lambda s: (s is None, self.price[s])):
            before, body, _ = self.inside(st, fill.ROW_ORDER)
            steps = before + body
            k = json.dumps(steps)
            if k not in seen:
                seen.add(k)
                out.append((frozenset(), steps, self.price[st]))
        return out or [(frozenset(), [], 0)]

    def first_things(self, state):
        if not state or not state[3:]:
            return (), {}
        sizes = self.sizes(state)
        return exceptions(self.s, self.fills[state[0]].adder(sizes), self.fills[state[0]].holds(sizes))

    def ways(self, state):
        if not state or not state[3:]:
            return [Plan(o) for o in self.once.get(state, fill.FILL_ORDERS)]
        return [self.way(state, Plan(o, "", self.full.get(state, "")), self.leader(state)) for o in fill.FILL_ORDERS]

    def leader(self, state):
        first = self.first_things(state)
        return Instance(first[0][-1:], random.Random(0), self.s, front=first)

    def fill_up(self, state):
        sizes, used, raising, top = self.inside(state, fill.ROW_ORDER)[2], {}, self.source.raising, self.s.maxima
        x, order = self.leader(state), self.ways(state)[0]
        x.render(sizes, used, x.room(sizes, used), {})
        tries, room = [], {k: self.s.top[k] - used.get(k, 0) - 2 * NEW_OBJECT_GAP for k in self.s.top}

        def many(steps, how, times):
            steps, own = copied_all(steps), collections.Counter(k for k, _ in objects(self.s, steps))
            if how == "new" and any(room[k] < n * times for k, n in own.items()):
                return None
            at = {"new": lambda k, i: {"b": used.get(k, 0) + NEW_OBJECT_GAP + i, "k": [own[k]]}, "same": lambda k, i: i, "old": lambda k, i: {"b": i, "k": [1], "m": sizes.get(k, (1,))[0]}}[how]
            for z in steps:
                for a in self.s.calls[z["c"]]["args"]:
                    v = z["a"][a["name"]]
                    if is_object(a):
                        v = [at(a["of"], x) for x in v] if a["kind"] == "list" else at(a["of"], v)
                        z["a"][a["name"]] = {**(v[0] if isinstance(v[0], dict) else {"b": v[0]}), "n": 1} if a["kind"] == "list" and v else v
            return {"n": times, "s": steps}

        tries = [(m, z) for m, steps in raising.items() for how in ("new", "same", "old") for z in [many(steps, how, top[m])] if z]
        before, body, _ = self.inside(state, order)
        a = self.e.ask({"steps": before + body, "digest": "none", "tries": [{"steps": [z] if z else [], "digest": "none", "max_ins": int(self.price[state] / 4 + TRY_SLACK)} for _, z in [(None, None), *tries]]}, min(self.e.budget / LARGEST_RUN_DIVISOR, COST_MARGIN * self.reach(state, order) + self.price[state]), self.limit, state=self.named(state, order)) if tries else None
        best, (now, *done) = {}, a["tries"] if whole(a) else [{}]
        now, there = now.get("meters", {}), bool(now.get("meters"))
        for (m, z), t in zip(tries, done if there else ()):
            if t.get("ok") and not t.get("stopped") and t["meters"][m] > max(best.get(m, (now[m],))[0], fill.MUCH_FULLER_FACTOR * now[m]):
                best[m] = t["meters"][m], z
        self.journal.tell("full", state, json.dumps([[z for _, z in best.values()], {k: used.get(k, 0) + (NEW_OBJECT_GAP + 2 * sum(top[m] for m in best)) for k in used}]))
        self.e.log(f"{state}: " + ", ".join(f"{m} {now[m]} to {v} of {top[m]}" for m, (v, _) in best.items()))
        return a["spent"] if a else 0

    def linked(self, state):
        return bool(state) and isinstance(self.fills[state[0]], fill.Groups)

    def enter(self, price):
        self.price = Shared(price)
        self.tried, *self.account = (Shared(at=self.price.at) for _ in range(len(SURVIVORS_PER_LEVEL) + 1))

    def filling(self, state):
        f = self.fills[state[0]]
        return (f if state[2] else f.twin).known(self.sizes(state))

    def known(self, state):
        return min(COST_GUESS_MARGIN * self.filling(state) or math.inf, self.e.budget / LARGEST_RUN_DIVISOR)

    def sizes(self, state):
        return self.fills[state[0]].corners[state[1]]

    def program(self, state, order, instances, room, leader=None):
        before, body, sizes = self.inside(state, order)
        used, fronts, pre, post, calls = back(order)[1], {}, [], [], 0
        if leader:
            leader.render(sizes, used, leader.room(sizes, used), fronts)
        for x in sorted(instances, key=lambda x: any(s["c"] in self.s.outside for s in x.steps)):
            m = x.room(sizes, used)
            k = x.count(sizes, m, x.cut * (x.front() in fronts))
            if not k or calls + k > room:
                continue
            p, q = x.render(sizes, used, m, fronts)
            calls += k
            pre += [(x, z) for z in p]
            post += [(x, z) for z in finished(self.s, q)]
        owner = [None] * len(before) + [x for x, _ in pre] + [None] * len(body) + [x for x, _ in post]
        return before + [z for _, z in pre] + body + [z for _, z in post], owner

    def inside(self, state, order):
        plan = as_plan(order)
        if not state:
            return [], [], {}
        if state[0] == "built":
            old = self.changes.built[state[1]]
            return front(plan), old.steps + back(plan)[0], view(old.held)
        f, n = self.fills[state[0]], self.sizes(state)
        before, body = (f if state[2] else f.twin).steps(n, plan.order)
        return before + front(plan), body + back(plan)[0], f.holds(n)

    def way(self, state, order, x):
        plan = as_plan(order)
        if not state or not x.cut:
            return bare(plan)
        sizes, used = self.inside(state, bare(plan))[2], back(plan)[1]
        return bare(plan, json.dumps(x.render(sizes, used, x.room(sizes, used), {})[0]))

    def probes(self, r, sizes):
        out = []
        for call, l in self.recipes.items():
            x = Instance(r.choice(l)[-1:], r, self.s, 0)
            x.cut, x.size, wide = 0, [1 << 30] * 2, r.random() < 0.7
            x.steps[0]["wide"] = wide
            for a, of, longest in sorted(self.s.objects[call], key=lambda t: -t[2]):
                v = x.steps[0]["a"].get(a)
                if longest and v:
                    x.steps[0]["a"][a] = v[:1]
                    x.where[of, v[0]] = (r.choice(("each", "group")), 0, r.choice([0, 1, r.random()])) if wide and of in sizes else ("old", r.random(), 0)
                elif v is not None and not longest:
                    x.where[of, v] = r.choice(("old", "old", "new")), r.choice([0, 1, r.random()]), 0
            out.append((call, x, x.render(sizes, {}, x.room(sizes, {}), {})[1]))
        return out

    def score(self, state, steps, owner, a):
        out, calls = {}, causes(a, {last_call(z)["c"] for z in steps})
        odd = a.get("odd", 0) - sum(s.get("odd", 0) for s in a["steps"])

        def put(x, n, v, cut=False):
            k = (n, id(x))
            out[k] = max((v, cut), out.get(k, (0, False))[:2]) + (x,)

        for z, x, s in zip(steps, owner, a["steps"]):
            odd += s.get("odd", 0)
            if x is not None and count(z) > s["skipped"]:
                n = last_call(z)["c"] if s.get("part", last_call(z)["c"]) == last_call(z)["c"] else last_call(z)["c"] + PART_SEPARATOR + s["part"]
                put(x, n, min(s["ins"] / (count(z) - s["skipped"]), calls.get(n, NO_COST)["max"]) * (ODD_COST_WEIGHT if odd else 1))
        for n, c in calls.items():
            for v, i in weighed(c) if n not in self.s.build else ():
                if v and i is not None and 0 <= i < len(owner) and owner[i] is not None:
                    put(owner[i], n, v, a.get("cut") == [i, c.get("max_at")])
        for (call, _), (v, *_) in out.items():
            self.fresh[call, state].append(v)
        self.stat.add("cut off", a.get("stopped", False))
        return out

    def normal(self, call, state):
        l = sorted(self.usual[call, state])
        return max(USUAL_COST, l[len(l) // 2]) if l else USUAL_COST

    def put(self, *found):
        self.offer([found])

    def offer(self, found):
        out, packed = [], {}
        for call, v, (state, order, x), spent, *cut in found:
            l = self.table[call]
            if v <= LEAST_FIND_COST or x.root in l and v <= l[x.root].value:
                continue
            ratio, floor = v / self.normal(call, state), self.floor.get(call) if len(l) >= SURVIVORS_PER_LEVEL[0] else None
            if not (floor and v <= floor[0] and ratio <= floor[1]):
                if id(x) not in packed:
                    packed[id(x)] = pickle.dumps(x, -1)
                out.append((call, x.root, Entry(v, ratio, (state, as_plan(order), packed[id(x)]), spent, any(cut))))
        if out:
            self.journal.add("put", out)

    def hold(self, found):
        for row in found:
            self.enlist(*row)

    def enlist(self, call, root, t):
        t = t if isinstance(t, Entry) else Entry(*t)
        l = self.table[call]
        if root not in l or (t.value, not t.cut) > (l[root].value, not l[root].cut):
            l[root] = t
        if len(l) > 2 * SURVIVORS_PER_LEVEL[0]:
            by = orders(l)
            self.floor[call] = [l[roots[SURVIVORS_PER_LEVEL[0]]][k] for k, roots in enumerate(by)]
            self.table[call] = ranked(l, SURVIVORS_PER_LEVEL[0], by)

    def share_samples(self):
        ready = {k: self.fresh.pop(k)[-LATEST_SAMPLES // self.jobs - 1:] for k in list(self.fresh) if 4 * len(self.fresh[k]) >= len(self.usual[k])}
        if ready:
            self.journal.add("usual", ready)

    def learned(self, samples):
        for k, l in samples.items():
            self.usual[k] = (self.usual[k] + l)[-LATEST_SAMPLES:]

    def top(self, call, width):
        return list(ranked(self.table[call], width).values())

    def mutate(self, r, x, hold=False):
        x, first = copy.copy(x), copied_all(x.steps[:x.cut]) if hold else []
        x.steps, x.where, x.size, x.nest, x.cut = copied_all(x.steps[len(first):]), dict(x.where), list(x.size), None, x.cut - len(first)
        kept = objects(self.s, first)
        q = r.random()
        if q < 0.3:
            spots = [k for k in objects(self.s, x.steps) if k not in kept] + [s for s in x.steps if not self.s.objects[s["c"]]]
            k = r.choice(spots) if spots else None
            if isinstance(k, dict):
                k["own"] = x.own(k, r, 0.6)
            elif k:
                x.place(k, r, 0.6)
        elif q < 0.55:
            i = r.randrange(len(x.size))
            x.size[i] = max(1, int(x.size[i] * r.choice([4, 4, 16, 0.25]))) if r.random() < 0.85 else r.choice([10**6, *self.s.tops])
        elif q < 0.65:
            x.cut = r.randrange(len(x.steps))
        elif q < 0.7:
            for s in x.steps:
                s["wide"] = not s["wide"]
        elif q < 0.82:
            s = r.choice(x.steps)
            args = [a for a in self.s.calls[s["c"]]["args"] if not is_object(a)]
            if args:
                a = r.choice(args)
                lo, hi = bounds(a)
                v = r.choice([lo, hi, min(hi, lo + 1), self.s.limit(r, a, lo), r.randint(lo, hi)])
                s["a"][a["name"]] = self.s.long_list(r, a, s["a"].get(a["name"])) if is_plain_list(a) and r.random() < 0.5 else [v] if a["kind"] == "list" else v
        elif q < 0.88 and len(x.steps) > 1:
            x.steps.pop(r.randrange(len(x.steps) - 1))
        elif q < 0.95:
            i = r.randrange(len(x.steps))
            own = [s for s in x.steps if s["c"] not in self.s.outside]
            if own:
                x.steps.insert(i, {**copied_all([r.choice(own)])[0], "wide": x.steps[i]["wide"]})
        else:
            self.splice(r, x)
        extra = max(0, len(x.steps) - x.cut - 10)
        x.steps = first + x.steps[:x.cut][-20:] + x.steps[x.cut + extra:]
        x.cut = min(len(first) or x.cut, len(x.steps) - 1)
        now = objects(self.s, x.steps)
        for k in now:
            if k not in x.where:
                x.place(k, r)
        x.where = {k: x.where[k] for k in now}
        return x

    def splice(self, r, x):
        more = [s for s in copied_all(r.choice(r.choice(list(self.recipes.values())))[:6]) if s["c"] not in self.s.outside]
        own, to = objects(self.s, x.steps), {}

        def pick(k, y):
            if (k, y) not in to:
                same = [z for kind, z in own if kind == k]
                to[k, y] = r.choice(same) if same and r.random() < 0.7 else 900 + len(to)
            return to[k, y]

        for s in more:
            s["wide"], s["own"] = x.steps[-1]["wide"], x.own(s, r, 0.35)
            for a in self.s.calls[s["c"]]["args"]:
                v = s["a"].get(a["name"])
                if v is not None and is_object(a):
                    s["a"][a["name"]] = [pick(a["of"], y) for y in v] if isinstance(v, list) else pick(a["of"], v)
        x.steps = x.steps[:-1] + more + x.steps[-1:]

    def run(self, state, order, xs, room, cap):
        steps, owner = self.program(state, order, xs, room)
        if not any(owner):
            return {}, 0
        a = self.e.ask({"steps": steps, "digest": "none", "only": COST_FIELDS}, cap, self.limit)
        self.stat.add("programs", 1)
        if not a:
            return {}, cap
        if state and not a.get("stopped"):
            self.price[state] = min(self.price[state], a["spent"])
        return self.score(state, steps, owner, a), a["spent"]

    def copies(self, state, price):
        return min(COPIES_PER_STATE, max(1, int(self.price[state] / price))) if self.price[state] < self.e.budget / LARGEST_RUN_DIVISOR else 1

    def named(self, state, order):
        before, body, _ = self.inside(state, order)
        return named(before + body)

    def reach(self, state, order):
        return 0 if not state or self.e.keeper.has(self.named(state, order)) else self.price[state]

    def may_build(self, r, state, way, left):
        return r.random() * self.reach(state, way) <= BUILD_SHARE * left

    def near(self, state):
        return min(self.reach(state, way) for way in self.ways(state))

    def batch(self, state, order, price, packs, room, cap, known_cost=0):
        plan = as_plan(order)
        if len(packs) == 1 and self.copies(state, price) == 1:
            return self.run(state, bare(plan), packs[0], room, cap)
        before, body, _ = self.inside(state, plan)
        base, made, leader = before + body, [], packs[0][0] if plan.front else None
        for xs in packs:
            for x in xs:
                x.cut *= bool(leader) and x.front() == leader.front()
            steps, owner = self.program(state, order, xs, room, leader)
            if any(owner):
                made.append((steps[len(base):], owner[len(base):]))
        if not made:
            return {}, 0
        each, reach = int(max(3 * price, self.price[state] / SINGLE_TRY_DIVISOR, 1.5 * known_cost / ODD_COST_WEIGHT)), self.reach(state, order)
        tries = [{"steps": steps, "digest": "none", "max_ins": each} for steps, _ in made]
        a = self.e.ask({"steps": base, "digest": "none", "only": COST_FIELDS, "tries": tries}, min(self.e.budget / LARGEST_BATCH_DIVISOR, 2 * reach + max(3 * price, known_cost) * len(made)), self.limit, state=self.named(state, order))
        if not a:
            return {}, cap
        if a.get("stopped"):
            if not reach:
                return self.batch(state, order, price, packs, room, cap, known_cost)
            self.price[state] = min(self.e.budget / LARGEST_RUN_DIVISOR, 2 * self.price[state])
            return {}, a["spent"]
        self.stat.add("programs", len(made))
        self.price[state] = a["setup"] or self.price[state]
        out = {}
        for (steps, owner), t in zip(made, a["tries"]):
            if t.get("ok"):
                out |= self.score(state, steps, owner, t)
        far, i = max(((v / self.highest(call), i) for i, ((_, owner), t) in enumerate(zip(made, a["tries"])) for (call, x), (v, cut, _) in out.items() if cut and any(id(y) == x for y in owner)), default=(0, 0))
        if far < PROMISING_SHARE:
            return out, a["spent"]
        (steps, owner), at = made[i], a["tries"][i]["cut"]
        steps, limit = until({"steps": steps}, dict(zip(("max_step", "max_at"), at)))["steps"], min(CUT_RUN_FACTOR * each, self.e.budget / LARGEST_RUN_DIVISOR)
        b = self.e.ask({"steps": base, "digest": "none", "only": COST_FIELDS, "tries": [{"steps": steps, "digest": "none", "max_ins": int(limit)}]}, COST_MARGIN * self.reach(state, order) + limit, self.limit, state=self.named(state, order))
        if b and not b.get("stopped") and b["tries"][0].get("ok"):
            self.stat.add("got more", 1)
            out |= self.score(state, steps, owner, b["tries"][0])
        return out, a["spent"] + (b["spent"] if b else 0)

    @property
    def limit(self):
        kept = self.sums["kept"] + (self.task == "tries") * self.changing() if isinstance(self.task, str) else self.aside() * (len(SURVIVORS_PER_LEVEL) - 1 - self.task)
        return self.searched - kept / self.e.budget

    def aside(self):
        return self.journal.agreed["level", 0][1]

    def changing(self):
        return max(0, CHANGE_SHARE * self.e.budget - self.changes.sums["paid"]) if self.changes else 0

    def left(self, end):
        return end - self.e.spent - self.sums["open"]

    def share(self, end):
        return self.left(end) / max(1, size(self.recipes))

    def first(self, level, recipes, money, price):
        account, sums, tried = self.account[level], self.sums, self.tried
        calls = sorted(recipes)

        def need(s):
            return COST_MARGIN * near[s] + price * min(FIRST_COPIES, self.copies(s, price))

        def rank(s):
            return near[s] > 0 or account[s] > 2 * self.price[s], account[s] / self.part[s]

        while sums[level] < money:
            self.journal.read()
            self.e.keeper.ask()
            states = self.states + self.odd
            near = {s: self.near(s) for s in states}
            left = money - sums[level]
            new = [s for s in states if tried[s] < self.wanted(s)]
            fit = [s for s in new if need(s) <= left or not sums["out", level]] or [s for s in states if tried[s] and (not s or not s[3:] or s in self.full) and need(s) <= left / self.jobs]
            if not fit:
                return
            state = min(fit, key=rank)
            many, guess = min(FIRST_COPIES, self.copies(state, price)), need(state)
            charged = self.price[state] < self.e.budget / LARGEST_RUN_DIVISOR
            with self.journal.lock:
                if state in new and tried[state] >= self.wanted(state) or guess > money - sums[level] and sums["out", level]:
                    continue
                tried[state] = self.wanted(state)
                sums["tries"] += 1
                r = random.Random(f"{self.seed}/{sums['tries']}")
                account.add(state, guess)
                sums.add(level, guess * charged)
                sums.add("open", guess)
                sums.add(("out", level), guess)
            if state in new and state and state[3:]:
                spent = self.fill_up(state)
                sums.add(level, spent * charged)
                account.add(state, spent)
            held, own, ways = self.inside(state, fill.ROW_ORDER)[2], 0, self.ways(state)
            order, room = r.choice([o for o in ways if state and not self.reach(state, o)] or ways), price / self.call
            while not own or many > 1 and sums[level] < money and own < self.price[state] and not self.reach(state, order):
                packs = [[self.instance(r, state, r.choice(recipes[r.choice(calls)])).shrink(held, room / 4) for _ in range(self.pack)] for _ in range(many)]
                reach = self.reach(state, order)
                got, spent = self.batch(state, order, price, packs, room, self.cap(state, price))
                spent = max(spent, price / LEAST_CHARGE_DIVISOR)
                own += max(spent - reach, price / LEAST_CHARGE_DIVISOR)
                sums.add(level, (spent - guess) * charged)
                sums.add("open", -guess)
                sums.add(("out", level), -guess)
                account.add(state, spent - guess)
                guess = 0
                for x in {id(x): x for *_, x in got.values()}.values():
                    x.root = x.signature() + str(state)
                paid = self.reach(state, order) + price
                self.offer([(call, v, (state, order, x), paid, cut) for (call, _), (v, cut, x) in got.items()])
            self.share_samples()

    def instance(self, r, state, steps):
        first = self.first_things(state)
        if first[0]:
            own = objects(self.s, first[0])
            steps = rename_objects(self.s, steps, lambda k, x: r.choice([y for j, y in own if j == k] or [x]) if r.random() < 0.3 else x)
            for s in steps:
                for a in self.s.calls[s["c"]]["args"]:
                    if a["kind"] == "choice" and r.random() < 0.3:
                        s["a"][a["name"]] = r.randrange(len(a["options"]))
        return Instance(steps, r, self.s, front=first, weight=self.source.weights(self.call))

    def wanted(self, state):
        return 1 + len(self.source.raising) if state and state[3:] else 1

    def highest(self, call):
        return max((t.value for t in self.table[call].values() if not t.cut), default=1)

    def cap(self, state, price):
        return min(self.e.budget / LARGEST_RUN_DIVISOR, 2 * self.price[state] + 3 * price)

    def in_turn(self, pairs, top):
        rows = {c: iter(ranked(self.table[c], len(self.table[c])).items()) for c in sorted(pairs, key=lambda c: -top[c])}
        for turn in itertools.count():
            for c in list(rows):
                if turn % 2 and top[c] <= SLIGHTLY_MORE * self.before.get(c, 0):
                    continue
                row = next(rows[c], None)
                if row:
                    yield c, *row
                else:
                    del rows[c]
            if not rows:
                return

    def choose(self, level, end):
        calls, width = collections.defaultdict(list), SURVIVORS_PER_LEVEL[level]
        for c in sorted(c for c in self.table if self.table[c]):
            calls[caller(c)].append(c)
        aside = self.aside()
        handed = self.sums["kept"] - aside * (len(SURVIVORS_PER_LEVEL) - level)
        money = min(max(self.left(end), aside), self.searched * self.e.budget - self.e.spent - handed) if calls else 0
        self.sums.add("kept", max(money, 0) - aside)
        if money <= 0:
            return []
        top = {c: max(t.value for t in self.table[c].values()) for l in calls.values() for c in l}
        each, big = money / len(calls), money / PIECES_PER_PROCESS / self.jobs
        price, jobs, keep = max(self.call, each / width / TRIES_PER_SURVIVOR), [], {c: {} for c in top}
        for call, pairs in calls.items():
            left, chosen = each, []
            for c, root, t in self.in_turn(pairs, top):
                need = max(each / width, 3 * t.spent)
                if len(chosen) == width:
                    break
                if need <= 1.001 * left:
                    left -= need
                    chosen.append((c, root, t, need))
                elif need > each:
                    keep[c][root] = t
            for i, (c, root, t, need) in enumerate(chosen):
                need += left / len(chosen)
                pieces = max(1, min(math.ceil(need / big), int(need / (10 * t.spent))))
                jobs += [SurvivorJob(c, root, t, need / pieces, price, f"{level}/{call}/{i}/{k}") for k in range(pieces)]
        self.journal.tell("cut", keep)
        self.journal.tell("top", top)
        self.sums.add("open", sum(job.money for job in jobs))
        self.e.log(f"{len(jobs)} parts of survivors: " + ", ".join(f"{c} {n}" for c, n in collections.Counter(job.call for job in jobs).items()))
        return sorted(jobs, key=lambda job: -job.money)

    def queue(self, level, jobs):
        taken = self.taken[level]

        def there(job):
            state, order, _ = job.entry.item
            return self.copies(state, job.price) == 1 or not self.reach(state, order)

        while True:
            self.e.keeper.ask()
            with taken.lock:
                free = [i for i in range(len(jobs)) if not taken[i]]
                if not free:
                    return
                i = next((i for i in free if there(jobs[i])), free[0])
                taken[i] = 1
            yield jobs[i]

    def survive(self, job):
        call, root, (value, _, (*at, x), _, cut), money, price, tag = job
        r, item, left = random.Random(f"{self.seed}/{tag}"), (*at, pickle.loads(x)), money

        def alone(item, cap, known_cost):
            got, spent = self.batch(*item[:2], price, [[item[2]]], 2.1e6, cap, known_cost)
            pay(spent)
            self.offer([(c, v, item, spent, off) for (c, _), (v, off, _) in got.items() if c != call])
            v, off = got.get((call, id(item[2])), (0, False))[:2]
            return v, item, spent, off

        def pay(spent):
            nonlocal left
            left -= spent
            for k in ("open", "kept"):
                self.sums.add(k, -spent)

        def known(best):
            self.journal.read()
            t = self.table[call].get(root)
            return (t.value, (*t.item[:2], pickle.loads(t.item[2])), t.spent, t.cut) if t and t.value > best[0] else best

        best = known((0,))
        if not best[0]:
            best = alone(item, money, value)
            if best[2] >= money:
                self.put(call, value, item, best[2], cut)
            elif best[0]:
                self.put(call, *best)
        elif best[3]:
            t = alone(best[1], money, best[0])
            if t[0] >= PROMISING_SHARE * best[0]:
                best = t
                self.put(call, *best)
        cost = price
        while best[0] and left > self.reach(*best[1][:2]) + price:
            best = known(best)
            state, order, x = best[1]
            if r.random() < 0.15:
                state, order = r.choice([s for s in self.states if self.reach(s, order) < left / 4] or [state]), Plan(as_plan(order).order)
            if r.random() < 0.1:
                order = r.choice([Plan(o) for o in fill.FILL_ORDERS if self.reach(state, Plan(o)) < left / 4] or [order])
            costly_state = self.copies(state, price) > 1
            if costly_state and r.random() < 0.15:
                y = self.mutate(r, x)
                y.cut = y.cut or r.randrange(len(y.steps))
                x = y if self.may_build(r, state, self.way(state, order, y), left) else x
            if costly_state and x.cut and not self.may_build(r, state, self.way(state, order, x), left):
                x = copy.copy(x)
                x.cut = 0
            order, hold = self.way(state, order, x) if costly_state else bare(order), costly_state or x.led and r.random() < 0.7
            held = self.inside(state, order)[2]
            room, many = price / self.call, min(self.copies(state, price), max(1, int((left - self.reach(state, order)) / max(cost, best[0]))))
            packs = [[self.mutate(r, x, hold) for _ in range(self.pack)] for _ in range(many)]
            packs = [[(self.mutate(r, y, hold) if r.random() < 0.3 else y).shrink(held, room) for y in xs] for xs in packs]
            reach = self.reach(state, order)
            got, spent = self.batch(state, order, price, packs, room, min(left, self.cap(state, price)), best[0])
            pay(max(spent, price / LEAST_CHARGE_DIVISOR))
            cost = max(price, (spent - reach) / many)
            good = sorted(((v, off, y) for (c, _), (v, off, y) in got.items() if c == call and v > (PROMISING_SHARE if off else CLEARLY_MORE) * best[0]), key=lambda t: -t[0])
            for v, off, y in good[:2]:
                if left > 0:
                    t = alone((state, order, y), left, v)
                    if t[0] > best[0]:
                        best = t
                        self.put(call, *best)
        pay(left)

    def begin(self, level):
        budget, more = self.e.budget, len(SURVIVORS_PER_LEVEL) - level
        most = min(SEARCH_SHARE * budget, budget - closing(self.e, most=CLOSING_SHARE * budget))
        used = self.e.spent + self.sums["open"]
        left = most - used - self.changing()
        if level:
            self.report()
            return used + left / more, left, most / budget
        aside = ASIDE_SHARE * max(left, 0) / more
        self.sums.add("kept", (more - 1) * aside)
        return used + left / more, aside, most / budget

    def report(self):
        self.e.log(f"spent {self.e.spent:.3g}, " + ", ".join(f"{self.stat[k]:.0f} {k}" for k in self.stat.at))
        self.e.log("most expensive so far: " + ", ".join(f"{c} {l[0].cost:.3g}" for c, l in sorted(self.e.finds().items(), key=lambda t: -t[1][0].cost)[:8]))
        self.save({c: [l[0].cost, l[0].program] for c, l in self.e.finds().items()})

    def fresh_ones(self, level, end):
        old, new = self.journal.agreed["first", level - 1][1] if level else 0, len(self.source.out)
        call = max(USUAL_CALL_COST, self.source.each())
        return old, new, (new - old) * self.share(end), max(call, self.left(end) / len(self.recipes) / SURVIVORS_PER_LEVEL[0] / TRIES_PER_SURVIVOR * call / USUAL_CALL_COST), call

    def work(self, levels):
        plans = []

        def others():
            if plans and self.changes and "changes" in self.journal.agreed:
                self.task = "changes"
                self.changes.work(CHANGE_SHARE * self.e.budget)
                self.task = "tries"
            for plan in plans:
                self.first(*plan)

        for level in range(levels):
            if level == 1 and self.changes:
                self.journal.once("changes", lambda: True)
                others()
            end, left, self.searched = self.journal.once(("level", level), lambda: self.begin(level))
            if left <= 0:
                refused(self.e)
                break
            self.source.learn(level, lambda: (self.share(end), self.left(end)))
            old, new, money, price, self.call = self.journal.once(("first", level), lambda: self.fresh_ones(level, end))
            recipes = collections.defaultdict(list)
            for call, steps in self.source.out[old:new]:
                recipes[call].append(steps)
            if recipes:
                plans.append((level, recipes, money, price))
            others()
            if level:
                self.task = level
                for job in self.queue(level, self.journal.once(("survivors", level), lambda: self.choose(level, end))):
                    self.survive(job)
                    self.share_samples()
                self.task = "tries"
                others()

    def search(self, between=lambda: None):
        self.e.map(lambda _: self.work(len(SURVIVORS_PER_LEVEL) - 1), range(self.jobs))
        between()
        self.e.map(lambda _: self.work(len(SURVIVORS_PER_LEVEL)), range(self.jobs))
        self.report()


def walk(steps, path=()):
    for i, s in enumerate(steps):
        yield (*path, i)
        if "s" in s:
            yield from walk(s["s"], (*path, i))


def at(steps, path):
    for i in path[:-1]:
        steps = steps[i]["s"]
    return steps[path[-1]]


def mends(schema, steps, odd):
    yield [s for i, s in enumerate(steps) if i not in odd]
    for i in odd if len(odd) > 1 else ():
        yield steps[:i] + steps[i + 1:]

    def changed(i, path, change):
        new = copy.deepcopy(steps[i])
        change(at([new], path))
        return steps[:i] + [new] + steps[i + 1:]

    for i in odd:
        for p in walk(steps[i:i + 1]):
            z = at(steps[i:i + 1], p)
            size = len(z.get("s", ())) // 2
            while size:
                for j in range(0, len(z["s"]), size):
                    yield changed(i, p, lambda new: new["s"].__delitem__(slice(j, j + size)))
                size //= 2
            for a in schema.calls[z["c"]]["args"] if "c" in z else ():
                for o in range(len(a.get("options") or ())):
                    v = [o] if a["kind"] == "list" else o
                    if z["a"].get(a["name"]) != v:
                        yield changed(i, p, lambda new: new["a"].update({a["name"]: v}))


def grown(steps, paths, by):
    steps = copy.deepcopy(steps)
    for p in paths:
        s, d = at(steps, p), len(p) - 1
        old = s.get("n", 1)
        new = s["n"] = max(1, round(old * by))
        todo = [s]
        while todo:
            z = todo.pop()
            todo += z.get("s", [])
            for v in z.get("a", {}).values():
                k = v.get("k") or [] if isinstance(v, dict) else []
                if len(k) > d and k[d] and old > 1:
                    v["k"] = [new * k[d] if j < d and x == old * k[d] else x for j, x in enumerate(k)]
    return steps


def shared_heads(finds):
    steps, heads, out = {f.text: tuple(json.dumps(s) for s in f.program["steps"]) for f in finds}, {}, {}
    for f in finds:
        head = steps[f.text][:f.skip]
        heads[head] = min(f.setup, heads.get(head, math.inf))
    while finds:
        same = {h: [f for f in finds if len(steps[f.text]) > len(h) and steps[f.text][:len(h)] == h and (f.skip or f.cost <= f.ins or not h)] for h in heads}
        head = max(heads, key=lambda h: (heads[h] * (len(same[h]) - 1), len(h)))
        if heads[head] * (len(same[head]) - 1) <= 0:
            return out | {f.text: (steps[f.text][:f.skip] or f.text, f) for f in finds}
        out |= {f.text: (head, f._replace(skip=len(head), setup=heads[head])) for f in same[head]}
        finds = [f for f in finds if f.text not in out]
    return out


def together(finds, money=math.inf):
    finds = list({f.text: f for f in finds}.values())
    out, paid, heads = {}, 0, shared_heads(finds)
    for f in finds:
        head, f = heads[f.text]
        own = max(0, f.spent - f.setup)
        cap, need = int(CAP_MARGIN * own + 0.1 * f.setup + TRY_SLACK), COST_MARGIN * (own + (0 if head in out else f.setup))
        if paid + need <= money:
            paid += need
            out.setdefault(head, {})[f.text] = (f, cap)
    return out, paid


def spread(groups, n):
    def own(group):
        return sum(f.spent - f.setup for f, _ in group.values())
    out, share = [], sum(map(own, groups)) / n
    for group in groups:
        least, parts = max(share, *(f.setup for f, _ in group.values())), [{}]
        for text, (f, cap) in sorted(group.items(), key=lambda x: x[1][0].setup - x[1][0].spent):
            if own(parts[-1]) >= least:
                parts.append({})
            parts[-1][text] = f, cap
        out += parts
    return sorted(out, key=own, reverse=True)


def unrepaired(engine):
    fine, odd = engine.finds(), engine.finds(True)
    return {n: l for n, l in odd.items() if l[0].cost > max(LEAST_FIND_COST, CLEARLY_MORE * fine.get(n, [NO_FIND])[0].cost)}


def shared_first(finds):
    fit, out = {t: {f.text: f for f in l if f.cost >= SAME_COST_SHARE * l[0].cost} for t, l in finds.items()}, {}
    while left := [t for t in finds if t not in out]:
        spent = {x: f.spent for t in left for x, f in fit[t].items()}
        served = collections.Counter(x for t in left for x in fit[t])
        best = min(served, key=lambda x: (spent[x] / served[x], x))
        out |= {t: [fit[t][best], *(f for f in finds[t] if f.text != best)] for t in left if best in fit[t]}
    return out


def known_finds(own):
    path = os.environ.get("PADLOPER_KNOWN")
    return [d for d in json.loads(Path(path).read_text()) if d["settings"] == own] if path else []


def marked(engine, f):
    return bool(engine.schema.outside and f.at) and by_operator(engine.schema, f.program["steps"][:f.at[0] + 1])


def known_cost(engine, target, f):
    name, known, inside = target_name(target), getattr(engine, "known", {}), getattr(engine, "known_inside", {})
    return inside[name] if name in inside and marked(engine, f) else known.get(name, 0)


def is_new(engine, target, f):
    return f.cost > (LEAST_TIME_LEAD if by_time(target) else replay.SLOWER_FACTOR) * known_cost(engine, target, f)


def would_be_new(engine, finds):
    return {(f.text, f.cost) for t, f in by_step(finds).items() if is_new(engine, t, f)}


def new_ones(engine):
    finds = engine.finds()
    if getattr(engine, "known_inside", None):
        finds = {t: [f for f in l if not marked(engine, f) or is_new(engine, t, f)] or l for t, l in finds.items()}
    if not getattr(engine, "known", None) and not getattr(engine, "known_inside", None):
        return finds
    new = would_be_new(engine, {t: l[0] for t, l in finds.items()})
    return {t: l for t, l in finds.items() if (l[0].text, l[0].cost) in new}


def worth_repairing(engine):
    odd = unrepaired(engine)
    if not getattr(engine, "known", None):
        return odd
    fine = {t: l[0] for t, l in engine.finds().items()}
    return {t: l for t, l in odd.items() if (l[0].text, l[0].cost) in would_be_new(engine, {**fine, t: l[0]})}


def closing(engine, repair=0, most=math.inf):
    expensive = sorted((l[0] for l in shared_first(new_ones(engine)).values()), key=lambda f: -f.cost)
    odd = max((l[0] for l in worth_repairing(engine).values()), key=lambda f: f.cost, default=None) if repair else None
    first = together(expensive[:1])[1]
    # two runs with other seeds confirm a find, and a little more
    return 2.1 * together(expensive, first + most / 2.1)[1] + (repair + PROOF_FACTOR * odd.spent if odd else 0)


def combine(engine, c, initial_finds=(), leave=(), least=-math.inf):
    engine.forget()
    for call, finds in (initial_finds.items() if isinstance(initial_finds, dict) else initial_finds):
        for f in finds:
            engine.note(call, f)
    engine.journal.read()
    money = min(COMBINE_SHARE * engine.budget, engine.budget - engine.spent, max(least * engine.budget, engine.budget - engine.spent - closing(engine, most=CLOSING_SHARE * engine.budget)))
    c.limited = least > 0
    if money <= 0:
        refused(engine)
    if "combine" not in leave:
        engine.map(lambda _: c.work(money), range(engine.jobs))
    engine.log(f"{c.sums['tries']:.0f} changes of the most expensive programs, {c.sums['better']:.0f} made something more expensive, {c.sums['making']:.3g} went to steps that make an object, spent {engine.spent:.3g}")
    engine.log("most expensive so far: " + ", ".join(f"{c} {l[0].cost:.3g}" for c, l in sorted(engine.finds().items(), key=lambda t: -t[1][0].cost)[:8]))
    engine.forget()


def lowest(runs, target):
    cs = [a.get(target) or max((c for t, c in a.items() if caller(t) == caller(target)), key=lambda c: c["max"], default=NO_COST) for a in runs]
    return {**min(cs, key=lambda c: c["max"], default=NO_COST), "seeds": [c["max"] for c in cs]}


class Finish:
    known = {}

    def __init__(self, engine):
        self.e, self.end, self.once = engine, max(engine.budget, engine.spent + max(CONFIRM_SHARE * engine.budget, closing(engine))), {}

    def fresh(self, job):
        group, seed = job
        out, left, first = [{} for _ in group], range(len(group)), group[0][0]
        for more in (1, RETRY_CAP_FACTOR):
            self.e.renew()
            tries = [{"steps": f.program["steps"][f.skip:], "digest": "none", "max_ins": more * cap} for f, cap in (group[i] for i in left)]
            a = self.e.ask({"steps": first.program["steps"][:first.skip], "digest": "none", "only": COST_FIELDS, "seed": seed, "tries": tries}, more * CAP_MARGIN * first.setup + sum(t["max_ins"] for t in tries), CAP_MARGIN * self.end / self.e.budget)
            short = []
            for i, t in itertools.zip_longest(left, (a or {}).get("tries", ()), fillvalue={}):
                if t.get("ok", bool(t)) and not t.get("odd"):
                    out[i] = {n: {**c, **({"at": (first.skip + c["max_step"], c["max_at"])} if "max_step" in c else {})} for n, c in most_expensive(t).items()}
                if (t.get("stopped") or not t) and all(c["max"] < HOLDING_SHARE * group[i][0].ins for t, c in out[i].items() if not by_time(t)):
                    short.append(i)
            left = short
            if not left:
                break
        return out

    def again(self, heads, seeds=CONFIRM_SEEDS):
        l = iter(self.e.map(self.fresh, [(list(group.values()), seed) for group in heads for seed in seeds]))
        return {k: runs for group in heads for k, *runs in zip(group, *itertools.islice(l, len(seeds)))}

    def spend(self, money, f, jobs):
        pot, turn = Shared({"all": max(0, money)}), Shared({"all": 0})

        def one(job):
            with self.e.lock:
                turn["all"] += 1
                money = pot["all"] / (len(jobs) - turn["all"] + 1)
            out, spent = f(job, money)
            pot.add("all", -spent)
            return out
        return self.e.map(one, sorted(jobs, key=lambda j: j[1].spent))

    def look(self, f, ways, money):
        steps = f.program["steps"]
        same = all(s[:f.skip] == steps[:f.skip] for s in ways[:1])
        n, setup = (f.skip, CAP_MARGIN * f.setup) if same else (0, 0)
        each = CAP_MARGIN * f.spent - setup
        ways = [s for s in ways if s[:n] == steps[:n]][:max(0, int((money - setup) / max(1, each)))]
        a = self.e.ask({"only": COST_FIELDS, "steps": steps[:n], "digest": "none", "tries": [{"steps": s[n:], "digest": "none", "max_ins": int(each + TRY_SLACK)} for s in ways]}, setup + 2 * (each + TRY_SLACK) * len(ways), self.end / self.e.budget) if ways else None
        if not a or a.get("stopped"):
            return [], a["spent"] if a else 0
        before = [{}] * n if "odd" not in a or not a["odd"] else a["steps"]
        return [(s, {**t, "steps": before + t["steps"]}) for s, t in zip(ways, a["tries"]) if t.get("ok") and whole(t)], a["spent"]

    def mend(self, job, money):
        target, f = job
        proof = PROOF_FACTOR * f.spent
        money = min(money - proof, REPAIR_SHARE * self.e.budget)
        now, paid, ways, n = math.inf, 0, mends(self.e.schema, f.program["steps"], f.odd) if f.odd else iter([f.program["steps"]]), 1
        while now:
            found, more = self.look(f, list(itertools.islice(ways, n)), money - paid)
            paid, n = paid + more, min(COPIES_PER_STATE, 2 * n)
            good = [(t["odd"], -c["max"], i) for i, (_, t) in enumerate(found) for c in [{**most_expensive(t), **most_expensive(t, True)}.get(target, NO_COST)] if t["odd"] < now and c["max"] >= f.cost / 2]
            if not good and more:
                continue
            if not good:
                break
            (now, _, i), n = min(good), 1
            steps, t = found[i]
            ways = mends(self.e.schema, steps, [i for i, s in enumerate(t["steps"]) if s.get("odd")])
        return (f.text, now), paid + proof * (not now)

    def repair(self):
        odd = self.e.finds(True)
        jobs = [(n, f) for n, l in worth_repairing(self.e).items() for f in {id(f): f for f in (l[0], min(l, key=lambda f: f.spent))}.values() if (PART_SEPARATOR in n or all(caller(u) != n or f.text != g.text for u, k in odd.items() if PART_SEPARATOR in u for g in k))]
        done = self.spend(self.e.budget - self.e.spent - closing(self.e), self.mend, jobs)
        fixed = {text for text, now in done if not now}
        self.odd = {n: int(l[0].cost) for n, l in unrepaired(self.e).items() if l[0].text not in fixed and n != caller(n) + PART_SEPARATOR + caller(n)}
        self.e.log(f"{len(fixed)} of {len(jobs)} programs with odd calls repaired, not repaired: {self.odd}, spent {self.e.spent:.3g}")

    def longer(self):
        expensive = {f.text: (t, f) for t, l in sorted(self.e.finds().items(), key=lambda x: x[1][0].cost) for f in l[:1] if f.rest}
        expensive = sorted(expensive.values(), key=lambda x: -x[1].cost)[:LONGER_FINDS]
        money = min(LONGER_SHARE * self.e.budget, self.e.budget - self.e.spent - closing(self.e))

        def go(job):
            i, (target, f) = job
            share, steps = money / 2 ** min(i + 1, len(expensive) - 1), f.program["steps"]
            left = share - COST_MARGIN * f.setup
            if left < f.spent - f.setup:
                return 0
            steps = [*steps[:-1], json.loads(f.rest)]
            a = self.e.ask({"steps": steps[:f.skip], "digest": "none", "only": COST_FIELDS, "tries": [{"steps": steps[f.skip:], "digest": "none", "max_ins": int(left)}]}, share, self.end / self.e.budget)
            c = most_expensive(a["tries"][0]).get(target, NO_COST) if a and a.get("tries") and a["tries"][0].get("ok") and not a["tries"][0].get("odd") else NO_COST
            if c["max"] <= f.cost:
                return 0
            self.e.note((target, False), Find(c["max"], a["spent"] - 1, until({"steps": steps, "digest": "none"}, {**c, "max_step": f.skip + c["max_step"]}), f.skip, f.setup, at=(f.skip + c["max_step"], c["max_at"]), other=c.get("other")))
            return 1
        better = sum(self.e.map(go, list(enumerate(expensive))))
        self.e.journal.read()
        if expensive:
            self.e.log(f"{len(expensive)} programs of runs that were cut off went on, {better} got more expensive, spent {self.e.spent:.3g}")

    def confirm(self):
        self.end = max(self.end, min(self.e.spent + closing(self.e), (1 + LATE_SHARE) * self.e.budget))
        new = new_ones(self.e)
        self.known = {t: l[0] for t, l in self.e.finds().items() if t not in new}
        claims, self.once = self.held(new)
        self.lucky(dict(claims))
        return claims

    def slowest(self, out, money):
        self.end = self.e.spent + money
        slow = self.e.slowest(out)
        return self.held({t: l for t, (l, _) in slow.items() if is_new(self.e, t, l[0])}, {t: least for t, (_, least) in slow.items()})[0]

    def behind(self, out, money):
        known = {t: f.cost for t, f in out.items()}
        finds = {t: l for t, l in self.e.finds(OUTSIDE).items() if l[0].cost > CLEARLY_MORE * known.get(t, 0)}
        self.end = self.e.spent + money

        def told(found, **more):
            return [{"target": target_name(t), "claim": f.ins, **measure.estimate(f, None), "seeds": f.seeds, "program": f.program, **({"with": f.inner} if f.inner else {}), **at_step(self.e.schema, f.program["steps"], f.at[0]), **more, **({"a": front[-1]} if front else {})}
                    for t, f in by_step(found).items() if f.cost > CLEARLY_MORE * known.get(t, 0) for front in [behind(self.e.schema, f.program["steps"], caller(t), f.at[0]) if more else ()]]
        claims = self.held(finds)[0] if finds else []
        needed, plain = {}, {}
        for (t, f), (without_it, least) in zip(claims, self.e.map(lambda claim: self.without_front(*claim), claims)):
            if least:
                needed[t] = f
            elif without_it and without_it.cost > CLEARLY_MORE * known.get(t, 0):
                plain[t] = [without_it]
        return [*told(needed, operator=True), *(told(dict(self.held(plain)[0])) if plain else ())]

    def without_front(self, t, f):
        steps = f.program["steps"]
        less, runs = without(steps, self.e.schema.outside), []
        for some in (steps, less):
            a = whole(self.e.ask({"steps": some, "digest": "none"}, CAP_MARGIN * f.spent + TRY_SLACK, self.end / self.e.budget))
            c = most_expensive(a).get(t) if a and not a.get("odd") else None
            runs.append((a, c, bool(c and a["steps"][c["max_step"]].get("refused"))))
        (old, _, refused_before), (new, c, refused_now) = runs
        if not old or not new:
            return None, False
        if not c or refused_now != refused_before or CLEARLY_MORE * c["max"] < f.cost:
            return None, True
        return Find(c["max"], new["spent"], {"steps": less, "digest": "none"}, at=(c["max_step"], c["max_at"]), other=c.get("other")), False

    def held(self, finds, least={}):
        left, seen, claims, rest, once = shared_first(finds), {}, [], {}, {}
        while left:
            expensive = sorted(left, key=lambda c: -left[c][0].cost)
            heads, _ = together((left[c][0] for c in expensive if left[c][0].text not in seen), (self.end - self.e.spent) / 2)
            seen.update(self.again(heads.values()))
            for c in expensive:
                f = left[c][0]
                k = f.text
                if k not in seen and heads:
                    continue
                again = lowest(seen.get(k, ()), c)
                new, held = f.again(again), sum(v >= least.get(c, HOLDING_SHARE * f.cost) for v in again["seeds"])
                if held == len(CONFIRM_SEEDS):
                    claims.append((c, new))
                    del left[c]
                    continue
                if held and new.cost > rest.get(c, NO_FIND).cost:
                    rest[c] = new
                elif k in seen and not held and f.cost > once.get(c, NO_FIND).cost:
                    once[c] = new._replace(cost=f.cost)
                if len(left[c]) > 1:
                    left[c].pop(0)
                else:
                    del left[c]
        claims += [(c, f) for c, f in rest.items() if c not in dict(claims)]
        return sorted(claims, key=lambda t: -t[1].cost), once

    def lucky(self, claims):
        self.once = {c: f for c, f in self.once.items() if f.cost > max(LEAST_FIND_COST, CLEARLY_MORE * claims.get(c, NO_FIND).cost)}
        moved = self.again(together(self.once.values(), self.end - self.e.spent)[0].values(), (0,)) if self.once else {}
        self.once = {c: {"costs": f.seeds, "only": "seed" if lowest(moved[f.text], c)["max"] >= HOLDING_SHARE * f.cost else "memory layout", "program": f.program} for c, f in self.once.items() if f.text in moved}
        if self.once:
            self.e.log("held only once: " + ", ".join(f"{c} {x['costs']} (one {x['only']})" for c, x in self.once.items()))

    def shorten(self, job, money):
        target, f = job
        steps, paid = f.program["steps"], 0

        def without(size, chunks):
            return [s for i, s in enumerate(steps) if (i - pos) // size not in chunks]

        def fine(size, sets):
            nonlocal paid
            ways = [without(size, chunks) for chunks in sets]
            found, more = self.look(g, ways, money - paid)
            paid += more
            return [(chunks, s, t["spent"]) for chunks, w in zip(sets, ways) for s, t in found if s is w and s and fair(t) and most_expensive(t).get(target, NO_COST)["max"] >= KEPT_COST_SHARE * f.cost], more

        spent = f.spent
        for g in (f, f._replace(skip=0, setup=0)) if f.skip else (f,):
            pos, size = g.skip, max(1, len(steps) - g.skip) // 2
            while size:
                good, more = fine(size, [{k} for k in range(math.ceil((len(steps) - pos) / size))])
                if len(good) > 1:
                    every = [min(chunks) for chunks, *_ in good]
                    good += fine(size, [set(every), set(every[::2]), set(every[1::2])])[0]
                if good:
                    _, steps, own = max(good, key=lambda t: len(t[0]))
                    spent = g.setup + own
                size = 0 if not more else size if good and len(steps) - pos > size else size // 2
        return (f, Find(f.cost, spent, {"steps": steps, "digest": "none"}, other=f.other)), paid

    def label(self, rows):
        start, wanted, exe = self.e.spent, collections.defaultdict(list), "worker_full"
        for t, f in rows:
            if f.ins >= places.LEAST_LABEL_COST and f.at:
                wanted[f.text].append((t, f))

        def one(group):
            group = [f for f, _ in group.values() if all(g.at[0] >= f.skip for _, g in wanted[f.text])]
            if not group:
                return []
            first = group[0]
            asked = [[places.wanted("" if PART_SEPARATOR in t else untimed(t), (g.at[0] - f.skip, g.at[1]), g.ins) for t, g in wanted[f.text]] for f in group]
            tries = [{"steps": f.program["steps"][f.skip:], "digest": "none", "only": ["places"], "places": w, "max_ins": int(3 * (f.spent - f.setup) + STATE_SLACK)} for f, w in zip(group, asked)]
            self.e.renew(exe)
            a = self.e.ask({"steps": first.program["steps"][:first.skip], "digest": "none", "only": ["places"], "tries": tries}, LOOSE_CAP_MARGIN * first.setup + sum(t["max_ins"] for t in tries), math.inf, exe)
            return [(t, f.text, places.shares(x, str(self.e.folder / exe))) for f, b in zip(group, a["tries"]) for (t, _), x in zip(wanted[f.text], b.get("places", ())) if x] if whole(a) else []

        heads, _ = together(sorted((l[0][1] for l in wanted.values()), key=lambda f: -f.cost), LABEL_SHARE * self.e.budget)
        found = {(t, text): w for l in self.e.map(one, spread(heads.values(), self.e.jobs)) for t, text, w in l}
        self.e.log(f"{len(found)} of {sum(map(len, wanted.values()))} results have their places, spent {self.e.spent - start:.3g} more")
        return found

    def beside(self, rows, where, listed=(), known=()):
        mine, names = collections.defaultdict(list), {(f.text, f.cost): t for t, f in self.known.items()}
        for d in known:
            mine[caller(untimed(d["target"]).split(":", 1)[-1]), bool(d.get("operator"))].append(d.get("places") or {})
        for t, f in rows:
            mine[caller(untimed(t)), marked(self.e, f)].append(where.get((t, f.text), {}))
        more = []
        for (t, before, *_), f in sorted([*(((t, ""), f) for t, f in dict(listed).items()), *self.e.seen.items()], key=lambda x: -x[1].cost):
            w = where.get((t, f.text))
            if w and all(places.common(w, x) < places.SAME_CAUSE_SHARE for x in mine[caller(t), marked(self.e, f)]):
                mine[caller(t), marked(self.e, f)].append(w)
                more.append((t, before, f, w))
        runs = self.again(together([f for _, _, f, _ in more], BESIDE_SHARE * self.e.budget)[0].values()) if more else {}
        out = []
        for t, before, f, w in more:
            again = lowest(runs.get(f.text, ()), names.get((f.text, f.cost), t))
            if f.text in runs and again["max"] >= HOLDING_SHARE * f.cost:
                out.append((t, before, f.again(again), w))
        self.e.log(f"{len(self.e.seen)} finds seen, {len(more)} of them with a cause that the results of their call do not have, {len(out)} held")
        return out

    def shorter(self, out):
        jobs = [(t, f) for t, f in ((t, out[t]) for t in most_expensive_steps(out)) if f.cost > NEGLIGIBLE_COST and len(f.program["steps"]) > 1 and (PART_SEPARATOR in t or all(caller(u) != t or g.text != f.text for u, g in out.items() if PART_SEPARATOR in u))]
        done = [(old, new) for old, new in self.spend(min(SHORTEN_SHARE * self.e.budget, (self.e.budget - self.e.spent) / 2), self.shorten, jobs) if len(new.program["steps"]) < len(old.program["steps"])]
        seen = self.again(together([new for _, new in done], (self.end - self.e.spent) / 2)[0].values())
        for t, f in out.items():
            for old, new in done:
                c = lowest(seen.get(new.text, ()), t)
                if old.text == f.text and c["max"] >= 0.98 * KEPT_COST_SHARE * f.cost and len(new.program["steps"]) < len(out[t].program["steps"]):
                    out[t] = new._replace(cost=c["max"], inner=c.get("with"), seeds=[f.cost, *c["seeds"]], at=c.get("at", ()), other=c.get("other"))
        self.e.log(f"{len(done)} programs made shorter, spent {self.e.spent:.3g}")

    def improve(self, target, found, money):
        cost, spent, steps, stop = found.cost, found.spent, found.program["steps"], self.e.spent + money

        def tries(moves, cap):
            room = int((stop - self.e.spent) / max(min(cap, LOOSE_CAP_MARGIN * spent), 1))
            made = [grown(steps, p, f) for p, f in moves[: max(0, room)]]

            def cost(s):
                a = fair(self.e.ask({"only": COST_FIELDS, "steps": s, "digest": "none"}, cap))
                return a and (most_expensive(a).get(target, NO_COST)["max"], a["spent"])
            return [(*c, s) for s, c in zip(made, self.e.map(cost, made)) if c]

        while self.e.spent < stop:
            alone = [(p,) for p in walk(steps)]
            same = collections.defaultdict(list)
            for (p,) in alone:
                same[at(steps, p).get("n", 1)].append(p)
            alone += [tuple(l) for n, l in same.items() if n > 1 and len(l) > 1]
            cheaper = [t for t in tries([(p, f) for p in alone if at(steps, p[0]).get("n", 1) > 1 for f in (1e-9, 0.125, 0.5)], 1.2 * spent + 1e6) if t[0] >= KEPT_COST_SHARE * cost and t[1] < 0.9 * spent]
            if cheaper:
                cost, spent, steps = min(cheaper, key=lambda t: t[1])
            more = [t for t in tries([(p, 2) for p in alone], max(4 * spent, 2e8)) if t[0] > SLIGHTLY_MORE * cost]
            if more:
                cost, spent, steps = max(more, key=lambda t: t[0])
            elif not cheaper:
                break
        return Find(cost, spent, {"steps": steps, "digest": "none"})


def most_expensive_steps(out):
    return [t for t in out if PART_SEPARATOR not in t or t == max((u for u in out if PART_SEPARATOR in u and caller(u) == caller(t)), key=lambda u: out[u].cost)]


def by_step(out):
    own, steps = {t: f for t, f in out.items() if PART_SEPARATOR not in t}, collections.defaultdict(dict)
    for t, f in out.items():
        if PART_SEPARATOR in t:
            steps[caller(t)][t] = f
    for n, l in steps.items():
        t = n + PART_SEPARATOR + n
        if n in own and own[n].cost > l.get(t, NO_FIND).cost:
            l[t] = own[n]._replace(inner={n: own[n].cost})
        first, *more = sorted(l, key=lambda t: -l[t].cost)
        kept = shown({t: f.cost for t, f in l.items()})
        own.update({n + PART_SEPARATOR: l[first], **{t: l[t] for t in more if t != n + PART_SEPARATOR + n and t in kept}})
    return own


def cause_name(r):
    n, inside = untimed(r["target"]) if by_time(r["target"]) else r["target"].split(":", 1)[1], r.get("with")
    part = max(inside, key=inside.get) if inside else n.split(PART_SEPARATOR)[-1]
    return caller(n), part


def slower_ones(rows):
    known = collections.Counter()
    for r in rows:
        if not by_time(r["target"]):
            known |= collections.Counter({cause_name(r): r.get("estimate", r["claim"])})
    least = least_time(r.get("estimate", r["claim"]) for r in rows if not by_time(r["target"]))
    return [r for r in rows if not by_time(r["target"]) or r["estimate"] > max(least, LEAST_TIME_LEAD * known[cause_name(r)], LEAST_TIME_LEAD * known[2 * cause_name(r)[1:]])]


def drawn(schema, seed):
    r, name = random.Random(f"setting/{seed}"), sorted(schema.settings)[seed % len(schema.settings)]
    value = lambda lo, hi: min(hi, lo - 1 + round((hi - lo + 1) ** r.random()))
    return [{"c": name, "a": {a["name"]: [v] if a["kind"] == "list" else v for a in schema.calls[name]["args"] for v in [r.randint(*bounds(a)) if a.get("options") else value(a["lo"], a["hi"])]}}]


def needs_front(schema, r):
    return bool(r.get("operator")) and r.get("a") in schema.outside


def more_expensive(new, old):
    slow, plain, parts = [r["target"] for r in slower_ones([*old, *new]) if r in new], {}, collections.Counter()
    for r in old:
        plain[r["target"]] = max(plain.get(r["target"], 0), r["claim"])
        parts |= collections.Counter(r.get("with") or {caller(r["target"][5:]): r["claim"]})
    for r in new:
        if by_time(r["target"]):
            if r["target"] in slow and r["estimate"] > LEAST_TIME_LEAD * max((x["estimate"] for x in old if x["target"] == r["target"]), default=0):
                yield r
            continue
        part = r["target"][5:].split(PART_SEPARATOR)[-1]
        now, had = (r["claim"], plain[r["target"]]) if r["target"] in plain else (r.get("with", {}).get(part, r["claim"]), parts[part])
        if r["claim"] > LEAST_FIND_COST and now > CLEARLY_MORE * had:
            yield r


def in_one_piece(path, text):
    new = Path(f"{path}.new")
    new.write_text(text)
    new.replace(path)


def find(folder, seed, budget, jobs, log, groups=False, save=lambda best: None, given=(), label=False, leave=(), crossing=PAIRS_SHARE, timed=True, compared=False):
    schema = Schema(json.loads((folder / "schema.json").read_text()))
    if not schema.settings:
        return search(folder, seed, budget, jobs, log, groups, save, given, label, leave, crossing, timed, compared)
    out = search(folder, seed, (1 - SETTING_SHARE) * budget, jobs, log, groups, save, given, label, leave, crossing, timed, compared)
    setting = drawn(schema, seed)
    log(f"the rest of the budget with {json.dumps(setting)}")
    more = search(folder, seed, SETTING_SHARE * budget, jobs, log, groups, label=label, leave=leave, crossing=crossing, timed=timed, compared=compared, setting=setting)
    if compared:
        out["learned"] += [row for row in more["learned"] if row not in out["learned"]]
    for r in list(more_expensive(more["results"], [*(r for r in out["results"] if not needs_front(schema, r)), *out.get("unconfirmed", ())])):
        if state := (r.get("measured") or {}).get("state"):
            state["steps"] += len(setting)
        out["results"].append({**r, **({"step": r["step"] + len(setting)} if "step" in r else {}), "program": {**r["program"], "steps": [*setting, *r["program"]["steps"]]}, "settings": sorted(set().union(*map(names, setting)))})
    if peaks := heap.largest([*out.get("peaks", ()), *({**p, **({"step": p["step"] + len(setting)} if "step" in p else {}), "program": {**p["program"], "steps": [*setting, *p["program"]["steps"]]}, "settings": sorted(set().union(*map(names, setting)))} for p in more.get("peaks", ()))]):
        out["peaks"] = peaks
    return {**out, "budget_ins": int(budget), "spent": out["spent"] + more["spent"], "results": sorted(out["results"], key=lambda r: -r["claim"])}


def search(folder, seed, budget, jobs, log, groups=False, save=lambda best: None, given=(), label=False, leave=(), crossing=PAIRS_SHARE, timed=True, compared=False, setting=()):
    e = Engine(folder, budget, jobs, log, setting)
    e.known, e.known_inside = (known_costs(d for d in known_finds(bool(setting)) if bool(d.get("operator")) == inside) for inside in (False, True))
    ctl = Budget(e, max_ins=None, phases=("search", "begin", "explore", "fill", "between", "pairs", "alone", "carry", "levels", "combine", "finish", "improve", "slowest", "behind", "label", "places", "measure", "waiting"))
    since = ctl.clock()
    try:
        with ctl.phase("search", ins=budget):
            e.check_seeds()
            near = Combine(e, seed)
            initial_forms, initial_finds = [], {}
            if "begin" not in leave:
                with ctl.phase("begin"):
                    begun = near.begin(BEGIN_SHARE * budget)
                with ctl.phase("explore", ins=EXPLORE_SHARE * budget):
                    initial_forms, initial_finds = shapes.explore(e, EXPLORE_SHARE * budget, seed, log)
                for call, f in ((call, f) for call, l in begun.items() for f in l):
                    e.keep(call, f, initial_finds)
            s = Search(e, seed, groups, save, leave, compared)
            with ctl.phase("fill"):
                s.prepare()
            with ctl.phase("between", ins=COST_GUESS_MARGIN * between.BETWEEN_SHARE * budget):
                one_call_between = between.Between(e, log)
                one_call_between.run([between.filled(e.schema, f) for f in s.fills if isinstance(f, fill.Way)], between.BETWEEN_SHARE * budget)
            crossed = False
            if crossing and (kinds := s.one_state_of_each_kind()):
                with ctl.phase("pairs", ins=crossing * budget):
                    crossed = pairs.cross_states(e, kinds, crossing * budget, log, found=initial_forms)
            if "alone" not in leave and not crossed:
                with ctl.phase("alone", ins=PLAIN_SHARE * budget):
                    pairs.cross_states(e, s.fallback_states(), PLAIN_SHARE * budget, log, found=initial_forms, include_pairs=bool(crossing))
            if given:
                with ctl.phase("carry"):
                    s.carry(given, initial_finds)

            def run_combine():
                with ctl.phase("between", ins=COST_GUESS_MARGIN * between.BETWEEN_SHARE * budget):
                    one_call_between.run(between.heads(e), between.BETWEEN_SHARE * budget)
                if "combine" not in leave:
                    with ctl.phase("combine"):
                        combine(e, near, initial_finds, leave, COMBINE_SHARE if given and e.schema.taken else -math.inf)
                else:
                    combine(e, near, initial_finds, leave)

            if "levels" in leave:
                run_combine()
            else:
                with ctl.phase("levels"):
                    s.search(run_combine)
        e.forget()
        f = Finish(e)
        finish_top = CAP_MARGIN * max(f.end, (1 + LATE_SHARE) * budget)
        with ctl.phase("finish", ins=max(0.0, finish_top - e.spent)):
            f.repair()
            f.longer()
            claims = f.confirm()
            out, done = dict(claims), []
            f.shorter(out)
            every = {**f.known, **out}
            programs = {d["program"] for d in known_finds(bool(setting))}
            first = sorted((t for t in most_expensive_steps(every) if t in out or named(every[t].program["steps"]) not in programs), key=lambda t: t not in out)
            for i, target in enumerate(first):
                old, left = every[target], 0.98 * budget - e.spent
                if old.cost > NEGLIGIBLE_COST and left > 0 and old.text not in done and (target != caller(target) + PART_SEPARATOR + caller(target) or old.cost > every.get(caller(target), NO_FIND).cost):
                    with ctl.phase("improve", ins=max(0.0, budget - e.spent)):
                        new = f.improve(target, old, left / (len(first) - i))
                    if new.cost > SLIGHTLY_MORE * old.cost and (target in out or is_new(e, target if PART_SEPARATOR not in target else caller(target) + PART_SEPARATOR, new)):
                        (again,) = f.again(together([new])[0].values()).values()
                        for t, c in [(t, lowest(again, t)) for t in every if (t in out or t == target) and (t == target or all(t in a for a in again))]:
                            if c["max"] > max(every[t].cost, HOLDING_SHARE * new.cost * (t == target)):
                                every[t] = out[t] = new._replace(cost=c["max"], inner=c.get("with"), seeds=[new.cost if t == target else c["max"], *c["seeds"]], at=c.get("at", ()), other=c.get("other"))
                    done.append(every[target].text)
        listed = {**f.known, **out}
        out = by_step(listed)
        known, out = {t: x for t, x in out.items() if not x.seeds}, {t: x for t, x in out.items() if x.seeds}
        if f.known:
            log(f"{len(f.known)} finds aren't clearly more expensive than what is known, not confirmed")
        spent = e.spent
        log(f"{len(out)} calls, {e.runs} programs, spent {spent:.3g}")
        slow_money = max(measure.LEAST_MEASURE_BUDGET, SLOWEST_SHARE * budget)
        if e.slowest(listed):
            with ctl.phase("slowest", ins=max(RETRY_CAP_FACTOR * CAP_MARGIN * slow_money, CAP_MARGIN * (e.spent + slow_money) - e.spent)):
                slow = f.slowest(listed, slow_money)
        else:
            f.end = e.spent + slow_money
            slow = []
        log(f"{len(slow)} programs that are slow by estimate held, spent {e.spent - spent:.3g} more")
        front = []
        if not setting and e.finds(OUTSIDE):
            with ctl.phase("behind", ins=BEHIND_SHARE * budget):
                front = f.behind(listed, BEHIND_SHARE * budget)
            log(f"{len(front)} finds held behind calls that nobody outside can bring about")
        rows = sorted([*out.items(), *slow], key=lambda t: -t[1].ins)
        where, others = {}, []
        label_rows = [*rows, *known.items(), *((t, x) for (t, *_), x in e.seen.items())]
        if label and any(x.ins >= places.LEAST_LABEL_COST and x.at for _, x in label_rows):
            with ctl.phase("label"):
                with ctl.phase("places", seconds=PLACES_TIME_SHARE * (ctl.clock() - since)):
                    where = f.label(label_rows)
                f.end = max(f.end, e.spent + 2 * BESIDE_SHARE * budget)
                others = f.beside(rows, where, known, known_finds(bool(setting)))
                known = {t: x for t, x in known.items() if (t, x.text) not in {(t, x.text) for t, _, x, _ in others}}
        rows = [*((t, "", x) for t, x in rows), *((t, before, x) for t, before, x, _ in others)]
        spent = e.spent
        some = sorted((i for i, (*_, x) in enumerate(rows) if x.ins >= NEGLIGIBLE_COST), key=lambda i: -rows[i][2].time) if timed else []
        measure_money = max(measure.LEAST_MEASURE_BUDGET, measure.MEASURE_SHARE * budget)
        if some:
            with ctl.phase("measure", ins=measure_money):
                more = dict(zip(some, measure.measured(e, [(rows[i][0], rows[i][2].program, LOOSE_CAP_MARGIN * rows[i][2].spent + TRY_SLACK) for i in some], spent + measure_money)))
        else:
            more = {}
        peaks = heap.highest(more[i] for i in some)
        log(f"{'measured the most expensive' if timed else 'no times'}, spent {e.spent - spent:.3g} more; {e.told()}")
        spent = e.spent
        late = [i for i, (*_, x) in enumerate(rows) if x.time >= CAUSE_COST]
        wait_money = max(measure.LEAST_MEASURE_BUDGET, waiting.WAITING_SHARE * budget)
        if late:
            with ctl.phase("waiting", ins=wait_money):
                slowly, wait = waiting.slower_by_steps(e, [(rows[i][0], rows[i][2].program, LOOSE_CAP_MARGIN * rows[i][2].spent + TRY_SLACK) for i in late], wait_money)
        else:
            slowly, wait = {}, 0
        slowly = {late[k]: x for k, x in slowly.items()}
        log(f"{wait} of {len(late)} expensive finds wait, {len(slowly)} of them ran again with the wait in small steps, spent {e.spent - spent:.3g} more")
        variants = near.alternatives()
        log(ctl.summary())
        results = [{"target": target_name(t), **({"a": before} if before else {}), "claim": x.ins, **measure.estimate(x, m), "seeds": x.seeds, "program": x.program, **(at_step(e.schema, x.program["steps"], x.at[0]) if x.at else {}), **({"with": x.inner} if x.inner else {}), **({"places": where[t, x.text]} if (t, x.text) in where else {}), **({"measured": m} if m else {}), **({"in_small_steps": slowly[i]} if i in slowly else {})}
                   for i, (t, before, x) in enumerate(rows) for m in [more.get(i)]]
        as_known = [{"target": target_name(t), "claim": x.ins, **measure.estimate(x, None), "known": known_cost(e, t, x), "program": x.program} for t, x in known.items()]
        return {"component": e.schema.raw["component"], "seed": seed, "budget_ins": int(budget), "spent": int(e.spent), "odd": f.odd, "held_once": f.once, **({"learned": s.source.learned()} if compared else {}), **({"on": on} if (on := e.on) else {}),
                "variants": [{"target": ("step:" if PART_SEPARATOR in t else "call:") + t, "claim": cost, "program": p} for t, cost, p in variants],
                **({"unconfirmed": as_known} if as_known else {}), **({"peaks": peaks} if peaks else {}),
                "results": [*(r for r in slower_ones([*as_known, *results]) if "known" not in r), *front]}
    finally:
        e.close()


def main():
    ap = argparse.ArgumentParser(prog="find")
    ap.add_argument("component", help="name of the adapter")
    ap.add_argument("--src", default="", help="source tree to build from, in place of the usual one")
    ap.add_argument("--adapter", help="folder of a worker that is built already")
    ap.add_argument("--seed", type=int, default=1, help="what is drawn at random; another seed finds other things")
    ap.add_argument("--budget", type=float, default=DEFAULT_BUDGET, help="instructions to spend")
    ap.add_argument("--jobs", type=int, default=min(48, os.cpu_count() or 1), help="processes")
    ap.add_argument("--groups", action="store_true", help="linked objects in every phase, not only where states are changed")
    ap.add_argument("--from", nargs="+", default=[], dest="given", help="results of components inside this one, or a file of saved programs, to begin with their states")
    ap.add_argument("--places", action="store_true", help="group the results by cause: where in the code the work is done")
    ap.add_argument("--untimed", action="store_true", help="instructions only, for development")
    ap.add_argument("--pairs", type=float, default=PAIRS_SHARE, help="the share of the budget for pairs of calls behind the fullest states, in place of every call alone; 0 for that")
    ap.add_argument("--leave", nargs="+", default=[], choices=SEARCH_PHASES, help="phases to leave out, to see what they bring")
    ap.add_argument("--compared", action="store_true", help="begin with numbers that fit what the code compares them with, in place of programs drawn at random; builds worker_cmp")
    ap.add_argument("--out", help="file for the results")
    a = ap.parse_args()
    root = place("out")
    folder = Path(a.adapter) if a.adapter else replay.build(a.component, a.src, root)
    if a.compared:
        replay.build_in(folder, a.component, a.src, "--compared")
    start = time.time()
    out = Path(a.out) if a.out else root / f"{a.component}.{a.seed}.json"
    res = find(folder, a.seed, a.budget, a.jobs, lambda m: print(f"[{time.time() - start:.0f}s] {m}", file=sys.stderr, flush=True), a.groups, lambda best: in_one_piece(Path(f"{out}.part"), json.dumps(best)), a.given, a.places, a.leave, a.pairs, not a.untimed, a.compared)
    out.write_text(json.dumps(res))
    Path(f"{out}.part").unlink(missing_ok=True)
    known, schema = collections.Counter(), Schema(json.loads((folder / "schema.json").read_text()))
    for _, d in replay.load([a.component]):
        for t, v in d["costs"].items():
            k = t, bool(set().union(*map(names, d["program"]["steps"])) & schema.settings)
            known[k] = max(known[k], v)
    if "on" in res:
        print("found with " + ", ".join(res["on"]))
    for r in res["results"]:
        t = r["target"][5:]
        if by_time(r["target"]):
            print(f"{t:32} {r['claim']:>15,}  by time {r['estimate']:>15,}  the slowest")
        elif r["claim"] >= NEGLIGIBLE_COST and "with" in r:
            print(f"{t:32} {r['claim']:>15,}  in one step: " + ", ".join(f"{n} {v:,}" for n, v in sorted(r["with"].items(), key=lambda x: -x[1])))
        elif r["claim"] >= NEGLIGIBLE_COST:
            had = known[t, "settings" in r]
            mark = "NEW HIGH" if not needs_front(schema, r) and r["claim"] > replay.SLOWER_FACTOR * had else ""
            print(f"{t:32} {r['claim']:>15,}  saved {had:>15,}  {mark}")
        if r["claim"] >= NEGLIGIBLE_COST:
            spread = f"with {len(r['seeds'])} seeds {min(r['seeds']):,} to {max(r['seeds']):,}"
            print(" " * 8 + "; ".join([spread, *(["with the setting " + ", ".join(r["settings"])] if "settings" in r else []), *([f"after {r['a']}, which nobody outside can bring about" if needs_front(schema, r) else "inside a call that nobody outside can bring about"] if r.get("operator") else []), *([measure.told(r["measured"])] if "measured" in r else [])]))
        if r["claim"] >= NEGLIGIBLE_COST and "in_small_steps" in r:
            print(" " * 8 + waiting.shown(r["in_small_steps"]))
    for r in res.get("unconfirmed", ()):
        print(f"{r['target'][5:]:32} {r['claim']:>15,}  known {r['known']:>15,.0f}  not confirmed")
    if a.places:
        print(*places.listed(res["results"]), sep="\n")
    for t, x in res["held_once"].items():
        print(f"{t} does not count, it was expensive in one {x['only']} of {len(x['costs'])}: {', '.join(f'{v:,}' for v in x['costs'])}")
    print(*measure.loaded([r.get("measured") for r in res["results"]]), *heap.told(lambda: heap.peaks_told(res.get("peaks", ()), schema.sent)), sep="\n")
    print(f"programs in {out}")


if __name__ == "__main__":
    main()
