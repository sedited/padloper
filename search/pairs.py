from __future__ import annotations

import argparse
import collections
import functools
import itertools
import json
import math
import os
import sys
import time
from pathlib import Path

import shapes
from engine import COST_FIELDS, COST_GUESS_MARGIN, COST_MARGIN, LARGEST_BATCH_DIVISOR, PART_SEPARATOR, SHORT_RUN_CAP, TRY_SLACK, UNLIMITED_BUDGET, Engine, caller, causes, counts, estimated_time, in_turns, is_plain_list, kept_counts, long_lists, named, refused
from steps import arg_variants, count, finished, is_object, maker_shapes, pair_by_operator, settings, text, wait_steps

PAIR_FIELDS = [*COST_FIELDS, "sent", "ret"]
FIRST_CALL_CAP, SECOND_CALL_CAP, LIGHT_CALL_COST = 2e10, 5e9, 1e7
EXPENSIVE_PAIRS_BUDGET, CONFIRM_BUDGET = 2e11, 1e11
FIRST_CALLS_SHARE, LIGHT_PAIRS_SHARE, RUNNING_FORMS_SHARE = 0.35, 0.45, 0.05
LEAST_RISE, LEAST_RISE_SHARE, TABLE_ROWS = 1000, 0.01, 60
# a run may spend as much again beside the measured calls
BESIDE_FACTOR = 2
LOOKS_IN_MONEY = 20
REPEATS, PAIRS_PER_ASK, CALLS_PER_ASK = 16, 4, 8
FREE_NUMBERS, SECOND_CALL_OFFSET, COUNTED_NUMBERS = 200, 100, 1 << 21


def leaves(steps, above=()):
    for z in steps:
        if "s" in z:
            yield from leaves(z["s"], (*above, z.get("n", 1)))
        else:
            yield (*above, z.get("n", 1)), z


def numbers(levels, v):
    if isinstance(v, int):
        return {v}
    out = {0}
    for k, n in zip(v.get("k", ()), levels):
        if k:
            out = {x + k * i for x in out for i in range(min(n, COUNTED_NUMBERS // len(out)))}
    return {v.get("b", 0) + (x % v["m"] if v.get("m") else x) for x in out}


class ObjectNumbers:
    def __init__(self, schema, steps):
        used, self.ways = collections.defaultdict(set), collections.defaultdict(list)
        for levels, z in leaves(steps):
            for a in schema.calls[z["c"]]["args"]:
                v = z["a"].get(a["name"])
                if v is None or not is_object(a):
                    continue
                if a["kind"] != "list":
                    used[a["of"]] |= numbers(levels, v)
                    self.ways[a["of"]].append((levels, v))
                elif isinstance(v, list):
                    used[a["of"]] |= {x for x in v if isinstance(x, int)}
                else:
                    one = {k: x for k, x in v.items() if k not in "ne"}
                    for i in {0, v.get("n", 0) - 1} if v.get("n") else ():
                        used[a["of"]] |= numbers(levels, {**one, "b": v.get("b", 0) + i * v.get("e", 0)})
        self.used = {q: sorted(x) for q, x in used.items()}
        self.top = dict(schema.top)
        self.free = {q: self.first_free(self.used.get(q, []), top) for q, top in schema.top.items()}

    def apart(self, q, want):
        top = self.top.get(q, want)
        return min(want, max(1, (top - self.free[q]) // 2)) if want > 0 and top >= self.free[q] + 2 else want

    @staticmethod
    def first_free(used, top):
        gap = min(FREE_NUMBERS, max(1, (top + 1) // 4))
        inside = [x for x in used if x <= top]
        for a, b in zip([*reversed(inside), -1], [top + 1, *reversed(inside)]):
            if b - a > gap:
                return a + 1
        return used[-1] + 1 if used else 0

    def old(self, q, i):
        l = self.used.get(q)
        return l[i % len(l)] if l else None

    def new(self, q, i):
        return self.free[q] + i

    def all(self, q, longest):
        l = self.used.get(q)
        return {"b": l[0], "k": [0], "n": longest, "e": functools.reduce(math.gcd, (b - a for a, b in zip(l, l[1:])), 0) or 1} if l else None

    def groups(self, q, longest):
        for levels, v in self.ways.get(q, ()):
            if isinstance(v, dict) and sum(n > 1 for n in levels) > 1 and v.get("k") and v["k"][0] and levels[0] > 1:
                return {"b": v.get("b", 0), "k": [0], "n": min(longest, levels[0]), "e": v["k"][0]}
        return None


class Form:
    def __init__(self, name, call, args, make, own, key, simple=False):
        self.simple = simple
        self.name, self.call, self.args, self.make, self.own, self.keys = name, call, args, list(make), own, [key]

    @property
    def steps(self):
        return [*self.make, {"c": self.call, "a": self.args}]


def forms(schema, state, missing, apart=0, given=None):
    out, shapes = {}, {b: a for b, a in reversed(maker_shapes(schema))}
    every = collections.defaultdict(list)
    for b, a in maker_shapes(schema):
        every[b].append(a)
    maker = {schema.calls[b]["args"][0]["of"]: b for b in reversed(schema.build)}

    def made(q, numbers, shape=None, n=1, building=()):
        b = maker[q]
        pre, args = [], {}
        for a in schema.calls[b]["args"][1:]:
            v = (shape or shapes[b])[a["name"]]
            if is_object(a):
                off = state.apart(a["of"], 50)
                if a["kind"] != "list":
                    old = state.old(a["of"], 0)
                    if old is not None:
                        v = old
                    else:
                        v = state.new(a["of"], off)
                        if a["of"] in maker and a["of"] not in (*building, q):
                            pre += made(a["of"], v, None, 1, (*building, q))
                elif a["of"] in schema.owned:
                    v = []
                else:
                    v = {"b": state.new(a["of"], off), "k": [1], "n": 1} if v["n"] == 1 else {**v, "b": state.new(a["of"], off), "k": [v["n"]]}
            args[a["name"]] = v
        return [*pre, {"c": b, "n": n, "a": {schema.calls[b]["args"][0]["name"]: {"b": numbers, "k": [1]}, **args}}]

    def add(name, call, how, change=None, shape=None, twin=None):
        seen, taken, args, make, own = collections.Counter(), collections.Counter(), {}, [], collections.Counter()
        for a in schema.calls[call]["args"]:
            low = 0 if a.get("options") else a["lo"]
            if not is_object(a):
                args[a["name"]] = [low] if a["kind"] == "list" else low
                continue
            q, kind = a["of"], how.get(a["name"], how["list" if a["kind"] == "list" else "id"])
            if kind == "given" and q not in given:
                kind = "old"
            i = seen[q]
            seen[q] += 1
            if kind == "empty":
                args[a["name"]] = []
                continue
            if kind == "groups" and not state.groups(q, a["max_len"]):
                return
            if kind in ("all", "groups", "many"):
                off = state.apart(q, apart) if apart else 0
                v = getattr(state, kind)(q, a["max_len"]) if kind != "many" else {"b": state.new(q, off), "k": [0], "n": a["max_len"], "e": 1}
                if v is None:
                    missing[call].add(q)
                    return
                if kind == "many":
                    own[q] += a["max_len"]
                if kind == "many" and q in maker:
                    make.extend(made(q, state.new(q, off), shape, a["max_len"]))
                args[a["name"]] = v
                continue
            if kind == "last":
                v = state.old(q, -1 - i)
            elif kind == "given":
                v = given[q][1] - taken[q]
                taken[q] += 1
                if v < given[q][0]:
                    kind = "new"
            if kind == "each given":
                args[a["name"]] = {"b": given[q][0], "k": [0], "n": min(a["max_len"], given[q][1] - given[q][0] + 1), "e": 1}
                continue
            if kind in ("last", "given"):
                pass
            elif kind == "new":
                v = state.new(q, (state.apart(q, apart) if apart else 0) + i)
                own[q] += 1
                if q in maker:
                    make.extend(made(q, v, shape))
            else:
                v = state.old(q, i)
            if v is None and kind == "old" and q not in maker:
                v = state.new(q, (state.apart(q, apart) if apart else 0) + i)
                own[q] += 1
            if v is None:
                missing[call].add(q)
                return
            args[a["name"]] = [v] if a["kind"] == "list" else v
        args.update(change or {})
        key, new = twin or (call, text(how), text(change or {})), text([make, call, args])
        if new in out:
            out[new].keys.append(key)
            for q, c in own.items():
                out[new].own[q] = max(out[new].own[q], c)
        else:
            out[new] = Form(name, call, args, make, own, key, shape is None and (not change or sum(not is_object(a) for a in schema.calls[call]["args"]) == 1))

    for call, c in schema.calls.items():
        if c.get("auto") or call in schema.build or call in schema.settings or c.get("finish"):
            continue
        plain = [(" " + " ".join(f"{k}={v[0] if isinstance(v, list) else v}" for k, v in ch.items()) if ch else "", ch) for ch in arg_variants(schema, call)]
        plain += [(f" {a['name']}={text(v)}", {a["name"]: v}) for a in c["args"] for v in (long_lists(a) if is_plain_list(a) else ()) if v["n"] == a["max_len"]]
        objects = [a for a in c["args"] if is_object(a)]
        if given is not None:
            lists = [a for a in objects if a["kind"] == "list"]
            for q in sorted({a["of"] for a in objects} & set(given)):
                ids, own = [a["name"] for a in objects if a["kind"] != "list" and a["of"] == q], [a for a in lists if a["of"] == q]
                new = (call, text({"id": "new", "list": "empty"}))
                for what, change in plain:
                    if ids:
                        add(f"{call}{what} (the {q} just made)", call, {"id": "new", "list": "empty", **dict.fromkeys(ids, "given")}, change, twin=(*new, text(change)))
                    for a in own:
                        add(f"{call}{what} (new, {a['name']} just made)", call, {"id": "new", "list": "empty", a["name"]: "given"}, change, twin=(*new, text(change)))
                for a in own if given[q][1] > given[q][0] else ():
                    add(f"{call} (new, {a['name']} all just made)", call, {"id": "new", "list": "empty", a["name"]: "each given"}, twin=(*new, text({})))
            continue
        ways = [("old", {"id": "old", "list": "old"}), ("new", {"id": "new", "list": "old"}), ("new, lists empty", {"id": "new", "list": "empty"}), ("new, lists new", {"id": "new", "list": "new"})] if objects else [("", {})]
        for word, how in ways:
            for what, change in plain:
                add(f"{call}{what} ({word})" if word else call + what, call, how, change)
        if objects:
            add(f"{call} (last)", call, {"id": "last", "list": "last"})
            add(f"{call} (old, lists empty)", call, {"id": "old", "list": "empty"})
        for a in objects:
            if a["kind"] == "list":
                for kind, word in (("all", "all"), ("groups", "one of each group"), ("many", "many")):
                    for ids in ("new", "old"):
                        add(f"{call} ({ids}, {a['name']} {word})", call, {"id": ids, "list": "empty", a["name"]: kind})
            if a["of"] in maker:
                for i, shape in enumerate(every[maker[a["of"]]][1:], 1):
                    add(f"{call} (new {a['of']}, shape {i})", call, {"id": "old", "list": "empty", a["name"]: "new"}, shape=shape)
    return list(out.values())


def light_calls(schema, steps):
    return plain_calls(schema, ObjectNumbers(schema, steps))


def plain_calls(schema, numbers):
    ways = {text({"id": how, "list": how}) for how in ("old", "last")} | {text({})}
    return [f for f in forms(schema, numbers, collections.defaultdict(set)) if any(how in ways and change == text({}) for _, how, change in f.keys)]


def shaped(schema, state, found, apart=0):
    out, make = {}, shapes.Shapes(schema)
    for f in found:
        steps = make.steps(f["call"], {(p, n): v for p, n, v in f["chosen"]}, lambda q: state.new(q, state.apart(q, apart) if apart else 0))
        if not steps:
            continue
        own = collections.Counter({schema.calls[z["c"]]["args"][0]["of"]: z.get("n", 1) for z in steps[:-1] if z["c"] in schema.build})
        for a in schema.calls[f["call"]]["args"]:
            if is_object(a) and a["of"] not in own:
                own[a["of"]] += 1
        out.setdefault(text(steps), Form(f"{f['call']} ({f['name']})", f["call"], steps[-1]["a"], steps[:-1], own, (f["call"], "shaped", f["name"])))
    return list(out.values())


def ways_to_repeat(schema, state, f):
    out, had, width = [], set(), f.own

    def moved(v, step, depth):
        k = [0] * depth + [step]
        return {**v, "k": k} if isinstance(v, dict) else {"b": v[0], "k": k, "n": 1} if isinstance(v, list) else {"b": v, "k": k}

    objects = {a["name"]: a for a in schema.calls[f.call]["args"] if is_object(a)}
    if f.own or not objects or all(isinstance(f.args[n], dict) or f.args[n] == [] for n in objects):
        new = {n: moved(f.args[n], width[a["of"]], 0) if a["of"] in f.own and f.args[n] != [] and not isinstance(f.args[n], dict) else f.args[n] for n, a in objects.items()}
        make = [{**z, "a": {**z["a"], **{x["name"]: {**z["a"][x["name"]], "k": [z["a"][x["name"]]["k"][0] * z.get("n", 1), z["a"][x["name"]]["k"][0]]} for x in schema.calls[z["c"]]["args"] if is_object(x) and isinstance(z["a"].get(x["name"]), dict) and z["a"][x["name"]].get("k")}}} for z in f.make]
        return [(f"{REPEATS} times", [{"n": REPEATS, "s": [*make, {"c": f.call, "a": {**f.args, **new}}]}] if not any(z.get("n", 1) > 1 for z in f.make) else [*f.make, {"c": f.call, "n": REPEATS, "a": f.args}])]
    old = [(n, a) for n, a in objects.items() if f.args[n] != [] and not isinstance(f.args[n], dict)]
    first = next((q for n, a in old for q in [a["of"]] if state.ways.get(q)), None)
    if first is None:
        return []
    for levels, v in state.ways[first][:2]:
        args = dict(f.args)
        for i, n in enumerate(n for n, a in old if a["of"] == first):
            x = {**v, "b": v.get("b", 0) + i} if isinstance(v, dict) else v + i
            args[n] = {**x, "n": 1} if objects[n]["kind"] == "list" and isinstance(x, dict) else [x] if objects[n]["kind"] == "list" else x
        most = max(range(len(levels)), key=lambda i: levels[i])
        for word, size in ((f"{REPEATS} times", [min(n, REPEATS) if i == most else 1 for i, n in enumerate(levels)]), ("for each group", [levels[0], *[1] * (len(levels) - 1)]), ("for each object", levels)):
            step = {"c": f.call, "a": args, "n": size[-1]}
            for n in reversed(size[:-1]):
                step = {"n": n, "s": [step]}
            if math.prod(size) > 1 and text(step) not in had:
                had.add(text(step))
                out.append((word, [step]))
    return out


def cost_by_part(a, call, inner=()):
    out = {}
    for n, c in {**{n: c for n, c in a["calls"].items() if n in inner}, **causes(a, {call})}.items() if a.get("ok") else ():
        if caller(n) in (call, *inner):
            at = [c.get("fair_step", c.get("max_step")), c.get("fair_at", c.get("max_at"))]
            out[n] = c.get("fair", c["max"]) if a.get("cut") != at else 0
    return out


def step_ran(a, at):
    z = (a.get("steps") or [])[at:at + 1]
    return bool(a.get("ok") and z and z[0].get("calls", 0) > z[0].get("skipped", 0))


def last_call_of(a, f, inner):
    z = (a.get("steps") or [{}])[len(f.make):len(f.make) + 1]
    how = "skipped" if not step_ran(a, len(f.make)) else f"ret {z[0]['ret']}" if "ret" in z[0] else "ran"
    return cost_by_part(a, f.call, inner), how, z[0].get("sent") if z else None, a.get("spent", 0)


def in_parts(tries, least):
    out, price = [], math.inf
    for t in tries:
        if price > least and (not out or len(out[-1]) >= CALLS_PER_ASK):
            out.append([])
            price = 0
        out[-1].append(t)
        price += t[1][3]
    return out


def merged(raised):
    out = {}
    for x, r in raised:
        best = out.setdefault(text(x[2]), (x, {}))[1]
        for t, v in r.items():
            best[t] = max(v, best.get(t, 0))
    return sorted((t for t in out.values() if t[1]), key=lambda t: -max(t[1].values()))


def affordable(items, price, money):
    out = []
    for x in items:
        if price(x) <= money:
            out.append(x)
            money -= price(x)
    return out, money


def most_spent(job):
    if "tries" not in job:
        return BESIDE_FACTOR * job["max_ins"]
    return job["max_ins"] + sum(t.get("known", 0) for t in job["tries"]) + BESIDE_FACTOR * max(t["max_ins"] for t in job["tries"])


def within(job, room):
    if "tries" not in job:
        return {**job, "max_ins": max(1, int(min(job["max_ins"], room / BESIDE_FACTOR)))}
    left, parts = math.inf if most_spent(job) <= room else (room - job["max_ins"]) / BESIDE_FACTOR, [t.get("known", 0) + LIGHT_CALL_COST for t in job["tries"]]
    return {**job, "tries": [{**{k: v for k, v in t.items() if k != "known"}, "max_ins": max(1, int(min(t["max_ins"], left * part / sum(parts))))} for t, part in zip(job["tries"], parts)]}


class PairsBehindState:
    def __init__(self, engine, steps, log, found=(), since=None, money=math.inf, price=None, include_pairs=True):
        self.since, self.end, self.stop, self.include_pairs = since, engine.spent + money, engine.spent + money, include_pairs
        self.workers = max(1, getattr(engine, "jobs", 1))
        self.long = min(FIRST_CALL_CAP, max(TRY_SLACK, money / 10))
        self.short = min(SECOND_CALL_CAP, max(TRY_SLACK, money))
        self.setup_price = price or 0
        self.found_forms = found
        self.e, self.s, self.steps, self.log = engine, engine.schema, steps, log
        self.state, self.inner = ObjectNumbers(self.s, steps), {n for n, c in self.s.calls.items() if c.get("auto") or c.get("finish")}
        self.spent, self.last, self.tried, self.ran, self.price = {}, engine.spent, 0, 0, {}

    def paid(self, name):
        self.spent[name] = self.spent.get(name, 0) + self.e.spent - self.last
        self.last = self.e.spent

    def _reach_cap(self):
        left = self.end - self.e.spent
        slack = SHORT_RUN_CAP if self.end == math.inf else min(SHORT_RUN_CAP, max(TRY_SLACK, left / 4))
        if self.setup_price:
            need = 2 * self.setup_price + slack
            return min(need, max(1, left - 2 * TRY_SLACK)) if self.end < math.inf else need
        return min(max(self.e.budget / LARGEST_BATCH_DIVISOR, slack), self.e.budget, max(1, left - 2 * TRY_SLACK) if self.end < math.inf else 1e12, 1e12)

    def _room(self):
        if self.end == math.inf:
            return math.inf
        b = getattr(self.e, "budget_ctl", None)
        budget = getattr(self.e, "budget", None)
        caps = [self.end - self.e.spent]
        if b:
            caps.append(b.remaining_ins())
        if budget:
            caps.append(budget - self.e.spent)
        return min(caps)

    def tries(self, jobs, only=COST_FIELDS, force_setup=False):
        if self.e.spent >= self.stop:
            refused(self.e)
            return [{} for _ in jobs]
        state = named(self.steps)
        keeper = getattr(self.e, "keeper", None)
        setup = 0 if not self.steps or (not force_setup and keeper and keeper.has(state)) else self._reach_cap()
        budget = getattr(self.e, "budget", None)
        kw = {"limit": min(1.0, self.end / budget)} if self.end < math.inf and budget else {}
        while True:
            room = self._room()
            avail = room - setup - TRY_SLACK
            if self.e.spent >= self.stop or avail < max([1, *(j["max_ins"] for j in jobs if "tries" in j)]):
                refused(self.e)
                return [{} for _ in jobs]
            some = [within(j, avail) for j in jobs]
            cap = int(min(room, setup + max(map(most_spent, jobs), default=0) + TRY_SLACK))
            a = self.e.ask({"steps": self.steps, "digest": "none", "only": only, "tries": some}, cap, state=state, **kw)
            if a is not None:
                if a.get("stopped") and not a.get("tries") and not setup and self.steps:
                    return self.tries(jobs, only, force_setup=True)
                if a.get("setup"):
                    self.setup_price = max(self.setup_price, a["setup"])
                got = a.get("tries")
                return (list(got) + [{}] * len(jobs))[:len(jobs)] if isinstance(got, list) else [{} for _ in jobs]
            if cap <= self._room():
                return [{} for _ in jobs]

    def many(self, jobs, each):
        parts = [jobs[i:i + each] for i in range(0, len(jobs), each)]
        return [x for l in self.e.map(self.tries, parts) for x in l]

    def run(self):
        ask = lambda steps, most, tries=None: {"steps": steps if tries else finished(self.s, steps), "digest": "none", "only": PAIR_FIELDS, "max_ins": int(most), **({"tries": tries} if tries else {})}
        if self.steps:
            self.tries([ask([], TRY_SLACK)])
            self.paid("state")
        start = time.time()
        self.missing = collections.defaultdict(set)
        first = [*forms(self.s, self.state, self.missing), *shaped(self.s, self.state, self.found_forms)]
        second = [*forms(self.s, self.state, self.missing, SECOND_CALL_OFFSET), *shaped(self.s, self.state, [f for f in self.found_forms if f["costs"] or f.get("times")], SECOND_CALL_OFFSET)]
        second = [f for simple in (True, False) for f in in_turns([f for f in second if f.simple == simple], lambda f: f.call)]
        few = self.end < math.inf
        self.stop = self.e.spent + (1.0 if not self.include_pairs else FIRST_CALLS_SHARE) * (self.end - self.e.spent) if few else self.end
        look = min(self.short, max(TRY_SLACK, (self.stop - self.e.spent) / max(LOOKS_IN_MONEY, BESIDE_FACTOR * self.workers))) if few else self.short
        alone = self.many([ask(f.steps, look) for f in second], 1 if few else CALLS_PER_ASK)
        cut = [i for i, a in enumerate(alone) if a.get("stopped")] if look < self.short else []
        each = min(self.short, (self.stop - self.e.spent) / BESIDE_FACTOR / max(1, min(len(cut), self.workers)))
        for i, a in zip(cut, self.many([ask(second[i].steps, each) for i in cut], 1) if each > look else ()):
            alone[i] = a if a.get("ok") else alone[i]
        self.alone = [last_call_of(a, f, self.inner) for f, a in zip(second, alone)]
        ran = {i for i, (f, a) in enumerate(zip(second, alone)) if step_ran(a, len(f.make))}
        self.ran = len(ran)
        self.best = {}
        for f, (c, *_) in zip(second, self.alone):
            for t, v in c.items():
                self.best[t] = max(self.best.get(t, (0, "")), (v, f.name))
        answered = [i for i, a in enumerate(alone) if a.get("ok")]
        plain = {k: self.alone[i] for i in answered for k in second[i].keys}
        light = [i for i in answered if self.alone[i][3] <= LIGHT_CALL_COST]
        if not self.include_pairs:
            self.rows, self.idle = [], [f.name for i, f in enumerate(second) if i not in ran]
            self.paid("every call alone")
            self.log(f"{len(second)} forms of a call, {len(ran)} ran alone; {time.time() - start:.0f}s")
            return self
        if few and len(ran) < RUNNING_FORMS_SHARE * len(answered):
            self.log(f"only {len(ran)} of {len(answered)} forms of a call run here, nothing more is tried")
            return self
        before = in_turns([(f, "once", f.steps) for f in first if f.simple or not few], lambda x: x[0].call)
        wait = wait_steps(self.s)
        if wait and all(text(steps) != text(wait) for _, _, steps in before):
            before.insert(0, (Form("wait", wait[-1]["c"], wait[-1]["a"], wait[:-1], collections.Counter(), ("wait",), simple=True), "once", wait))
        known = {k: alone[i] for i in answered if not alone[i].get("stopped") for k in second[i].keys}
        unknown = [x for x in before if x[0].keys[0] not in known]
        known.update(zip([f.keys[0] for f, _, _ in unknown], self.many([ask(steps, self.long) for _, _, steps in unknown], 1 if few else CALLS_PER_ASK)))
        got = [known[f.keys[0]] for f, _, _ in before]
        money = FIRST_CALLS_SHARE * (self.end - self.e.spent) if few else math.inf
        self.stop = self.e.spent + money
        guess = {text(steps): a.get("spent", 0) * sum(map(count, steps)) / sum(map(count, f.steps)) for (f, _, _), a in zip(before, got) if a.get("ok") for _, steps in ways_to_repeat(self.s, self.state, f)}
        again = [(f, word, steps) for f, _, _ in before for word, steps in ways_to_repeat(self.s, self.state, f) if not few and word == f"{REPEATS} times" or guess.get(text(steps), math.inf) <= COST_GUESS_MARGIN * self.long / (REPEATS if few and word != f"{REPEATS} times" else 1)]
        again, _ = affordable(in_turns(again, lambda x: (x[0].call, x[1])), lambda x: guess.get(text(x[2]), 0), money)
        got += self.many([ask(steps, min(self.long, REPEATS * guess.get(text(steps), math.inf) + SHORT_RUN_CAP)) for _, _, steps in again], PAIRS_PER_ASK)
        before += again
        self.paid("every call alone")
        once = {f.name: last_call_of(a, f, self.inner) for (f, word, _), a in zip(before, got) if word == "once"}
        self.rows, live = [], []
        for (f, word, steps), a in zip(before, got):
            if a.get("stopped") or not step_ran(a, len(steps) - 1):
                continue
            live.append((f, word, steps))
            self.price[text(steps)] = a["spent"]
            if word != "once":
                for t, v in cost_by_part(a, f.call, self.inner).items():
                    self.note_rise(t, v, once[f.name], (v, "again", None, a["spent"]), f"{f.name} {word}", "the same call", steps, [])
        self.log(f"{len(second)} forms of a call, {len(light)} of them light, {len(before)} ways to go before, {len(live)} of them do something; {time.time() - start:.0f}s")

        expensive_ones = [i for i in answered if self.alone[i][3] > LIGHT_CALL_COST]
        nothing, made, more = ({}, "not tried alone", None, 0), {}, collections.Counter()

        def forms_that_use_what(f, word):
            n = REPEATS if word == f"{REPEATS} times" and not any(z.get("n", 1) > 1 for z in f.make) else 1
            given = {q: (self.state.new(q, 0), self.state.new(q, c * n - 1)) for q, c in f.own.items() if c}
            k = text(given)
            if k not in made:
                made[k] = [(g, plain.get(g.keys[0], nothing)) for g in forms(self.s, self.state, self.missing, SECOND_CALL_OFFSET, given) if g.keys[0] in plain or not few] if given else []
            return made[k]

        def behind(live, some, expensive, simple=None):
            each = [[*((second[i], self.alone[i], i) for i in some[text(steps)]), *((g, x, None) for g, x in forms_that_use_what(f, word) if expensive is not None and (x[3] > LIGHT_CALL_COST) == expensive and simple in (None, g.simple))] for f, word, steps in live]
            for wave in itertools.zip_longest(*(in_parts(l, self.price[text(steps)]) if few else [l] for (_, _, steps), l in zip(live, each))):
                turns, _ = affordable([(x, l) for x, l in zip(live, wave) if l], lambda t: self.price[text(t[0][2])] + sum(x[3] + more[t[0][0].name] for _, x, _ in t[1]), self.stop - self.e.spent)
                light_cap = min(self.short, max(SHORT_RUN_CAP, (self.end - self.e.spent) / BESIDE_FACTOR ** 2 / self.workers))
                jobs = [ask(steps, min(COST_MARGIN * FIRST_CALL_CAP, COST_MARGIN * max(self.price[text(steps)], TRY_SLACK) + TRY_SLACK) if few else COST_MARGIN * FIRST_CALL_CAP, [{"known": x[3], **ask(g.steps, light_cap if x[3] <= LIGHT_CALL_COST else self.short)} for g, x, _ in l]) for (_, _, steps), l in turns]
                for ((f, word, steps), l), a in zip(turns, self.many(jobs, 1 if few else PAIRS_PER_ASK)):
                    raised, dearer = {}, 0
                    for (g, x, i), b in zip(l, a.get("tries", ())):
                        now = last_call_of(b, g, self.inner)
                        dearer += now[3] - x[3]
                        if i is not None and now[1] != "skipped":
                            ran.add(i)
                        for t, v in now[0].items():
                            if self.note_rise(t, v, x, now, f"{f.name} {word}", g.name, steps, g.steps):
                                raised[t] = max(raised.get(t, 0), v - x[0].get(t, 0))
                    more[f.name] = max(0, dearer / len(l))
                    self.tried += sum(bool(b.get("ok")) for b in a.get("tries", ()))
                    yield (f, word, steps), raised

        live = in_turns(live, lambda x: (x[0].call, x[1]))
        self.stop = self.e.spent + LIGHT_PAIRS_SHARE * (self.end - self.e.spent)
        late = {f"{f['call']} ({f['name']})" for f in self.found_forms if self.since is not None and f.get("n", 0) > self.since}
        fresh = lambda some: some if self.since is None else [i for i in some if second[i].name in late]
        old_ways = [x for x in live if self.since is not None and x[0].name not in late]
        new_ways = [x for x in live if self.since is None or x[0].name in late]
        behind_all = lambda ways, some, *which: list(behind(ways, {text(steps): some for _, _, steps in ways}, *which))
        if few:
            one_of_each = list({second[i].call: i for i in reversed(light) if second[i].simple}.values())
            others = [i for i in light if i not in one_of_each]
            raised = [x for once in (True, False) for x in behind_all([x for x in new_ways if (x[1] == "once") == once], one_of_each, False, True)]
            ways, effects = {}, {}
            for x, r in merged(raised):
                ways.setdefault((x[0].call, x[1]), x)
                effects.setdefault(frozenset(r), x)
            leading = {text(x[2]): x for x in (*ways.values(), *effects.values())}
            raised += behind_all(list(leading.values()), others, False, False)
            raised += behind_all([x for x in new_ways if text(x[2]) not in leading], [i for i in others if second[i].simple], None)
        else:
            raised = behind_all(new_ways, light, False)
        if old_ways and fresh(light):
            raised += behind_all(old_ways, fresh(light), None)
        expensive_ones, self.stop = fresh(expensive_ones), self.end
        self.paid("pairs")
        self.log(f"{self.tried} pairs; {time.time() - start:.0f}s")
        ways, effects, parts = {}, {}, collections.defaultdict(list)
        for x, r in merged(raised):
            ways.setdefault((x[0].call, x[1]), x)
            effects.setdefault(frozenset(r), x)
            for t, v in r.items():
                parts[t.split(PART_SEPARATOR)[-1]].append((v, x))
        quiet = {}
        for x in live:
            if (x[0].call, x[1]) not in ways:
                quiet.setdefault((x[0].call, x[1]), x)
        common = list({text(x[2]): x for l in itertools.zip_longest(ways.values(), effects.values(), quiet.values()) for x in l if x}.values())
        expensive_budget = min(EXPENSIVE_PAIRS_BUDGET, max(0, self.end - self.e.spent))
        own_price = {text(x[2]): sum(y[3] for _, y in forms_that_use_what(*x[:2]) if y[3] > LIGHT_CALL_COST) for x in common}
        some = [x for x in common if own_price[text(x[2])] and (self.since is None or x[0].name in late)]
        some, left = affordable(some, lambda x: self.price[text(x[2])] + own_price[text(x[2])], expensive_budget / 2)
        collections.deque(behind(some, collections.defaultdict(list), True), 0)
        lists, kinds, done = {}, collections.defaultdict(list), set()
        for i in sorted(expensive_ones, key=lambda i: self.alone[i][3]):
            costs = self.alone[i][0]
            own = [x for q in {t.split(PART_SEPARATOR)[-1] for t in costs} for _, x in sorted(parts[q], key=lambda t: -t[0])[:3]]
            lists[i] = list({text(x[2]): x for l in itertools.zip_longest(common, own) for x in l if x}.values())
            kinds[second[i].call, max(costs, key=costs.get, default="")].append(i)

        def in_order(some):
            return ((lists[i][k], i) for k in range(max(map(len, lists.values()), default=0)) for i in some if k < len(lists[i]))

        def cross(wanted, money):
            plan = {}
            for x, i in wanted:
                k = text(x[2])
                price = self.alone[i][3] + (0 if k in plan else self.price[k])
                if (k, i) not in done and price <= money:
                    plan.setdefault(k, (x, []))[1].append(i)
                    done.add((k, i))
                    money -= price
            return sorted(behind([x for x, _ in plan.values()], {k: l for k, (_, l) in plan.items()}, None), key=lambda t: -max(t[1].values(), default=0)), money
        risen, left = cross(in_order([l[0] for l in kinds.values()]), expensive_budget / 4 + left)
        _, left = cross(((x, i) for x, r in risen for i in expensive_ones if second[i].call in {caller(t) for t in r}), expensive_budget / 4 + left)
        cross(in_order(expensive_ones), left)
        self.paid("expensive calls behind some")
        self.idle = [f.name for i, f in enumerate(second) if i not in ran]
        self.log(f"no object of this kind in the state: { {c: sorted(q) for c, q in self.missing.items()} }")
        self.log(f"skipped alone and behind everything: {'; '.join(self.idle)}")
        self.log(f"{len(done)} pairs of {len(expensive_ones)} expensive forms with {len({k for k, _ in done})} ways to go before, and those that use what was made behind {len(some)}; {time.time() - start:.0f}s")
        return self

    def note_rise(self, target, cost, alone, now, a, b, before, after):
        old = alone[0].get(target, 0)
        if cost - old < max(LEAST_RISE, LEAST_RISE_SHARE * old):
            return False
        same = "" if old and alone[1] == now[1] or now[1] == "again" else "skipped" if alone[1] == "skipped" else f"other end {alone[1]}, now {now[1]}" if alone[1] != now[1] else "part not reached"
        self.rows.append({"target": target, "cost": cost, "alone": old, "alone_was": same, "sent": now[2], "price": now[3] + (self.price[text(before)] if after else 0), "a": a, "b": b, "before": len(before), "steps": [*before, *after]})
        return True

    def rows_for_table(self):
        in_pair = lambda r: any(caller(x.split(" ")[0]) in self.s.outside for x in (r["target"], r["a"]))
        for r in self.rows:
            r["best"], r["rise"] = self.best.get(r["target"], (0, ""))[0], r["cost"] - r["alone"]
            r["operator"] = in_pair(r) or pair_by_operator(self.s, [*self.steps, *r["steps"]], [len(self.steps), len(self.steps) + r["before"]])
        high = [r for r in self.rows if r["cost"] - r["best"] >= max(LEAST_RISE, LEAST_RISE_SHARE * r["best"])]
        orders = {"above every call alone": (high, lambda r: r["cost"] - r["best"]), "by the rise": (self.rows, lambda r: r["rise"]),
                  f"by the cost of b for each {self.s.one}": ([r for r in self.rows if r["sent"]], lambda r: r["cost"] / r["sent"])}
        out = {}
        for name, (rows, by) in orders.items():
            first = {}
            for r in sorted(rows, key=by, reverse=True):
                first.setdefault((r["target"].split(PART_SEPARATOR)[-1], r["a"].split(" ")[0], r["alone_was"].split(" ")[0], in_pair(r)), r)
            out[name] = list(first.values())[:TABLE_ROWS]
        return out

    def confirm(self, rows):
        all_rows, (rows, _) = rows, affordable(rows, lambda r: r["price"], CONFIRM_BUDGET)
        for seed in (1,):
            self.e.forget()

            def ask(some, seed=seed):
                tries = [{"steps": finished(self.s, r["steps"]), "digest": "none", "only": COST_FIELDS, "max_ins": int(3 * self.long)} for r in some]
                setup = 0 if not self.steps else self._reach_cap()
                cap = setup + sum(t["max_ins"] for t in tries) + TRY_SLACK
                a = self.e.ask({"steps": self.steps, "seed": seed, "digest": "none", "only": COST_FIELDS, "tries": tries}, cap, state=named(self.steps, seed))
                return a["tries"] if a and a.get("tries") else [{} for _ in some]
            ask([])
            got = [b for l in self.e.map(ask, [rows[i:i + PAIRS_PER_ASK] for i in range(0, len(rows), PAIRS_PER_ASK)]) for b in l]
            for r, b in zip(rows, got):
                r.setdefault("seeds", [r["cost"]]).append(cost_by_part(b, caller(r["target"])).get(r["target"], 0))
                r["counts"] = counts(b).get(r["target"]) if b else None
        self.paid("confirming")
        for r in all_rows:
            r["claim"] = min(r["seeds"]) if "seeds" in r else None


def cross_states(engine, states, money, log, found=(), include_pairs=True):
    end, taken, left, any_work = engine.spent + money, [], list(states), False
    while left := [s for s in left if not any(s[0] < kind for kind in taken)]:
        widest = [s for s in left if not any(s[0] < other[0] for other in left)]
        kind, steps, price = widest[0]
        left.remove(widest[0])
        share = (end - engine.spent) / len(widest)
        where = f"behind a state with {', '.join(sorted(kind))} high" if kind else "behind a state" if steps else "on an empty state"
        said = lambda m, where=where: log(f"{'pairs' if include_pairs else 'every call alone'} {where}: {m}")
        done = False
        if share > 2 * price:
            p = PairsBehindState(engine, steps, said, found=found, money=share, price=price, include_pairs=include_pairs).run()
            done = bool(p.tried if include_pairs else p.ran)
        else:
            refused(engine)
        any_work |= done
        if done or share <= 2 * price:
            taken.append(kind)
    return any_work


def read_states(path):
    for line in Path(path).read_text().splitlines():
        if line.strip():
            d = json.loads(line)
            steps = d["steps"] if "steps" in d else json.loads(d["fill"]) if isinstance(d["fill"], str) else d["fill"]
            yield d, steps if isinstance(steps, list) else [steps]


def main():
    ap = argparse.ArgumentParser(prog="pairs")
    ap.add_argument("component", help="name of the adapter")
    ap.add_argument("states", help="file with a program for each state, one on a line")
    ap.add_argument("--adapter", required=True, help="folder of the worker")
    ap.add_argument("--jobs", type=int, default=max(1, len(os.sched_getaffinity(0)) // 3), help="processes")
    ap.add_argument("--only", type=int, nargs="*", help="numbers of the lines to do")
    ap.add_argument("--shapes", help="forms of calls that shapes.py found, to try them too")
    ap.add_argument("--rises", action="store_true", help="keep every pair that raised something")
    ap.add_argument("--since", type=int, help="cross only the forms with a higher number, the others were crossed with these states before")
    ap.add_argument("--out", required=True, help="file for the results")
    a = ap.parse_args()
    results, missing, states, later = [], [], [], []
    for n, (d, steps) in enumerate(read_states(a.states)):
        if a.only and n not in a.only:
            continue
        start = time.time()
        e = Engine(Path(a.adapter), UNLIMITED_BUDGET, a.jobs, print, record=False)
        own, on = settings(e.schema, steps), e.on
        try:
            p = PairsBehindState(e, steps, lambda m: print(f"[{time.time() - start:.0f}s] state {n}: {m}", file=sys.stderr, flush=True), json.loads(Path(a.shapes).read_text())["forms"] if a.shapes else (), a.since).run()
            lists = p.rows_for_table()
            p.confirm(list({id(r): r for l in itertools.zip_longest(*lists.values()) for r in l if r}.values()))
            print(f"\nstate {n}: {text(steps)[:120]}\n{len(p.rows)} pairs raise something; " + ", ".join(f"{k} {v:.2g}" for k, v in p.spent.items()) + f", together {e.spent:.3g} instructions, {time.time() - start:.0f}s; {e.told()}")
            for name, rows in lists.items():
                print(f"\n{name}\n{'after a':>9} {'b alone':>9} {'best alone':>10} {'for one':>7}  b's part; a; b (* only the operator can do this) [how b alone differs]; ? not run again, ! below half with another seed")
                for r in rows:
                    print(f"{r['cost']:9.2e}{'?' if r['claim'] is None else '!' if r['claim'] < r['cost'] / 2 else ' '}{r['alone']:9.2e} {r['best']:10.2e} {r['cost'] / r['sent'] if r['sent'] else 0:7.0f} {'*' if r['operator'] else ' '}{r['target']}; {r['a']}; {r['b']}" + (f" [{r['alone_was']}]" if r["alone_was"] else ""), flush=True)
            for r in {id(r): r for l in lists.values() for r in l}.values():
                row = {"target": "step:" + r["target"].removesuffix(PART_SEPARATOR) if PART_SEPARATOR in r["target"] else "call:" + r["target"], "program": {"steps": [*steps, *r["steps"]], "digest": "none"}, "cut": [len(steps), len(steps) + r["before"]], "state": n, **({"settings": own} if own else {}), **({"on": on} if on else {}),
                       **{k: r[k] for k in ("alone", "alone_was", "best", "rise", "sent", "price", "a", "b", "operator")}}
                if r["claim"]:
                    results.append({**row, "claim": r["claim"], "seeds": r["seeds"], **({"estimate": estimated_time(r["claim"], *r["counts"][1:]), **kept_counts(*r["counts"][1:])} if r.get("counts") else {})})
                elif r["claim"] is None:
                    later.append({**row, "cost": r["cost"]})
            states.append({"state": n, "steps": steps, "spent": p.spent, **({"rises": [{k: r[k] for k in ("target", "cost", "alone", "alone_was", "best", "rise", "sent", "a", "b", "operator", "steps")} for r in p.rows]} if a.rises else {})})
            missing.append({"state": n, "kinds": {c: sorted(q) for c, q in p.missing.items()}, "skipped": p.idle})
        finally:
            e.close()
        Path(a.out).write_text(json.dumps({"component": a.component, "results": results, "later": later, "missing": missing, "states": states}))


if __name__ == "__main__":
    main()
