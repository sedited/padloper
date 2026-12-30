from __future__ import annotations

import argparse
import collections
import hashlib
import itertools
import json
import math
import os
import random
import sys
import time
from pathlib import Path

from engine import (
    CAUSE_COST, COST_FIELDS, LEAST_TIME_GAIN, NEGLIGIBLE_COST, PART_SEPARATOR, SHORT_RUN_CAP, SLIGHTLY_MORE,
    TIME_PREFIX, TRY_SLACK, UNLIMITED_BUDGET, Engine, by_time, caller, causes, estimated_time, in_turns,
    is_plain_list, long_lists, named,
)
from steps import arg_variants, bounds, finished, is_object, maker_shapes, text

SHAPE_FIELDS = [*COST_FIELDS, "meters", "room"]
LEVEL_PREFIX, MODE_KEY = "level:", ("", "")
RAISE_WAYS = ("", "other", "beyond")
TURN_BUDGET, FIRST_TURN_FORMS, LATER_TURN_FORMS, TURNS_PER_NARROWING = 1e10, 30, 5, 6
SHAPES_PER_ASK, MOVES_PER_ROUND, SHAPE_RUN_CAP = 4, 64, 1.5e10
SMALL_FORM_PRICE, LEAST_GUESSED_PRICE, MIDDLE_FORM_PRICE = 2e7, 1e6, 1e8
LEAST_COST_GAIN, LEAST_REFINED_COST = 1.02, 1e6
LADDER_FACTOR, OBJECTS_PER_KIND, POSTPONED_SHARE = 4, 1 << 14, 0.1
RAISE_BUDGET, FORMS_TO_RAISE, RAISES_AT_ONCE = 3e11, 3, 32
MULTIPLYING_GAIN, LIMIT_FILL_SHARE = 1.2, 0.995
NARROWING_POINTS, NARROWING_ROUNDS = 8, 3
EXPLORE_TURNS, PAIR_MOVE_CAP = 2, 64


def gain(target):
    return LEAST_TIME_GAIN if by_time(target) else LEAST_COST_GAIN


def ladder(lo, hi):
    out = {lo, hi}
    while hi > max(lo, 1):
        hi //= LADDER_FACTOR
        out.add(max(lo, hi))
    return sorted(out)


class Shapes:
    def __init__(self, schema):
        self.s = schema
        self.maker = {schema.calls[b]["args"][0]["of"]: b for b in reversed(schema.build)}
        self.modes = [n for n, c in schema.calls.items() if not (c.get("auto") or c.get("finish") or n in schema.build or n in schema.settings or n in schema.outside) and not schema.objects[n]]
        self.base, self.seen = {}, collections.defaultdict(list)
        for b, args in maker_shapes(schema):
            self.base.setdefault(b, args)
            for n, v in args.items():
                if v not in self.seen[b, n]:
                    self.seen[b, n].append(v)

    def mode_prefixes(self, call):
        out, seen = [], set()
        for m in self.modes:
            if m == call:
                continue
            base = {a["name"]: [] if a["kind"] == "list" else bounds(a)[0] for a in self.s.calls[m]["args"]}
            for change in arg_variants(self.s, m):
                args = tuple(sorted({**base, **change}.items()))
                key = (m, args)
                if (sig := text(key)) not in seen:
                    seen.add(sig)
                    out.append(key)
        return out

    def places(self, call):
        out, todo = {}, [("", self.s.calls[call]["args"], ())]
        while todo:
            place, args, inside = todo.pop(0)
            if place in out:
                continue
            out[place] = args
            todo += [(a["of"], self.s.calls[self.maker[a["of"]]]["args"][1:], (*inside, a["of"])) for a in args if is_object(a) and a["of"] in self.maker and a["of"] not in inside]
        return out

    def plain(self, call):
        out = {}
        if any(m != call for m in self.modes):
            out[MODE_KEY] = None
        for place, args in self.places(call).items():
            for a in args:
                if is_object(a):
                    value = int(a["kind"] == "list" and a["of"] != place)
                elif place:
                    value = self.base[self.maker[place]][a["name"]]
                else:
                    low = 0 if a.get("options") else a["lo"]
                    value = [low] if a["kind"] == "list" else low
                out[place, a["name"]] = value
        return out

    def values(self, call):
        for place, args in self.places(call).items():
            for a in args:
                k = place, a["name"]
                if is_object(a):
                    if a["kind"] == "list":
                        yield k, ladder(0, a["max_len"]), True
                elif a["kind"] == "list":
                    yield k, self.seen[self.maker[place], a["name"]] if place else [[v] for v in (range(len(a["options"])) if a.get("options") else ladder(a["lo"], a["hi"]))] + (long_lists(a) if is_plain_list(a) and not place else []), False
                elif a.get("options"):
                    yield k, list(range(len(a["options"]))), False
                else:
                    yield k, sorted({*ladder(a["lo"], a["hi"]), *(v for v in a.get("learned", ()) if a["lo"] <= v <= a["hi"])}), True

    def steps(self, call, chosen, start):
        out, used, places = [], collections.Counter(), self.places(call)

        def number(q, n):
            used[q] += n
            return start(q) + used[q] - n

        def put(place, count):
            args = {}
            for a in places[place]:
                v = chosen[place, a["name"]]
                if is_object(a):
                    n = v if a["kind"] == "list" else 1
                    if not n:
                        v = []
                    elif a["of"] == place:
                        v = {"b": start(place) + 2 * OBJECTS_PER_KIND, "k": [n], "n": n, "e": 1} if a["kind"] == "list" else start(place) + 2 * OBJECTS_PER_KIND
                    else:
                        first = put(a["of"], n * count) if a["of"] in self.maker else number(a["of"], n * count)
                        each = [n] if place else [0]
                        v = {"b": first, "k": each, "n": n, "e": 1} if a["kind"] == "list" else {"b": first, "k": each}
                        v = v if place or n > 1 else [first] if a["kind"] == "list" else first
                args[a["name"]] = v
            if not place:
                return args
            if used[place] + count > OBJECTS_PER_KIND:
                raise OverflowError
            first, b = number(place, count), self.maker[place]
            out.append({"c": b, "n": count, "a": {self.s.calls[b]["args"][0]["name"]: {"b": first, "k": [1]}, **args}})
            return first

        try:
            args = put("", 1)
        except OverflowError:
            return None
        mode = chosen.get(MODE_KEY)
        pre = [{"c": mode[0], "a": dict(mode[1])}] if mode else []
        return [*pre, *out, {"c": call, "a": args}]


def norm_mode(v):
    return (v[0], tuple((k, w) for k, w in v[1])) if v else None


class Search:
    def __init__(self, engine, log, given=(), money=TURN_BUDGET, kept=None, seed=0, collect=False, postpone=POSTPONED_SHARE, cap=SHAPE_RUN_CAP, small_price=SMALL_FORM_PRICE, spend_end=math.inf, include_outside=True):
        self.e, self.shapes, self.log, self.given, self.money = engine, Shapes(engine.schema), log, given, money
        self.collect, self.postpone, self.cap, self.small_price, self.spend_end = ({} if collect else None), postpone, cap, small_price, spend_end
        self._ask_cap = cap
        self.calls = [n for n, c in engine.schema.calls.items() if not (c.get("auto") or c.get("finish") or n in engine.schema.build or n in engine.schema.settings) and (include_outside or n not in engine.schema.outside)]
        self.known, self.shared, self.price, self.random, self.purse = {}, {}, {}, random.Random(seed), collections.Counter()
        self.room = {}
        self.low, self.best, self.wait = {}, {n: {} for n in self.calls}, {n: collections.defaultdict(dict) for n in self.calls}
        kept = kept or {}
        self.turns, self.before, self.gains, self.new = kept.get("turns", 0), kept.get("spent", 0), [tuple(g) for g in kept.get("gains", ())], set(kept.get("new", self.calls)) & set(self.calls)
        same = kept.get("adapter") == self.adapter()
        self.done, self.tried, self.exact, self.raised = (set(kept.get(k, ())) if same else set() for k in ("done", "tried", "exact", "raised"))
        self.old = [(c, t, self.whole(c, x)) for c, t, x in kept.get("wait", ()) if c in self.best]
        self.again = not same

    def adapter(self):
        folder = getattr(self.e, "folder", None)
        return (folder / "key").read_text().strip() if folder and (folder / "key").exists() else ""

    def whole(self, call, chosen):
        plain = self.shapes.plain(call)
        return {**plain, **{(p, n): norm_mode(v) if (p, n) == MODE_KEY else v for p, n, v in chosen if (p, n) in plain}}

    def begin(self):
        self.ask([])
        for c in self.calls:
            self.low[c] = self.cost(c, [self.shapes.plain(c)])[0]
            mine = list({text(sorted(x.items())): x for call, _, x in self.old if call == c}.values())
            for x, costs in zip(mine, self.cost(c, mine)):
                self.offer(c, x, costs, True)

    def keep(self):
        wait = [[c, t, [[*k, v] for k, v in x.items() if v != self.shapes.plain(c)[k]]] for c, l in self.wait.items() for t, forms in l.items() for _, x in forms.values()]
        return {"adapter": self.adapter(), "turns": self.turns, "spent": self.before + self.e.spent, "gains": self.gains, "new": sorted(self.new), "done": sorted(self.done), "tried": sorted(self.tried), "exact": sorted(self.exact), "raised": sorted(self.raised), "wait": wait}

    def name(self, call, chosen, *more):
        return hashlib.sha256(text([call, sorted(chosen.items()), *more]).encode()).hexdigest()[:16]

    def offer(self, call, chosen, costs, old=False):
        plain, better = self.shapes.plain(call), False
        numbers = {k for k, _, number in self.shapes.values(call) if number}
        change = text(sorted([*k] if k in numbers else [*k, v] for k, v in chosen.items() if v != plain[k]))
        for t, v in costs.items():
            if v <= max(0 if t.startswith(LEVEL_PREFIX) else NEGLIGIBLE_COST, gain(t) * self.low[call].get(t, 0)):
                continue
            if self.price.get(self.name(call, chosen), 0) <= self.small_price and v > self.wait[call][t].get(change, (0,))[0]:
                self.wait[call][t][change] = v, chosen
            if v > gain(t) * self.best[call].get(t, (0,))[0]:
                better = True
            if v > self.best[call].get(t, (0,))[0]:
                self.best[call][t] = v, chosen
                if not old:
                    self.gains.append((self.before + self.e.spent, call, t, v))
        return better

    def next(self, call, most):
        if self.name(call, plain := self.shapes.plain(call)) not in self.done:
            first = {self.name(call, plain): plain}
        else:
            first = {}
        rows, out = [], first
        for t in sorted(self.wait[call], key=lambda t: (t.startswith(LEVEL_PREFIX), -self.best[call][t][0])):
            rows.append([x for _, x in sorted(self.wait[call][t].values(), key=lambda f: -f[0]) if self.name(call, x) not in self.done])
        for l in itertools.zip_longest(*rows):
            for x in l:
                if x is not None and len(out) < most:
                    out.setdefault(self.name(call, x), x)
        return list(out.values())

    def ask(self, jobs):
        if self.spend_end < math.inf and self.e.spent >= self.spend_end:
            return [{} for _ in jobs]
        prev_cap = math.inf
        while True:
            try_cap = int(self._ask_cap)
            limit = None
            if self.spend_end < math.inf:
                left = self.spend_end - self.e.spent
                if left <= 0:
                    return [{} for _ in jobs]
                if jobs:
                    try_cap = int(min(try_cap, max(1, (left - TRY_SLACK) / len(jobs))))
                limit = min(1.0, self.spend_end / self.e.budget) if self.e.budget else None
            cap = len(jobs) * try_cap + TRY_SLACK if jobs else min(SHORT_RUN_CAP, try_cap)
            if self.spend_end < math.inf:
                cap = min(cap, max(1, int(self.spend_end - self.e.spent)))
            a = self.e.ask({"steps": [], "digest": "none", "only": SHAPE_FIELDS, "tries": [{"steps": finished(self.e.schema, s), "digest": "none", "only": SHAPE_FIELDS, "max_ins": try_cap} for s in jobs]}, cap, limit=limit, state=named([]))
            if a is not None:
                got = a.get("tries")
                return (list(got) + [{}] * len(jobs))[:len(jobs)] if isinstance(got, list) else [{} for _ in jobs]
            if not jobs or self.spend_end == math.inf or (left := self.spend_end - self.e.spent) <= 2 * TRY_SLACK or cap <= left or cap >= prev_cap:
                return [{} for _ in jobs]
            prev_cap = cap

    def values(self, call, a, n):
        if not a.get("ok"):
            return {}
        wanted = {call, *(s["c"] for s in self.e.schema.finish)}
        last = (a.get("steps") or [{}])[n - 1:n] or [{}]
        calls = {**a.get("calls", {}), **{c + PART_SEPARATOR + part: v for c, ps in a.get("whole", {}).items() for part, v in ps.items()}} if a.get("cut") else causes(a, wanted)
        out = {t: c.get("fair", c["max"]) for t, c in calls.items() if caller(t) in wanted}
        if not a.get("cut") and last[0].get("calls", 0) > last[0].get("skipped", 0):
            out[TIME_PREFIX + call] = estimated_time(*(last[0].get(k, 0) for k in ("ins", "kins", "l2")))
        return {**out, **{LEVEL_PREFIX + m: v for m, v in (a.get("meters") or {}).items() if v}}

    def cost(self, call, all):
        return self.beside([(call, c) for c in all])

    def beside(self, all):
        if self.spend_end < math.inf and self.e.spent >= self.spend_end:
            return [self.known.get(self.name(call, c), {}) for call, c in all]
        todo = {}
        for call, c in all:
            k = self.name(call, c)
            if k not in self.known and k not in todo:
                todo[k] = call, self.shapes.steps(call, c, lambda q: 0)
        self.known.update((k, {}) for k, (_, s) in todo.items() if s is None)
        jobs = [(k, call, s) for k, (call, s) in todo.items() if s]
        each = SHAPES_PER_ASK if len(jobs) > self.e.jobs * SHAPES_PER_ASK else 1
        room = max(TRY_SLACK, min(self.e.budget, self.spend_end - self.e.spent) if self.spend_end < math.inf else self.e.budget)
        if each * self.cap + TRY_SLACK > room:
            each = 1
        self._ask_cap = min(self.cap, max(TRY_SLACK, (room - TRY_SLACK) / each))
        parts = [jobs[i:i + each] for i in range(0, len(jobs), each)]
        fit = max(1, int(room // max(1, each * self._ask_cap + TRY_SLACK))) if self.spend_end < math.inf else len(parts)
        step = fit if self.spend_end < math.inf and fit < min(self.e.jobs, len(parts)) else max(1, len(parts))
        for start in range(0, len(parts), step):
            if self.spend_end < math.inf and self.e.spent >= self.spend_end:
                break
            if start and self.spend_end < math.inf:
                room = max(TRY_SLACK, min(self.e.budget, self.spend_end - self.e.spent))
                self._ask_cap = min(self.cap, max(TRY_SLACK, (room - TRY_SLACK) / each))
            wave = parts[start:start + step]
            for part, l in zip(wave, self.e.map(self.ask, [[s for *_, s in p] for p in wave])):
                for (k, call, s), a in zip(part, l):
                    if not a and self.spend_end < math.inf and self.e.spent >= self.spend_end:
                        continue
                    full_s = finished(self.e.schema, s)
                    n = len(full_s)
                    self.known[k], self.price[k] = self.values(call, a, n), a.get("spent", 0)
                    self.room[k] = {r: (most, of) for r, (_, _, of, most) in ((a.get("steps") or [{}])[n - 1:n] or [{}])[0].get("room", {}).items()}
                    if self.collect is not None and a.get("ok"):
                        for key, kind, f in self.e.extract_finds({"steps": full_s, "digest": "none"}, a, a.get("spent", 0)):
                            kept = [x for x in self.collect.get(key, ()) if x.text != f.text or x.cost >= f.cost]
                            if not any(x.text == f.text for x in kept):
                                self.collect[key] = self.e.kept([*kept, f])
                            if kind and hasattr(self.e, "seen") and hasattr(self.e, "journal") and f.cost > SLIGHTLY_MORE * (self.e.seen[kind].cost if kind in self.e.seen else 0):
                                self.e.journal.tell("seen", kind, f)
        return [self.known.get(self.name(call, c), {}) for call, c in all]

    def moves(self, call, base=False):
        plain = self.shapes.plain(call)
        opts = []
        for k, l, number in self.shapes.values(call):
            for v in l:
                yield k if number else (k, text(v)), {k: v}
            if base and not number and k[0] == "":
                opts.append((k, [v for v in l if v != plain[k]]))
        prefixes = self.shapes.mode_prefixes(call)
        for prefix in prefixes:
            yield ("mode", text(prefix)), {MODE_KEY: prefix}
        if base:
            mode_pairs = in_turns([(prefix, k, v) for prefix in prefixes for k, vs in opts for v in vs], lambda t: (t[0][0], t[1]))
            for prefix, k, v in mode_pairs[:PAIR_MOVE_CAP]:
                yield ("mode+opt", text(prefix), k, text(v)), {MODE_KEY: prefix, k: v}
            opt_pairs = in_turns([(k1, v1, k2, v2) for (k1, vs1), (k2, vs2) in itertools.combinations(opts, 2) for v1 in vs1 for v2 in vs2], lambda t: (t[0], t[2]))
            for k1, v1, k2, v2 in opt_pairs[:PAIR_MOVE_CAP]:
                yield ("opt+opt", k1, text(v1), k2, text(v2)), {k1: v1, k2: v2}
        places = self.shapes.places(call)
        has = {(p, a["name"]) for p, args in places.items() for a in args}
        for i, g in enumerate(self.given):
            some = {(p, n): v for p, n, v in g["set"]}
            if set(some) <= has and call in g.get("calls", [call]):
                yield ("given", i), some
        for (q, name), shape in self.shared.items():
            if q in places:
                yield (q, name), {k: v for k, v in shape.items() if k[0] in places}

    def turn(self, call):
        ways, end, better = self.next(call, FIRST_TURN_FORMS if call in self.new else LATER_TURN_FORMS), self.e.spent + self.money, False
        plain = self.shapes.plain(call)
        todo, numbers, later = {}, {k for k, _, number in self.shapes.values(call) if number}, False
        for w in ways:
            for k, m in self.moves(call, base=(w == plain)):
                c = {**w, **m}
                if (n := self.name(call, c)) not in self.tried and c != w:
                    more = math.prod(max(1, c[x] / max(1, w[x])) for x in m if isinstance(c[x], int) and x in numbers)
                    guess = max(LEAST_GUESSED_PRICE, self.price.get(self.name(call, w), 0)) * more
                    if self.postpone and self.random.random() < self.postpone:
                        later = True
                    elif guess <= self.small_price and (n not in todo or guess < todo[n][0]):
                        todo[n] = guess, c
        todo = [(n, c) for n, (_, c) in sorted(todo.items(), key=lambda x: x[1][0])]
        for i in range(0, len(todo), MOVES_PER_ROUND):
            if self.e.spent >= end:
                break
            part = todo[i:i + MOVES_PER_ROUND]
            for (n, c), costs in zip(part, self.cost(call, [c for _, c in part])):
                better |= self.offer(call, c, costs)
                self.tried.add(n)
        else:
            self.done |= set() if later and len(todo) > len(ways) else {self.name(call, w) for w in ways}
        return better

    def follows(self, rows):
        numbers, asked = {}, []
        for c, small, _ in rows:
            up = {k: [x for x in l if x > small[k]] for k, l, number in self.shapes.values(c) if number}
            numbers[self.name(c, small)] = {k: l for k, l in up.items() if l}

        def ask(forms):
            for (c, form), costs in zip(forms, self.beside(forms)):
                self.offer(c, form, costs)

        def v(c, form, t):
            return self.known.get(self.name(c, form), {}).get(t, 0)

        def middle(c, small, k, l):
            room = MIDDLE_FORM_PRICE / max(LEAST_GUESSED_PRICE, self.price.get(self.name(c, small), 0))
            return max([x for x in l if x <= room * max(1, small[k])], default=l[0])

        ask([(c, small) for c, small, _ in rows])
        ask([(c, {**small, k: l[0]}) for c, small, _ in rows for k, l in numbers[self.name(c, small)].items()])
        best, out = {}, {}
        for c, small, targets in rows:
            for t in targets:
                base = v(c, small, t)
                more = {k: v(c, {**small, k: l[0]}, t) - base for k, l in numbers[self.name(c, small)].items()}
                more = {k: m for k, m in more.items() if m > (0 if t.startswith(LEVEL_PREFIX) else NEGLIGIBLE_COST) + (gain(t) - 1) * base}
                tops = {k: m / (numbers[self.name(c, small)][k][0] - small[k]) * (numbers[self.name(c, small)][k][-1] - small[k]) for k, m in more.items()}
                best[self.name(c, small, t)] = more, sorted(tops, key=lambda k: -tops[k])[:3]
        for c, small, targets in rows:
            for t in targets:
                more, order = best[self.name(c, small, t)]
                l = numbers[self.name(c, small)]
                asked += [(c, {**small, k: middle(c, small, k, l[k])}) for k in order]
                asked += [(c, {**small, a: l[a][0], b: l[b][0]}) for a, b in itertools.combinations(order, 2)]
        ask(asked)
        for c, small, targets in rows:
            for t in targets:
                more, order = best[self.name(c, small, t)]
                l, base, tops = numbers[self.name(c, small)], v(c, small, t), {}
                for k in order:
                    m = middle(c, small, k, l[k])
                    tops[k] = max(0, v(c, {**small, k: m}, t) - base) / (m - small[k]) * (l[k][-1] - small[k]) + base
                order = sorted((k for k in order if tops[k] > gain(t) * base), key=lambda k: -tops[k])
                top = tops[order[0]] if order else 0
                for k in order[1:]:
                    both = v(c, {**small, order[0]: l[order[0]][0], k: l[k][0]}, t) - base
                    if both > MULTIPLYING_GAIN * (more[order[0]] + more[k]):
                        top *= tops[k] / max(1, base)
                if order:
                    out[c, self.name(c, small), t] = order, top
        return out

    def beyond(self, call, chosen, order):
        for k in order[:2]:
            yield {**chosen, k: max(x for n, l, _ in self.shapes.values(call) if n == k for x in l)}

    def jump(self, call, target, chosen, order):
        cost = self.known[self.name(call, chosen)].get(target, 0)
        ladders = {k: l for k, l, number in self.shapes.values(call) if number}
        for k in order:
            up = [x for x in ladders[k] if x > chosen[k]]
            if up:
                more = yield {**chosen, k: up[0]}
                first, then = (self.room.get(self.name(call, {**chosen, k: x}), {}) for x in (chosen[k], up[0]))
                full = [chosen[k] + (of - first[n][0]) * (up[0] - chosen[k]) / (most - first[n][0]) for n, (most, of) in then.items() if n in first and most > first[n][0]]
                if full and min(full) < up[-1]:
                    x = int(min(full) * LIMIT_FILL_SHARE)
                    for _ in range(3):
                        if x <= chosen[k]:
                            break
                        now = yield {**chosen, k: x}
                        if now > gain(target) * cost:
                            cost, chosen = now, {**chosen, k: x}
                            break
                        over = max((most / of for most, of in self.room.get(self.name(call, {**chosen, k: x}), {}).values() if of > 0), default=0)
                        if over <= 1:
                            break
                        x = int(x / over * LIMIT_FILL_SHARE)
                    if more > gain(target) * cost:
                        cost, chosen = more, {**chosen, k: up[0]}
                    continue
            holds, breaks, at = -1, len(up), len(up) - 1
            while breaks - holds > 1:
                now = yield {**chosen, k: up[at]}
                if now > gain(target) * cost:
                    cost, chosen, holds = now, {**chosen, k: up[at]}, at
                elif now * gain(target) >= cost:
                    break
                else:
                    breaks = at
                at = (holds + breaks) // 2
            if 0 <= holds and breaks < len(up):
                lo, hi = chosen[k], up[breaks]
                for _ in range(NARROWING_ROUNDS):
                    x = (lo + hi) // 2
                    if x == lo:
                        break
                    now = yield {**chosen, k: x}
                    if now > cost:
                        cost, chosen, lo = now, {**chosen, k: x}, x
                    else:
                        hi = x

    def rise(self, money):
        todo = []
        for c in self.calls:
            for t, forms in self.wait[c].items():
                for v, small in sorted(forms.values(), key=lambda f: -f[0])[:FORMS_TO_RAISE]:
                    if not {self.name(c, small, t, way) for way in RAISE_WAYS} <= self.raised:
                        todo.append((c, t, small))
        forms = {}
        for c, t, small in todo:
            forms.setdefault(self.name(c, small), (c, small, []))[2].append(t)
        found, rows = self.follows(list(forms.values())), []
        for c, t, small in todo:
            order, top = found.get((c, self.name(c, small), t), ((), 0))
            if order:
                rows.append((top, c, t, small, order, ""))
                if len(order) > 1:
                    rows.append((top / 2, c, t, small, [order[1], order[0], *order[2:]], "other"))
                rows.append((top / 4, c, t, small, order, "beyond"))
            else:
                self.raised |= {self.name(c, small, t, way) for way in RAISE_WAYS}
        rows.sort(key=lambda x: -x[0])
        turns = collections.Counter()
        for i, (calculated, c, t, *_) in enumerate(rows):
            turns[c, t] += 1
            rows[i] = (2 if t.startswith(LEVEL_PREFIX) else int(by_time(t) or calculated < CAUSE_COST), turns[c, t], -calculated, *rows[i][1:])
        rows.sort(key=lambda x: x[:3])
        wait, run = collections.defaultdict(collections.deque), []
        for x in rows:
            wait[x[3]].append(x)
        expensive = {x[3] for x in rows if not x[0]}
        end = self.e.spent + money
        for c in expensive:
            self.purse[c] += money / len(expensive)
        while True:
            for c in sorted(wait, key=lambda c: -self.purse[c]):
                while wait[c] and self.purse[c] > 0 and len(run) < RAISES_AT_ONCE:
                    _, _, calculated, _, t, small, order, way = wait[c].popleft()
                    if self.name(c, small, t, way) not in self.raised and -calculated > gain(t) * self.best[c].get(t, (0,))[0]:
                        run.append((c, t, go := self.beyond(c, small, order) if way == "beyond" else self.jump(c, t, small, order), next(go, None)))
                        self.raised.add(self.name(c, small, t, way))
                        break
                    self.raised.add(self.name(c, small, t, way))
            run = [x for x in run if x[3]]
            if not run:
                active = [c for c in wait if wait[c] and c in expensive] or [c for c in wait if wait[c]]
                if active and (left := end - self.e.spent) > 0:
                    for c in active:
                        self.purse[c] = max(self.purse[c], 0) + left / len(active)
                    continue
                return len(rows)
            for i, ((c, t, go, form), costs) in enumerate(zip(run, self.beside([(c, form) for c, _, _, form in run]))):
                self.offer(c, form, costs)
                self.purse[c] -= self.price.get(self.name(c, form), 0)
                try:
                    run[i] = c, t, go, go.send(costs.get(t, 0))
                except StopIteration:
                    run[i] = c, t, go, None

    def narrowed(self, call, target):
        cost, chosen = self.best[call][target]
        plain = self.shapes.plain(call)
        if self.name(call, chosen, target) in self.exact:
            return
        for k, l, number in self.shapes.values(call):
            if not number or chosen[k] == plain[k] or chosen[k] not in l or l.index(chosen[k]) + 1 >= len(l):
                continue
            lo, hi = chosen[k], l[l.index(chosen[k]) + 1]
            for _ in range(NARROWING_ROUNDS):
                points = sorted({lo + (hi - lo) * i // NARROWING_POINTS for i in range(1, NARROWING_POINTS)} - {lo})
                all = self.cost(call, [{**chosen, k: v} for v in points])
                for v, costs in zip(points, all):
                    self.offer(call, {**chosen, k: v}, costs)
                got = [c.get(target, 0) for c in all]
                if not points or max(got) <= cost * (gain(target) if by_time(target) else 1):
                    hi = points[0] if points else hi
                    continue
                cost, lo = max(zip(got, points))
                chosen, hi = {**chosen, k: lo}, next((p for p in points if p > lo), hi)
        self.exact.add(self.name(call, self.best[call][target][1], target))

    def share(self):
        out = {}
        for call, l in self.best.items():
            plain = self.shapes.plain(call)
            for q in self.shapes.places(call):
                inside = {q} | self.inner(q) if q else set()
                for t, (v, _) in l.items():
                    if v >= LEAST_REFINED_COST and not t.startswith(LEVEL_PREFIX) and self.wait[call][t]:
                        for _, chosen in sorted(self.wait[call][t].values(), key=lambda f: -f[0])[:2]:
                            shape = {k: x for k, x in chosen.items() if k[0] in inside}
                            if shape != {k: x for k, x in plain.items() if k[0] in inside}:
                                out[q, text(sorted(shape.items()))] = shape
        self.shared = out

    def run(self, turns, spend, save):
        self.begin()
        self.share()
        for _ in range(turns):
            spent, start, tries = self.e.spent, time.time(), len(self.known)
            active = [c for c in self.calls if self.next(c, 1)]
            self.new = {c for c in active if self.turn(c)}
            looked = self.e.spent - spent
            rows = self.rise(RAISE_BUDGET)
            self.share()
            self.turns += 1
            if self.turns % TURNS_PER_NARROWING == 0:
                for c in self.calls:
                    for t, (v, _) in list(self.best[c].items()):
                        if t.startswith(LEVEL_PREFIX) or v >= LEAST_REFINED_COST:
                            self.narrowed(c, t)
                self.share()
            self.log(f"turn {self.turns}: {len(self.known) - tries} tries, {self.e.spent - spent:.2g} instructions, {time.time() - start:.0f}s, {looked:.2g} of it small, {rows} forms to raise, {len(active)} calls, {len(self.new)} of them found something, {len(self.shared)} objects to share, {sum(len({self.name(c, x) for f in l.values() for _, x in f.values()} - self.done) for c, l in self.wait.items())} forms wait")
            save(self.forms(), self.keep())
            if not active or self.e.spent >= spend:
                break
        return self.forms()

    def forms(self):
        out = {}
        for call, l in self.best.items():
            plain = self.shapes.plain(call)
            for t, (v, chosen) in sorted(l.items(), key=lambda x: -x[1][0]):
                if not t.startswith(LEVEL_PREFIX) and v < LEAST_REFINED_COST:
                    continue
                def fmt(p, n, x):
                    if (p, n) == MODE_KEY:
                        return f"mode={x[0]}({','.join(f'{k}={v}' for k, v in x[1])})" if x else ""
                    return f"{p + '.' if p else ''}{n}={x if len(str(x)) < 40 else '...'}"

                name = " ".join([g["note"] for g in self.given if g.get("note") and all(chosen.get((p, n)) == v for p, n, v in g["set"])] + [fmt(p, n, x) for (p, n), x in chosen.items() if x != plain[p, n]])
                f = out.setdefault((call, name), {"call": call, "name": name, "chosen": [[*k, x] for k, x in chosen.items()], "costs": {}, "levels": {}, "times": {}})
                f["levels" if t.startswith(LEVEL_PREFIX) else "times" if by_time(t) else "costs"][t.removeprefix(LEVEL_PREFIX).removeprefix(TIME_PREFIX)] = v
        return list(out.values())

    def tell(self):
        for f in self.forms():
            self.log(f"{f['call']}: {f['name']}: " + ", ".join([f"{t} {v:.3g}" for t, v in [*f["costs"].items(), *f["levels"].items()]] + [f"by time {v:.3g}" for v in f["times"].values()]))

    def inner(self, q):
        out, todo = set(), [q]
        while todo:
            for a in self.e.schema.calls[self.shapes.maker[todo.pop()]]["args"][1:]:
                if is_object(a) and a["of"] in self.shapes.maker and a["of"] not in out | {q}:
                    out.add(a["of"])
                    todo.append(a["of"])
        return out


def explore(engine, money, seed=0, log=None):
    if money <= 0:
        return [], {}
    prev = getattr(engine, "record_finds", True)
    engine.record_finds = False
    try:
        end = engine.spent + money
        small = min(max(SMALL_FORM_PRICE, money / 500), max(LEAST_GUESSED_PRICE, money / 20))
        turn_cap, rise_cap = min(SHAPE_RUN_CAP, max(SHORT_RUN_CAP, 5 * small)), max(SHAPE_RUN_CAP, money)
        s = Search(engine, log or getattr(engine, "log", lambda *_: None), money=0.25 * money, seed=seed, collect=True, postpone=0, cap=turn_cap, small_price=small, spend_end=end, include_outside=False)
        if not s.calls:
            return [], {}
        s.begin()
        s.share()
        for _ in range(EXPLORE_TURNS):
            if engine.spent >= end:
                break
            active = [c for c in s.calls if s.next(c, 1)]
            if not active:
                break
            s.cap = turn_cap
            s.money = max(0, (end - engine.spent) * 0.35 / len(active))
            s.new = {c for c in active if s.turn(c)}
            if engine.spent < end:
                s.cap = rise_cap
                s.rise(max(0, end - engine.spent))
            s.share()
            s.turns += 1
        if hasattr(engine, "journal"):
            engine.journal.read()
        return s.forms(), s.collect
    finally:
        engine.record_finds = prev


def main():
    ap = argparse.ArgumentParser(prog="shapes")
    ap.add_argument("component", help="name of the adapter")
    ap.add_argument("--adapter", required=True, help="folder of the worker")
    ap.add_argument("--jobs", type=int, default=max(1, len(os.sched_getaffinity(0)) // 3), help="processes")
    ap.add_argument("--out", required=True, help="file for the results")
    ap.add_argument("--from", dest="earlier", help="an earlier result, to go on from there")
    ap.add_argument("--turns", type=int, default=12, help="turns after which it ends")
    ap.add_argument("--seed", type=int, default=0, help="which tenth of the changes waits")
    ap.add_argument("--spend", type=float, default=1e19, help="instructions after which no new turn begins")
    ap.add_argument("--only", nargs="*", help="calls to look at")
    ap.add_argument("--money", type=float, default=TURN_BUDGET, help="instructions for one call in one turn")
    ap.add_argument("--values", help="a file with one change for each line: {\"set\": [[kind of object or \"\", argument, value], ...], \"calls\": [...]}")
    a = ap.parse_args()
    e = Engine(Path(a.adapter), UNLIMITED_BUDGET, a.jobs, print, record=False)
    try:
        if a.only:
            e.schema.calls = {n: c if n in a.only or n in e.schema.build else {**c, "auto": True} for n, c in e.schema.calls.items()}
        given = [json.loads(l) for l in Path(a.values).read_text().splitlines() if l.strip()] if a.values else ()
        kept = json.loads(Path(a.earlier).read_text()).get("kept") if a.earlier else None
        s = Search(e, lambda m: print(m, file=sys.stderr, flush=True), given, a.money, kept, a.seed)

        def save(forms, kept):
            new = Path(a.out + ".new")
            new.write_text(json.dumps({"component": a.component, "forms": forms, "kept": kept}))
            new.replace(a.out)

        out = s.run(a.turns, a.spend, save)
        s.tell()
        print(f"{len(out)} forms, {e.spent:.3g} instructions, {s.before + e.spent:.3g} with earlier runs")
    finally:
        e.close()


if __name__ == "__main__":
    main()
