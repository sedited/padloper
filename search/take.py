from __future__ import annotations

import collections
import fcntl
import json
import math
import os
import re
import subprocess
import tempfile
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
from types import SimpleNamespace

import heap
import places as causes
import replay
from engine import (
    CAUSE_COST, CLEARLY_MORE, COST_CLASS_FACTOR, HIGH_LEVEL_SHARE, INSTRUCTIONS_PER_SECOND, LEAST_RATE, LEAST_TIME_LEAD,
    LOOP_ROUNDS, OUTSIDE, PART_SEPARATOR, STEADY_SHARE, Schema, by_time, estimated_time, in_turns, instructions, loop_key, loop_left, loop_rare,
    loop_rates, loop_settled, loop_span, made_by, priced,
)
from project import place
from steps import by_operator, clock_int_args, count, labelled, later, names, nodes, outside, text, without, wrapped_leaves

REPLAY_CAP, LEAST_SAVED_COST, LONGEST_LINE, LONG_LINES = 2e11, 1e5, 20000, 1e7
SMALL_CAUSE_SHARE = 0.1
# chosen: twice the most that came together for one target in a long run
CAUSES_BESIDE = 4
SAVED_VALUE_SHARE, NEAR_BEST_SHARE = 0.98, 0.9
BEGUN_ROUNDS, SAVED_ROUNDS, WHOLE_PROGRAMS = (0, 2), 4, 20
LEAST_RATES = LEAST_RATE, INSTRUCTIONS_PER_SECOND / 2
TIME_COLUMN = "time_"
# an instruction takes about 0.075 ns where nothing misses the cache, on the processor of price.json
ESTIMATE_PER_SECOND = 13.3e9
DAY_S = 24 * 3600
LEAST_METER_TOP, STATES_OF_THE_SAME_LEVELS = 8, 2


def component(path, data, known):
    if isinstance(data, dict):
        return data.get("component")
    named = {r["component"] for r in data if "component" in r}
    if named:
        return named.pop() if len(named) == 1 else None
    parts = {p for part in Path(path).parts for p in (part, part.split(".")[0])}
    return max(parts & set(known), key=len, default=None)


def origin(path, row, seed):
    remembered = ", which began with a saved one" if row.get("saved") else ""
    return f"{'/'.join(Path(path).parts[-3:])}, seed {row.get('seed', seed)}{remembered}"


def begun(schema, program, rounds):
    at, tail = program["loop"]["from"], program["steps"][program["loop"]["from"]:]
    if not rounds:
        return program
    steps = [*program["steps"][:at], {"n": rounds, "s": tail}, *later(schema, tail, rounds)]
    return {"steps": steps, "loop": {**program["loop"], "from": at + 1, "to": len(steps) - 1}}


class Take:
    def __init__(self, name, folder, saved):
        self.name, self.worker = name, folder / "worker"
        self.s = Schema(json.loads((folder / "schema.json").read_text()))
        self.saved, self.told = [{**d} for d in saved], []
        self.rare = loop_rare(self.s)
        self.clock = clock_int_args(self.s)

    def ticks(self, steps):
        for s in steps:
            for n in nodes(s):
                for a in self.clock.get(n.get("c"), ()):
                    if isinstance(n["a"].get(a), int):
                        yield n, a

    def sooner(self, program, good):
        for most in self.s.raw["waits"]:
            p = json.loads(json.dumps(program))
            for n, a in self.ticks(p["steps"]):
                n["a"][a] = min(n["a"][a], most)
            if p == program or good(p):
                return p
        return program

    def unlikely(self, steps):
        rare = {n: sum(count(s) for s in steps for s in wrapped_leaves(s) if n in names(s)) for n in self.rare}
        idle = max((n["a"][a] * n.get("n", 1) for n, a in self.ticks(steps)), default=0)
        return [f"{sum(rare.values()):,} times {' or '.join(n for n, k in rare.items() if k)}"] * (sum(k * self.rare[n] for n, k in rare.items()) > 7 * DAY_S) + [f"{idle / DAY_S:,.0f} days without anything else"] * (idle > DAY_S)

    def ask(self, program):
        a = replay.run(self.worker, {"digest": "none", **program, "max_ins": int(REPLAY_CAP)})
        return a if a.get("ok") and not a.get("stopped") and not a.get("odd") else None

    def expensive_calls(self, steps):
        a = self.ask({"steps": steps})
        return {n: c["max"] for n, c in a["calls"].items() if c["max"] > replay.LEAST_REPORTED_COST} if a else {}

    def replayed(self, d):
        a = replay.run(self.worker, d["program"])
        return {t: v for t in d["costs"] if (v := replay.cost(a, t))}

    def loop(self, program, rounds=LOOP_ROUNDS):
        a = self.ask({"steps": program["steps"], "loop": {**program["loop"], "rounds": rounds}, "digest": "end"})
        now = (loop_settled(a["loop"]) or loop_left(a, len(a["loop"]["ins"]) // 2)) if a and a["loop"]["calls"] else None
        if not now or now[1] <= 0:
            return None
        now, tail = now[:3], program["steps"][program["loop"]["from"]:]
        return SimpleNamespace(key=(*loop_key(self.s, tail, a), bool(outside(self.s, program["steps"]))), rates=loop_rates(*now, loop_span(self.s, tail), self.s.speed), a=a["loop"])

    def whole(self, program):
        a = self.ask({"steps": program["steps"]})
        some = [s for z, s in zip(program["steps"], a["steps"]) if not outside(self.s, [z])] if a else ()
        sent = sum(s["sent"] for s in some)
        return sum(s["ins"] for s in some) / sent if sent else 0

    def steady(self, row):
        plain = {"steps": row["program"]["steps"], "loop": {**row["program"]["loop"], "rounds": SAVED_ROUNDS}}
        timed = {**plain, "loop": {**plain["loop"], "pass": row.get("pass_s") or 0}}
        full = self.loop(timed)
        for rounds in BEGUN_ROUNDS if full and full.rates[self.s.rates.index(row["list"])] >= STEADY_SHARE * row[row["list"]] else ():
            for program in (plain, timed):
                p = begun(self.s, program, rounds)
                x = self.loop(p, SAVED_ROUNDS)
                if x and x.a["stable"] and x.key == full.key and all(v >= SAVED_VALUE_SHARE * w for v, w in zip(x.rates, full.rates)):
                    def good(q, least=x.rates):
                        y = self.loop(q, SAVED_ROUNDS)
                        return y and y.a["stable"] and y.key == full.key and all(v >= SAVED_VALUE_SHARE * w for v, w in zip(y.rates, least))
                    return full, {"costs": {"loop": x.a["cost"]}, "program": self.sooner(p, good)}
        return full, None

    def put(self, d, what, row, instead=()):
        text = json.dumps(d["program"]["steps"])
        if len(json.dumps(d)) >= LONGEST_LINE or any(json.dumps(s["program"]["steps"]) == text for s in self.saved):
            return None
        if why := self.unlikely(d["program"]["steps"]):
            self.told.append((f"{what} needs {' and '.join(why)}, not taken", row["from"], None))
            return None
        costs = self.replayed(d)
        if not costs:
            return None
        keep = [s for s in self.saved if not any(s is x for x in instead)]
        self.told.append((what, row["from"], len(self.saved) - len(keep)))
        self.saved = [*keep, {**d, "costs": costs, "from": row["from"]}]
        return self.saved[-1]

    def take_loops(self, rows, pool):
        return [self.take_loops_of([r for r in rows if bool(r.get("settings")) == apart], pool, apart) for apart in (False, True)][0]

    def take_loops_of(self, rows, pool, apart):
        known = [(self.loop(d["program"]), d) for d in self.saved if "loop" in d["program"] and bool(outside(self.s, d["program"]["steps"])) == apart]
        for i, rate in enumerate(self.s.rates):
            mine, best = [r for r in rows if r["list"] == rate and r[rate] >= LEAST_RATES[i]], {}
            for r in sorted(mine, key=lambda r: -r[rate]):
                best.setdefault((r["who"], r["call"], apart), r)
            had = {x.key: 0 for x, _ in known if x}
            for x in (x for x, _ in known if x):
                had[x.key] = max(had[x.key], x.rates[i])
            most = max([*had.values(), *(r[rate] for r in best.values())], default=0)
            best = {k: r for k, r in best.items() if r[rate] >= SAVED_VALUE_SHARE * (had[k] if k in had else NEAR_BEST_SHARE * most)}
            new = [(x, d, r) for r, (x, d) in zip(best.values(), pool.map(self.steady, best.values()))]
            self.told += [(f"{r['call']}: {rate} {r[rate]:,.4g} has no steady form", r["from"], None) for x, d, r in new if not d]
            new = sorted(((x, d, r) for x, d, r in new if d), key=lambda t: -t[0].rates[i])
            top = max([x.rates[i] for x, *_ in new] + [x.rates[i] for x, _ in known if x], default=0)
            for x, d, r in new:
                have = max(((y, old) for y, old in known if y and y.key == x.key), key=lambda t: t[0].rates[i], default=None)
                value, before = x.rates[i], have[0].rates[i] if have else 0
                if value > before * (1 if value == top else CLEARLY_MORE) and (have or value >= NEAR_BEST_SHARE * top):
                    worse = [have[1]] if have and all(v <= w for v, w in zip(have[0].rates, x.rates)) else []
                    if put := self.put(d, f"{x.key[1]}: {rate} {before:,.4g} -> {value:,.4g}", r, worse):
                        known = [(y, old) for y, old in known if not any(old is w for w in worse)] + [(x, put)]
        return max((x.rates[0] for x, _ in known if x), default=0)

    def take_finds(self, rows, pool, dense):
        all_known, own = {False: {}, True: {}}, lambda d: bool(set().union(*map(names, d["program"]["steps"])) & self.s.settings or d.get("operator"))
        for d in self.saved:
            for t, v in d["costs"].items():
                all_known[own(d)][t] = max(v, all_known[own(d)].get(t, 0))
        for r in sorted(rows, key=lambda r: -r["claim"]):
            t, known = r["target"][5:], all_known[own(r)]
            if not r["target"].startswith("call:") or r["claim"] < LEAST_SAVED_COST or r["claim"] <= replay.SLOWER_FACTOR * known.get(t, 0):
                continue
            first = self.expensive_calls(r["program"]["steps"])
            if first.get(t, 0) > replay.SLOWER_FACTOR * known.get(t, 0):
                steps = self.sooner({"steps": r["program"]["steps"]}, lambda p: self.expensive_calls(p["steps"]).get(t, 0) >= SAVED_VALUE_SHARE * first[t])["steps"]
                costs = self.expensive_calls(steps)
                covered = [d for d in self.saved if "loop" not in d["costs"] and own(d) == own(r) and all(v <= costs.get(n, 0) for n, v in d["costs"].items() if v > replay.LEAST_REPORTED_COST)]
                if self.put({"costs": costs, "program": {"steps": steps}, **({"operator": True} if r.get("operator") else {})}, f"{t}: cost {known.get(t, 0):,} -> {costs[t]:,}", r, covered):
                    known.update({n: max(v, known.get(n, 0)) for n, v in costs.items()})
        for apart in (False, True):
            self.take_whole([r for r in rows if bool(outside(self.s, r["program"]["steps"])) == apart], pool, 0 if apart else dense, apart)

    def take_whole(self, rows, pool, dense, apart):
        expensive = sorted((r for r in rows if r["target"].startswith("step:") and r["claim"] >= LEAST_SAVED_COST), key=lambda r: r["claim"])
        distinct = list({json.dumps(r["program"]["steps"]): r for r in expensive}.values())[-WHOLE_PROGRAMS:]
        had = max(pool.map(self.whole, [d["program"] for d in self.saved if "loop" not in d["program"] and bool(outside(self.s, d["program"]["steps"])) == apart]), default=0)
        value, r = max(zip(pool.map(lambda r: self.whole(r["program"]), distinct), distinct), key=lambda t: t[0], default=(0, None))
        if r and apart:
            had = max(had, self.whole({"steps": without(r["program"]["steps"], self.s.outside)}))
        if value > CLEARLY_MORE * max(dense, had):
            steps = self.sooner({"steps": r["program"]["steps"]}, lambda p: self.whole(p) >= SAVED_VALUE_SHARE * value)["steps"]
            self.put({"costs": self.expensive_calls(steps), "program": {"steps": steps}, **({"operator": True} if by_operator(self.s, steps) else {})}, f"whole input: {self.s.rates[0]} {max(dense, had):,.4g} -> {value:,.4g}", r)


def states_by_high_levels(states):
    top, out = {}, {}
    for d in states:
        for m, v in d["meters"].items():
            top[m] = max(top.get(m, 0), v or 0)
    for d in sorted(states, key=lambda d: d["spent"]):
        out.setdefault(frozenset(d.get("settings", ())) | frozenset([OUTSIDE] * bool(d.get("operator"))) | frozenset(m for m, v in d["meters"].items() if top[m] > LEAST_METER_TOP and (v or 0) >= HIGH_LEVEL_SHARE * top[m]), []).append(d)
    return out


def calls_that_differ(a, b, least=LEAST_SAVED_COST):
    if "light" not in a or "light" not in b:
        return 0
    costs = [sorted(max(least, d["light"].get(n, 0)) for d in (a, b)) for n in {*a["light"], *b["light"]}]
    return sum(high >= COST_CLASS_FACTOR * low for low, high in costs)


def built_differently(states, least=LEAST_SAVED_COST):
    groups = [states[:1]]
    while len(groups) < STATES_OF_THE_SAME_LEVELS:
        other = max(states, key=lambda d: min(calls_that_differ(d, g[0], least) for g in groups))
        if not min(calls_that_differ(other, g[0], least) for g in groups):
            break
        groups.append([other])
    for d in states:
        if not any(d is g[0] for g in groups):
            min(groups, key=lambda g: calls_that_differ(d, g[0], least)).append(d)
    return groups


def standing(d):
    return bool(d.get("settings")), bool(d.get("operator"))


def usual(d):
    return not any(standing(d))


def dearest(lines):
    finds = [d for d in lines if d["what"] == "find"]
    return max((instructions(d) for d in [d for d in finds if usual(d)] or finds), default=0)


def least_saved(most):
    return LEAST_SAVED_COST * min(1, most / CAUSE_COST)


def least_cause(most):
    return CAUSE_COST if most >= CAUSE_COST else SMALL_CAUSE_SHARE * most


def without_heap(d):
    return {k: v for k, v in d.items() if k not in heap.COLUMNS}


def note_heap(lines, found):
    for d in lines:
        if steady(d) and not d.get("old"):
            d.update(found.get(json.dumps(d["program"]["steps"]), {}))


def steady(d):
    return d["what"] == "loop" and "list" in d


def kind_of_loop(d):
    return d["list"], d["call"], bool(d.get("settings"))


def timed(d):
    if "l2" not in d or "idle_s" not in d:
        return d
    estimate = estimated_time(d["ins"], d["kins"], d["l2"])
    each = lambda rate: d["sent"] if rate != "per_second" else max(d["apart_s"], d["idle_s"] + estimate / ESTIMATE_PER_SECOND)
    return {**d, **{TIME_COLUMN + rate: estimate / each(rate) for rate in d if rate.startswith("per_")}}


def unseen_kernel(d):
    return d["what"] == "find" and "misses" in d and "kernel" not in d


def alike(a, b):
    return causes.common(a["places"], b["places"]) >= causes.SAME_CAUSE_SHARE


def only_causes(lines):
    known, apart = [d for d in lines if d["what"] == "find" and d.get("places") and not d.get("beside")], collections.Counter()
    for d in sorted((d for d in lines if d.get("beside")), key=lambda d: -d["cost"]):
        if apart[d["target"], standing(d)] == CAUSES_BESIDE or any(standing(x) == standing(d) and x["cost"] >= replay.CHEAPER_FACTOR * d["cost"] and alike(d, x) for x in known):
            d["gone"] = True
        else:
            known.append(d)
            apart[d["target"], standing(d)] += 1
    gone = [(d["cost"], "beside") for d in lines if d.get("beside") and d.get("gone")]
    lines[:] = [d for d in lines if not d.get("gone")]
    return gone


class Memory:
    kept = None, ()

    def __init__(self, folder, component, schema=None):
        self.component, self.path, self.schema = component, Path(folder) / f"{component}.jsonl", schema

    def lines(self):
        if not self.path.exists():
            return []
        file = self.path.stat()
        now = file.st_ino, file.st_mtime_ns, file.st_size
        seen, lines = self.kept
        if seen != now:
            lines = self.read()
            self.kept = now, lines
        return [{**d} for d in lines]

    def read(self):
        lines = [timed(priced(json.loads(line))) for line in self.path.read_text().splitlines()] if self.path.exists() else []
        return [labelled(self.schema, d) for d in lines] if self.schema and self.schema.outside else lines

    def of(self, what):
        return [d for d in self.lines() if d["what"] == what]

    def dearest(self):
        return dearest(self.lines())

    def learned(self):
        return [[d["call"], d["argument"], d["value"]] for d in self.of("value")]

    def change(self, f):
        self.path.parent.mkdir(parents=True, exist_ok=True)
        lock = os.open(self.path.parent, os.O_RDONLY)
        try:
            fcntl.flock(lock, fcntl.LOCK_EX)
            lines = self.read()
            out = f(lines)
            new = self.path.with_suffix(".new")
            new.write_text("".join(json.dumps(d, separators=(",", ":")) + "\n" for d in lines))
            os.replace(new, self.path)
            return out
        finally:
            os.close(lock)

    def worker(self, key):
        def f(lines):
            old = next((d for d in lines if d["what"] == "worker"), None)
            if old and old["key"] == key:
                return False
            for d in lines:
                d.pop("crossed", None)
                d.pop("tried_s", None)
                d.pop("ended_s", None)
                if old and (d["what"] == "find" or steady(d)):
                    d["old"] = True
            lines[:] = [{"what": "worker", "key": key}, *(without_heap(d) for d in lines if d["what"] not in ("worker", "form", "woken"))]
            return bool(old)
        return self.change(f)

    def add(self, new, left=None):
        left = [] if left is None else left

        def f(lines):
            most = {k: dearest([d for d in [*lines, *new] if standing(d) == k]) for k in {*map(standing, [*lines, *new])}}
            least = least_saved(dearest([*lines, *new]))
            number, gains, places = max((d.get("n", 0) for d in lines), default=0), [], {}
            first = number

            def part(d):
                return kind_of_loop(d) if steady(d) else (d["target"].split(":", 1)[1].split(PART_SEPARATOR)[-1], by_time(d["target"]), *standing(d))
            known, unseen = {}, set()
            program = lambda d: json.dumps(d["program"]["steps"], sort_keys=True)

            def parts(d):
                if d["what"] != "find":
                    return {part(d)}
                name, slow, own, inside = part(d)
                names = {name, *([d["target"].split(":", 1)[1].split(PART_SEPARATOR)[0]] if slow else [])}
                return {(n, slow, own, apart) for n in names for apart in (inside, False)}

            def known_for(d):
                return max(known.get(k, 0) for k in parts(d))

            def know(d):
                known[part(d)] = max(known.get(part(d), 0), d["cost"])
                if d["what"] == "find":
                    name, _, *own = part(d)
                    known[name, True, *own] = max(known.get((name, True, *own), 0), d.get("estimate", d["cost"]))
                    if unseen_kernel(d):
                        unseen.add(((name, True, *own), program(d)))
            for d in lines:
                if d["what"] == "find" or steady(d):
                    know(d)
            for d in lines:
                places.setdefault(self.place(d), d)
            beside = lambda d: [x for x in lines if x.get("beside") and self.place({**x, "beside": 0}) == self.place(d)]
            for d in new:
                if d["what"] == "find" and d["cost"] < least_saved(most[standing(d)]):
                    left.append((d["cost"], False))
                    continue
                old = None if d["what"] == "state" else places.get(self.place(d))
                size = lambda out: sum(n for n in (len(json.dumps(without_heap(x))) for x in [d, *lines] if x is not out and (usual(x) or not usual(d))) if n >= LONGEST_LINE)
                apart = d["what"] == "find" and old is not None and old.get("places") and min(d["cost"], old["cost"]) >= least_cause(most[standing(d)]) and not (d.get("places") and alike(d, old))
                if apart and d.get("places") and not self.better(d, old):
                    same = next((x for x in beside(d) if alike(d, x)), None)
                    d, old = {**d, "beside": same["beside"] if same else number + 1}, same
                apart = apart and (d.get("beside") or size(None) <= LONG_LINES)
                if len(json.dumps(without_heap(d))) >= LONGEST_LINE and not ((d["what"] == "state" or d["what"] == "find" and d["cost"] > replay.SLOWER_FACTOR * known_for(d)) and size(None if apart else old) <= LONG_LINES):
                    if d["what"] == "find" and (old is None or self.better(d, old)):
                        left.append((d["cost"], True))
                    elif d["what"] == "state":
                        left.append((0, None))
                    continue
                if old is None and d["what"] == "find" and by_time(d["target"]) and d["cost"] <= LEAST_TIME_LEAD * known_for(d):
                    continue
                if old is not None and not self.better(d, old):
                    if old.get("old") and d["what"] == "find" and not d.get("old"):
                        old.pop("old")
                    if steady(d) and d["program"] == old["program"]:
                        old.update({k: v for k, v in d.items() if k not in old and (type(v) in (int, float) or k in heap.COLUMNS)})
                    continue
                number += 1
                line = {**d, "n": number}
                if old is not None and apart and not d.get("beside"):
                    old["beside"] = number
                    places[self.place(old)] = old
                    lines.append(line)
                elif old is not None:
                    lines[next(i for i, x in enumerate(lines) if x is old)] = line
                else:
                    lines.append(line)
                places[self.place(line)] = line
                if d["what"] != "state":
                    again = d["what"] == "find" and by_time(d["target"]) and any((k, program(d)) in unseen for k in parts(d))
                    gains.append(("again" if again else d["what"], self.place(d), known_for(d) if d["what"] == "find" or steady(d) else 0, d.get("cost", 0), line))
                if d["what"] == "find" or steady(d):
                    know(d)
            for kind, l in [(kind, l) for kind, alike in states_by_high_levels([d for d in lines if d["what"] == "state"]).items() for l in built_differently(alike, least)]:
                had = any(d["n"] <= first or "crossed" in d for d in l)
                for mark in {d["crossed"] for d in l if "crossed" in d}:
                    l[0]["crossed"] = mark
                if not had:
                    gains.append(("state", " ".join(sorted(kind)), None, 0, l[0]))
                for d in l[1:]:
                    d["gone"] = True
            lines[:] = [d for d in lines if not d.get("gone")]
            left.extend(only_causes(lines))
            return [g for g in gains if g[-1]["what"] != "find" or not g[-1].get("gone")]
        return self.change(f)

    @staticmethod
    def place(d):
        own = ["settings"] * bool(d.get("settings")) + ([d["beside"]] if d.get("beside") else [])
        if steady(d):
            return json.dumps(["loop", d["list"], d["who"], d["call"], *own])
        return {"find": lambda: json.dumps([d["target"], d.get("a", ""), d.get("operator", False), *own]),
                "woken": lambda: json.dumps(["woken", d["call"], [s["c"] if "c" in s else sorted(names(s)) for s in d["program"]["steps"]], *own]),
                "form": lambda: json.dumps([d["form"]["call"], d["form"]["name"]]),
                "later": lambda: json.dumps([d["target"], d.get("a", ""), d.get("operator", False), "later", *own]),
                "open": lambda: json.dumps(["open", d["list"], d["program"]]),
                "value": lambda: json.dumps([d["call"], d["argument"], d["value"]])}.get(d["what"], lambda: json.dumps(d.get("program", d["what"])))()

    @staticmethod
    def better(new, old):
        if steady(new) or new["what"] == "woken":
            return bool(old.get("old")) or new.get("cost", 0) > old.get("cost", 0)
        return new.get("cost", 0) > (LEAST_TIME_LEAD if by_time(old.get("target", "")) else 1 if old.get("old") else replay.SLOWER_FACTOR) * old.get("cost", 0)

    def crossed(self, number, mark):
        def f(lines):
            for d in lines:
                if d.get("n") == number:
                    d["crossed"] = mark
        self.change(f)

    def drop(self, numbers):
        self.change(lambda lines: lines.__setitem__(slice(None), [d for d in lines if d.get("n") not in numbers]))


def lines_of_result(d, source):
    out, peaks = [], collections.defaultdict(dict)
    for p in d.get("peaks", ()):
        peaks[text(p["program"]["steps"])][p["call"]] = {k: p[k] for k in (*heap.PEAK_FIELDS, "sent") if k in p}
    for r in d.get("results", ()):
        if r.get("claim"):
            out.append({"what": "find", "target": r["target"], "a": r.get("a", "").split(" ")[0], "operator": r.get("operator", False), "cost": r["estimate" if by_time(r["target"]) else "claim"], "program": {"steps": r["program"]["steps"]}, "from": source, **({"instructions": r["claim"]} if by_time(r["target"]) else {}),
                        **{k: r[k] for k in ("cut", "price", "alone", "sent", "estimate", "kernel", "misses", "places", "step") if r.get(k) is not None}, **({"peaks": high} if (high := peaks.pop(text(r["program"]["steps"]), None)) else {})})
    for r in d.get("later", ()):
        out.append({"what": "later", "target": r["target"], "a": r["a"].split(" ")[0], "operator": r["operator"], "cost": r["cost"], "price": r["price"], "cut": r["cut"], "program": {"steps": r["program"]["steps"]}, "from": source})
    for r in d.get("woken", ()):
        steps = (r.get("program") or {}).get("steps") or r.get("steps")
        if steps:
            out.append({"what": "woken", "call": r["call"], "cost": r.get("cost", 0), "program": {"steps": steps}, **({"moving": r["moving"]} if r.get("moving") else {}), "from": source})
    return out + [{"what": "value", "call": call, "argument": name, "value": v, "from": source} for call, name, v in d.get("learned", ())]


def remembered_groups(lines):
    states, finds = [(json.dumps(d["program"]["steps"])[:-1] + ",", d) for d in lines if d["what"] == "state"], {}
    states, alone = sorted(states, key=lambda t: -len(t[0])), []
    for _, s in states:
        finds[s["n"]] = []
    for d in lines:
        if d["what"] == "find":
            d, raw = {**d, "cost": instructions(d)}, json.dumps(d["program"]["steps"])
            state = next((s for head, s in states if raw.startswith(head)), None)
            finds[state["n"]].append(d) if state else alone.append((None, [d]))
    return sorted([*((s, finds[s["n"]]) for _, s in states), *alone], key=lambda t: -max((d["cost"] for d in t[1]), default=0))


def read_memory_inputs(paths):
    lines = [json.loads(line) for path in paths for line in Path(path).read_text().splitlines() if line.strip()]
    finds = [{"target": d["target"], "claim": instructions(d), "program": d["program"]} for d in sorted((d for d in lines if d.get("what") == "find"), key=lambda d: -d["n"])]
    woken = [{"call": d["call"], "cost": d.get("cost", 0), "program": d["program"], **({"moving": d["moving"]} if d.get("moving") else {})} for d in lines if d.get("what") == "woken" and "program" in d]
    known_loops = [d for d in lines if d.get("what") in ("loop", "open")]
    return {"results": finds, "woken": woken, "seed": 0}, known_loops


def read_woken_inputs(paths, component):
    seen, out = set(), []
    for f in paths:
        p = Path(f)
        if p.suffix == ".jsonl":
            if p.stem != component:
                continue
            rows = [d for line in p.read_text().splitlines() if line.strip() for d in [json.loads(line)] if isinstance(d, dict) and d.get("what") == "woken"]
        else:
            d = json.loads(p.read_text())
            rows = (d.get("woken") or ()) if isinstance(d, dict) and d.get("component") == component else ()
        for r in rows:
            steps = isinstance(r, dict) and ((r.get("program") or {}).get("steps") or r.get("steps"))
            if steps and (key := text(steps)) not in seen:
                seen.add(key)
                out.append(steps)
    return out


def read_component_programs(paths):
    def loops_in_turns(rows, value):
        return [(value(r), r["program"], {}) for r in in_turns(sorted(rows, key=lambda r: -value(r)), lambda r: r.get("list"))]

    for f in paths:
        if Path(f).suffix == ".jsonl":
            lines = [json.loads(line) for line in Path(f).read_text().splitlines() if line.strip()]
            if not lines:
                continue
            if any("what" in d for d in lines):
                rows = []
                for state, finds in remembered_groups(lines):
                    prior = {"steps": len(state["program"]["steps"]), "meters": state["meters"], "spent": state["spent"]} if state else {}
                    rows += [(d["cost"], d["program"], prior) for d in finds] or [(0, state["program"], prior)]
                woken = [(d.get("cost", 0), {"steps": steps}, {}) for d in lines if d.get("what") == "woken" and (steps := (d.get("program") or {}).get("steps") or d.get("steps"))]
                yield Path(f).stem, rows + loops_in_turns([d for d in lines if d.get("what") in ("loop", "open")], lambda d: d["cost"]) + woken
            else:
                yield Path(f).stem, [(max(d["costs"].values()), d["program"], {}) for d in lines]
        else:
            d = json.loads(Path(f).read_text())
            if isinstance(d, dict) and "component" in d:
                res = [(r["claim"], r["program"], (r.get("measured") or {}).get("state") or {}) for r in (d.get("results") or ())]
                woken = [(r.get("cost", 0), {"steps": steps}, {}) for r in (d.get("woken") or ()) if isinstance(r, dict) and (steps := (r.get("program") or {}).get("steps") or r.get("steps"))]
                yield d["component"], res + woken
            for name in dict.fromkeys(r["component"] for r in d) if isinstance(d, list) else ():
                yield name, loops_in_turns([r for r in d if r["component"] == name], lambda r: r.get(r.get("list"), 0))


def worth_a_turn(d, seconds):
    return seconds > CLEARLY_MORE * d.get("tried_s", 0)


def lines_of_loops(rows, source):
    out = []
    for r in sorted(rows, key=lambda r: not r.get("saved")):
        if "share" in r or r.get("unconfirmed"):
            out.append({**{k: v for k, v in r.items() if not isinstance(v, (list, dict))}, "list": r["list"], "what": "open" if r.get("unconfirmed") else "loop", "cost": r[r["list"]], "program": r["program"], "from": source})
    return out


def better_loops(gains):
    out = []
    for _, _, before, now, line in gains:
        least = LEAST_RATES[line["list"] == "per_second"] if steady(line) else math.inf
        if now >= least and (now > CLEARLY_MORE * before if before else not line.get("saved")):
            out.append((before if before >= least else 0, now, line))
    return out


def doublings(gains, least=CAUSE_COST):
    return sum(math.log2(now / before) if before else 1 for before, now, _ in better_loops(gains)) + sum(math.log2(now / max(least / 2, before or 0)) for what, _, before, now, line in gains if what == "find" and now >= least and now > max(least / 2, (LEAST_TIME_LEAD if by_time(line["target"]) else 1) * (before or 0)))


def branch(root, name, files, note):
    def git(*args, **k):
        return subprocess.run(["git", "-C", str(root), *args], check=True, capture_output=True, text=True, **k).stdout.strip()
    with tempfile.TemporaryDirectory() as folder:
        env = {**os.environ, "GIT_INDEX_FILE": str(Path(folder) / "index")}
        git("read-tree", "HEAD", env=env)
        for path, text in files.items():
            git("update-index", "--add", "--cacheinfo", f"100644,{git('hash-object', '-w', '--stdin', input=text)},{path}", env=env)
        commit = git("commit-tree", git("write-tree", env=env), "-p", "HEAD", input=note)
    git("branch", name, commit)
    return commit


def take(paths, folder, saved, jobs):
    data = {p: json.loads(Path(p).read_text()) for p in paths}
    out = {}
    for p, d in data.items():
        c = component(p, d, saved)
        if any(r.get("on") for r in ([d] if isinstance(d, dict) else d)):
            raise SystemExit(f"{p}: found with an option of the worker on, saved programs are run without")
        if not c:
            raise SystemExit(f"{p}: it does not say of which component it is")
        found, runs = out.setdefault(c, ([], []))
        if isinstance(d, dict):
            found += [{**r, "from": origin(p, r, d.get("seed"))} for r in [*d["results"], *d.get("variants", ())]]
        else:
            runs += [{**r, "from": origin(p, r, None)} for r in d if "share" in r and not r.get("hand")]
    done = {}
    with ThreadPoolExecutor(jobs) as pool:
        for n in sorted(made_by([*out.values(), *(saved.get(c, []) for c in out)])):
            folder(n)
        for c, (found, runs) in sorted(out.items()):
            t = done[c] = Take(c, folder(c), saved.get(c, []))
            t.take_finds(found, pool, t.take_loops(runs, pool))
            print(*told({c: t}), sep="\n", flush=True)
    return done


def told(done):
    lines = []
    for c, t in done.items():
        for what, source, gone in t.told:
            lines.append(f"{c}: {what} ({source})" + (f", instead of {gone} saved" if gone else ""))
    return lines


def main(paths, folder, entries, name, jobs):
    place("corpus").mkdir(parents=True, exist_ok=True)
    found = subprocess.run(["git", "-C", str(place("corpus")), "rev-parse", "--show-toplevel"], capture_output=True, text=True)
    if found.returncode:
        raise SystemExit(f"{place('corpus')} is in no git repository: what is taken goes on a branch of its own")
    root = Path(found.stdout.strip())
    if not re.fullmatch(r"[\w./-]+", name) or not subprocess.run(["git", "-C", str(root), "rev-parse", "-q", "--verify", f"refs/heads/{name}"], capture_output=True).returncode:
        raise SystemExit(f"{name}: no name for a new branch")
    if subprocess.run(["git", "-C", str(root), "status", "--porcelain", "--", str(place("corpus"))], check=True, capture_output=True, text=True).stdout:
        raise SystemExit("the saved programs have changes that are not committed")
    saved = {}
    for _, d in entries:
        saved.setdefault(d["component"], []).append({k: v for k, v in d.items() if k != "component"})
    done = take(paths, folder, saved, jobs)
    lines = told(done)
    print(*[] if lines else ["nothing to take"], sep="\n")
    files = {str((place("corpus") / f"{c}.jsonl").relative_to(root)): replay.text(t.saved) for c, t in done.items() if any(gone is not None for *_, gone in t.told)}
    if files:
        commit = branch(root, name, files, "saved programs from new results\n\n" + "\n".join(lines) + "\n")
        print(f"\nbranch {name}, commit {commit[:10]}: to be read before it is merged; the files here are as they were")
