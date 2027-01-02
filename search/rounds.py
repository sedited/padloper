from __future__ import annotations

import argparse
import collections
import contextlib
import copy
import functools
import itertools
import json
import math
import os
import subprocess
import sys
import time
from concurrent.futures import FIRST_COMPLETED, ThreadPoolExecutor, wait
from pathlib import Path

import heap
import heap_search
import pairs
import places
import replay
import take
import transfer
from engine import CAUSE_COST, CLEARLY_MORE, COST_FIELDS, DEFAULT_BUDGET, ENDED_BY_THE_KERNEL, LARGE_STATE_CALLS, LOST_TO_MEMORY, PART_SEPARATOR, Schema, by_time, caller, counts, estimated_time, instructions, kept_counts, made_by, memory_left, named, same_execution, taken_by_the_kernel, target_name, times, warn_of_other_processor
from steps import at_step, count, finished, labelled, names

HERE = Path(__file__).resolve().parent
FAILED_JOBS_IN_A_ROW, SHORTEST_LOOPS_S, LONGEST_LOOPS_S = 3, 120, 1800
WAITING_TURN_S, JOB_LIMIT_S = 120, 3600
# a heavy loop needs up to 200 s for its proof
CLOSING_LOOPS_S = 600
# never reached: such a job ends by itself when its pairs are tried, on eight components after 7e11 to 4e12
GROUPS_BUDGET = 1e13
STATE_RUN_CAP, LABEL_CAP, NEW_CAUSE_GAIN = 3e11, 1e11, 10
CHEAP_STATE_EVERY, SETTING_STATE_EVERY = 6, 10
KEY_PREFIX_LENGTH, CARRIED_STATES_PER_JOB, MEMORIES_READ, CARRY_SOURCE = 12, 8, 64, "finds of"
# of 43 programs in one job only 13 got a turn with the money there was
CARRIED_FINDS_PER_JOB = 12
ONE_AT_A_TIME = "forms", "wake", "carry", "waiting", "loops", "compared", "groups", "heap"
GUESSED_GB_PER_PROCESS, MEMORY_MARGIN, FREE_MEMORY_SHARE, WATCH_EVERY_S = 0.5, 1.2, 0.9, 3
JOB_KINDS = "forms", "search", "wake", "carry", "pairs", "waiting", "loops", "compared", "groups", "heap", "without"
# with 33 calls asleep, the last one that got to work did so after 1.5e12 of 1e13
WAKE_BUDGET_SHARE = 0.2
DRAWN_AT_RANDOM = "search", "without"
RESTING_TIME_SHARE, USUAL_PATIENCE_S = 0.5, 300
OVERVIEW_LINES = 10
SHORTEST_HEAP_S, LONGEST_HEAP_S = 60, 600
FIRST_HEAP_S, FIRST_HEAP_PROCESSES, FIRST_HEAP_SHARE, FIRST_HOUR_S = 60, 8, 0.1, 3600
# replayed on logs of 43 hours: 20 minutes keep 88% of the gain in 17 hours, 25 minutes 91% in 20
SEARCH_PATIENCE_S = 1200


class Component:
    jobs, room, process, used, peak, listened, family = 1, 0, None, 0, 0, 0, ()

    def __init__(self, name, folder, a):
        self.name, self.folder, self.a = name, Path(folder), a
        self.schema = schema_in(self.folder)
        self.memory = take.Memory(a.memory, name, self.schema)
        self.calls = set(self.schema.calls)
        self.key = (self.folder / "key").read_text() if (self.folder / "key").exists() else ""

    def add(self, lines, left=None):
        lines = [labelled(self.schema, d) for d in lines if "program" not in d or set().union(*map(names, d["program"]["steps"])) <= self.calls]
        return self.memory.add(lines, left)

    def mark(self, lines):
        return f"{self.key[:KEY_PREFIX_LENGTH]} {max((d['n'] for d in lines if d['what'] == 'form'), default=0)}"

    def candidate(self, kind, done, crossing=(), newest=False):
        lines = self.memory.lines()
        if kind == "forms":
            return None if any(d["what"] == "worker" and d.get("forms") for d in lines) else True
        if kind == "wake":
            return None if any(d["what"] == "worker" and d.get("woken") for d in lines) else True
        if kind in ("search", "without", "compared"):
            return self.a.seed + done
        if kind == "carry":
            return self.of_others(lines) or None
        if kind == "pairs":
            mark = self.mark(lines)
            states = [d for d in lines if d["what"] == "state" and d.get("crossed") != mark and not d.get("failed") and d["n"] not in crossing]
            turn = done % SETTING_STATE_EVERY == SETTING_STATE_EVERY - 1
            states = [d for d in states if take.usual(d) != turn] or [d for d in states if turn or take.usual(d)]
            finds = [(json.dumps(d["program"]["steps"]), instructions(d)) for d in lines if d["what"] == "find"]

            def value(d):
                head = json.dumps(d["program"]["steps"])[:-1]
                return max((c for t, c in finds if t.startswith(head)), default=0)
            return min(states, key=lambda d: -d["n"] if newest else d.get("spent", 0) if done % CHEAP_STATE_EVERY == CHEAP_STATE_EVERY - 1 else (-value(d), -d.get("spent", 0)) if done % 2 == 0 else -d["n"], default=None)
        if kind == "loops":
            return self.a.seed + done if any(d["what"] in ("find", "loop", "woken") for d in lines) else None
        if kind == "heap":
            through = len(self.family) > 1 and all(heap_search.own_part_done(*c.heap_known()) for c in self.family)
            return (through,) if heap_search.due(*self.heap_known(), [d["n"] for d in lines if d["what"] == "state"], through) else None
        if kind == "groups":
            learned = sum(d["what"] == "value" for d in lines)
            return None if not self.schema.finish or self.a.end - time.time() < SHORTEST_LOOPS_S or any(d["what"] == "worker" and d.get("grouped") == learned for d in lines) else (self.a.seed + done, learned)
        some = [d for d in lines if d["what"] == "later" or d["what"] == "find" and d.get("old")]
        return sorted(some, key=lambda d: -instructions(d) / max(1e9, d.get("price") or instructions(d))) or None

    def run(self, kind, what, out):
        return {"forms": self.forms, "wake": self.wake, "search": self.search, "carry": self.carry, "pairs": self.crossing, "waiting": self.waiting, "loops": self.loops, "compared": self.compared, "groups": self.groups, "heap": self.heap, "without": self.without}[kind](what, out)

    def call(self, program, *more, out):
        command = [sys.executable, "-B", str(HERE / f"{program}.py"), self.name, *map(str, more), *["--places"] * (program == "find"), "--adapter", str(self.folder), "--jobs", str(self.jobs), "--out", f"{out}.json"]
        with open(f"{out}.log", "w") as log, subprocess.Popen(command, stdout=log, stderr=log, env={**os.environ, "PADLOPER_JOB_ROOM": str(int(self.room * 1e9) >> 20), "PADLOPER_LEARNED": json.dumps(self.memory.learned()), **({"PADLOPER_KNOWN": str(self.known_finds(Path(f"{out}.known")))} if program == "find" else {})}) as self.process:
            try:
                self.process.wait(JOB_LIMIT_S)
            finally:
                self.process.kill()
        if self.process.returncode:
            raise RuntimeError(next((line for line in reversed(Path(f"{out}.log").read_text().splitlines()) if line.strip()), f"{program}.py ended with {self.process.returncode}"))
        return json.loads(Path(f"{out}.json").read_text())

    def known_finds(self, path):
        path.write_text(json.dumps([{"what": "find", "target": d["target"], "cost": d["cost"], "settings": bool(d.get("settings")), "operator": bool(d.get("operator")), "program": named(d["program"]["steps"]), **({"places": d["places"]} if d.get("places") else {})} for d in self.memory.of("find") if not (d.get("a") or d.get("old"))]))
        return path

    def forms(self, _, out):
        d = self.call("shapes", out=out)
        self.memory.change(lambda lines: next(x for x in lines if x["what"] == "worker").update(forms=True))
        return [{"what": "form", "form": f, "cost": max([*(f["costs"] or f["times"]).values(), 0])} for f in d["forms"]]

    def wake(self, _, out):
        extra = [self.memory.path] if self.memory.path.exists() else []
        d = self.call("wake", *extra, "--budget", self.a.budget * WAKE_BUDGET_SHARE, out=out)
        self.memory.change(lambda lines: [x.update(woken=True) for x in lines if x["what"] == "worker"])
        return take.lines_of_result(d, "wake")

    def search(self, seed, out):
        woken = self.memory.of("woken")
        extra = []
        if woken:
            path = Path(f"{out}.woken.json")
            path.write_text(json.dumps({"component": self.schema.raw["component"], "woken": woken}))
            extra = ["--from", str(path)]
        if (seed - self.a.seed) % 2:
            extra.append("--groups")
        return take.lines_of_result(self.call("find", "--seed", seed, "--budget", self.a.budget, *extra, out=out), f"search {seed}")

    def carry(self, given, out):
        files = [Path(f"{out}.from") / f"{name}.jsonl" for name in given]
        if self.schema.taken:
            files = [*(f for f in files if f.stem != self.name), Path(f"{out}.from") / f"{self.name}.jsonl"]
        due = {d["n"] for d in given.get(self.name, ())}
        known = [d if not due or d["n"] in due else {**d, "met": True} for d in self.memory.of("find")]
        for file in files:
            file.parent.mkdir(exist_ok=True)
            file.write_text("".join(json.dumps(d) + "\n" for d in (known if file.stem == self.name else given[file.stem])))
        lines = take.lines_of_result(self.call("find", "--seed", self.a.seed, "--budget", self.a.budget, "--pairs", 0, "--leave", "begin", "alone", "changes", "levels", "--from", *files, out=out), f"{CARRY_SOURCE} {', '.join(name for name in given if name != self.name)}")
        if not self.short_of_memory():
            self.memory.change(lambda lines: [d.setdefault("carried", {}).update({name: sorted({*d["carried"].get(name, ()), *(x["n"] for x in l)})}) for d in lines if d["what"] == "worker" for name, l in given.items()])
        return lines

    @functools.cached_property
    def givers(self):
        schemas = {path.parent.name: schema_in(path.parent) for path in self.folder.parent.glob("*/schema.json")}
        return {name for name, schema in schemas.items() if name != self.name and (name in transfer.makers(self.schema) or transfer.shares_objects(schema, self.schema))}

    def of_others(self, own):
        done, turns, given, values, makers = next((d.get("carried", {}) for d in own if d["what"] == "worker"), {}), [], {}, {}, transfer.makers(self.schema)
        for path in sorted(self.memory.path.parent.glob("*.jsonl")):
            name, folder = path.stem, self.folder.parent / path.stem
            if name == self.name or not (folder / "schema.json").exists():
                continue
            (lines, groups), old = remembered(path, path.stat().st_mtime_ns, schema_in(folder)), {*done.get(name, ())}
            if name in makers:
                values[name] = [d for d in lines if d["what"] in ("find", "loop", "open", "woken")]
                given[name] = [d for d in values[name] if d["n"] not in old]
            elif transfer.shares_objects(inner := schema_in(folder), self.schema):
                groups = transfer.with_states(groups, inner, self.schema, known_states(path, inner, self.schema))
                turns.append([(name, l) for l in transfer.most_promising(groups, inner, self.schema, own) if any(d["n"] not in old for d in l)])
        for name, l in [x for turn in itertools.zip_longest(*turns) for x in turn if x][:CARRIED_STATES_PER_JOB]:
            given.setdefault(name, []).extend(l)
        least = take.least_cause(take.dearest(own))
        finds = [d for d in own if d["what"] == "find" and d["cost"] >= least and not d.get("old") and take.usual(d) and not by_time(d["target"])] if any(values.values()) else []
        top = transfer.known_costs(finds)
        finds = [d for d in finds if (d["cost"] == top[d["target"]] if made_by(d["program"]) else not d.get("from", "").startswith(CARRY_SOURCE))]
        fresh, known = [d for d in finds if d["n"] not in done.get(self.name, ())], {name: [d for d in values[name] if d["n"] in done.get(name, ())] for name in values}
        if fresh and any(known.values()):
            given = {**known, self.name: sorted(fresh, key=lambda d: (not made_by(d["program"]), -d["cost"]))[:CARRIED_FINDS_PER_JOB]}
        elif all(len(given[name]) == len(values[name]) for name in values):
            given[self.name] = finds
        return {name: lines for name, lines in given.items() if lines}

    def without(self, seed, out):
        return take.lines_of_result(self.call("find", "--seed", seed, "--budget", self.a.budget, "--leave", *self.a.leave, out=out), f"search {seed} without {' '.join(self.a.leave)}")

    def compared(self, seed, out):
        return take.lines_of_result(self.call("find", "--compared", "--seed", seed, "--budget", self.a.budget, "--pairs", 0, "--leave", "begin", "alone", "changes", "combine", out=out), f"compared {seed}")

    def crossing(self, state, out):
        lines = self.memory.lines()
        Path(f"{out}.states").write_text(json.dumps({"steps": state["program"]["steps"]}) + "\n")
        Path(f"{out}.forms").write_text(json.dumps({"forms": [{**d["form"], "n": d["n"]} for d in lines if d["what"] == "form"]}))
        try:
            worker, _, since = state.get("crossed", "").partition(" ")
            d = self.call("pairs", f"{out}.states", "--shapes", f"{out}.forms", *(["--since", since] if since and worker == self.key[:KEY_PREFIX_LENGTH] else []), out=out)
        except Exception:
            if not self.short_of_memory():
                self.memory.change(lambda all: [x.update(failed=True) for x in all if x.get("n") == state["n"]])
            raise
        self.memory.crossed(state["n"], self.mark(lines))
        return take.lines_of_result(d, f"pairs behind {state['n']}")

    def better_loop_waits(self):
        return any(take.worth_a_turn(d, CLOSING_LOOPS_S) for d in better_open(self.memory.lines()))

    def loops(self, what, out):
        seed, time_for_it, *more = what
        open_before = [d["n"] for d in self.memory.of("open")]
        lines = lambda rows: take.lines_of_loops(rows, f"loops {seed}")
        try:
            rows = self.call("loops", self.memory.path, "--seconds", round(time_for_it), "--seed", seed, "--untimed", "--forget", *more, out=out)
        except Exception:
            if Path(f"{out}.json").exists():
                self.add(lines(json.loads(Path(f"{out}.json").read_text())))
            raise
        self.memory.drop(open_before)
        self.hear(out)
        return lines(rows)

    def hear(self, out):
        path = Path(f"{out}.json.heap")
        if path.exists():
            heard = json.loads(path.read_text())
            self.listened += heard["seconds"]
            self.memory.change(lambda known: take.note_heap(known, heard["found"]))

    def groups(self, what, out):
        seed, learned = what
        ways = (".balance", ("--balance",)), ("", ("--setups", 1)), (".two", ("--setups", 2))
        rows = [row for name, way in ways for row in self.call("loops", self.memory.path, "--groups", *way, "--budget", GROUPS_BUDGET, "--seconds", max(1, round(min(LONGEST_LOOPS_S, self.a.end - time.time()))), "--seed", seed, "--untimed", "--forget", out=f"{out}{name}")]
        for name, _ in ways:
            self.hear(f"{out}{name}")
        if time.time() < self.a.end:
            self.memory.change(lambda lines: next(d for d in lines if d["what"] == "worker").update(grouped=learned))
        return take.lines_of_loops(rows, f"groups {seed}")

    @property
    def heap_file(self):
        return heap_file(self.a.memory, self.name)

    def heap_known(self):
        file = self.heap_file
        return kept_of_heap(file, file.stat().st_mtime_ns, self.key) if file.exists() else ({}, False)

    def heap(self, what, out):
        others, turn, *first = what
        known, family = [self.memory.path] * self.memory.path.exists(), [f"{c.name}={c.folder}" for c in self.family]
        self.call("heap_search", *known, "--kept", self.heap_file, "--seconds", round(turn), *["--share", *family] * (len(family) > 1), *["--others"] * others, *["--first"] * bool(first), out=out)
        return []

    def waiting(self, some, out, turn=WAITING_TURN_S):
        end, new, gone, again = time.time() + turn, [], [], {}

        def one(d):
            if time.time() > end:
                return d, None, None
            a = replay.run(self.folder / "worker", {"steps": d["program"]["steps"], "digest": "none", "seed": 1})
            cost = None if a.get("err") in (ENDED_BY_THE_KERNEL, "worker exit -9") else cost_of_target(a, d["target"])
            there = (execution_of(a, d["target"])[0] or {}).get("max_step") if cost else None
            return d, cost, {**counts_of_target(a, d["target"]), **(at_step(self.schema, d["program"]["steps"], there) if there is not None else {})} if cost else {}
        with ThreadPoolExecutor(max(1, self.jobs // 2)) as pool:
            for d, cost, counted in pool.map(one, some):
                if cost is not None and d["what"] == "find":
                    again[d["n"]] = {"cost": cost, **counted}
                elif cost is not None:
                    gone.append(d["n"])
                    if cost:
                        new.append({**{k: v for k, v in d.items() if k != "n"}, "what": "find", **counted, "cost": min(cost, d["cost"])})
        self.memory.drop([*gone, *(n for n, cost in again.items() if not cost["cost"])])
        self.memory.change(lambda lines: [(d.update(again[d["n"]]), d.pop("old", None)) for d in lines if d.get("n") in again])
        return new

    def causes(self, gains, known):
        rows = [line for what, *_, now, line in gains if what in ("find", "again") and now >= self.least]
        again = {line["n"] for what, *_, line in gains if what == "again"}
        programs, exe = collections.defaultdict(list), self.folder / "worker_full"
        for d in rows if exe.exists() else ():
            if not d.get("places"):
                programs[json.dumps(d["program"]["steps"])].append(d)

        def one(text):
            steps, lines = json.loads(text), programs[text]
            a = replay.run(exe, {"steps": steps, "digest": "none", "only": COST_FIELDS, "max_ins": int(LABEL_CAP)})
            at = [(d, c, name) for d in lines for c, name in [execution_of(a, d["target"])] if c and "max_step" in c] if a.get("ok") and not a.get("stopped") else []
            b = replay.run(exe, {"steps": steps, "digest": "none", "only": ["places"], "places": [places.wanted(name, (c["max_step"], c["max_at"]), c["max"]) for _, c, name in at], "max_ins": int(LABEL_CAP)}) if at else {}
            return [(d["n"], places.shares(x, str(exe))) for (d, *_), x in zip(at, b.get("places", ())) if x]
        with ThreadPoolExecutor(max(1, self.jobs // 2)) as pool:
            found = dict(x for l in pool.map(one, programs) for x in l)
        self.memory.change(lambda lines: ([d.update(places=found[d["n"]]) for d in lines if d.get("n") in found], self.left.extend(take.only_causes(lines))))
        found |= {d["n"]: d["places"] for d in rows if d.get("places")}
        new = [c[0] for kind in dict.fromkeys(map(take.standing, rows)) for c in places.causes([(d["cost"], found[d["n"]], d) for d in rows if d["n"] in found and d["n"] not in again and take.standing(d) == kind])]
        known = [*known, *({**d, "places": found[d["n"]]} for d in rows if d["n"] in again and d["n"] in found)]
        return [(d, where) for _, where, d in new if all(places.common(where, x["places"]) < places.SAME_CAUSE_SHARE for x in known if take.standing(x) == take.standing(d))]

    def begin(self, kind, what, out, jobs, room):
        job = copy.copy(self)
        job.kind, job.what, job.out, job.jobs, job.room, job.begun, job.taken, job.failed, job.new, job.left, job.least = kind, what, out, jobs, room, time.time(), taken_by_the_kernel(), None, [], [], CAUSE_COST
        return job

    def whole(self):
        try:
            found = self.run(self.kind, self.what, self.out)
            known = [d for d in self.memory.of("find") if d.get("places")]
            gains = self.add(found, self.left)
            self.least = take.least_cause(self.memory.dearest())
            self.new = self.causes(gains, known)
            return gains, self.add(self.states([line for what, *_, line in gains if what in ("find", "later")]), self.left)
        except Exception as x:
            self.failed = str(x)[:200] or repr(x)
            self.add(self.left_behind(), self.left)
            return [], []

    def left_behind(self):
        known, out = transfer.known_costs(d for d in self.memory.of("find") if not (d.get("operator") and d.get("a"))), []
        for file in Path(self.out).parent.glob(f"{Path(self.out).name}*.json.part"):
            with contextlib.suppress(OSError, ValueError):
                for name, (cost, program) in json.loads(file.read_text()).items():
                    if cost > CLEARLY_MORE * known.get(target_name(name), 0):
                        out.append({"what": "later", "target": target_name(name), "a": "", "operator": False, "cost": cost, "program": {"steps": program["steps"]}, "from": f"a {self.kind} job that did not end"})
        return out

    def short_of_memory(self):
        log = Path(f"{self.out}.log")
        return self.process is not None and (log.exists() and LOST_TO_MEMORY in log.read_text() or self.process.returncode != 0 and taken_by_the_kernel() > self.taken)

    def starved(self):
        log = Path(f"{self.out}.log")
        if not log.exists():
            return []
        out = []
        for line in log.read_text().splitlines():
            if "; STARVED: " in line:
                out.extend(p.strip() for p in line.split("; STARVED: ", 1)[1].split(",") if p.strip())
        return list(dict.fromkeys(out))

    def seconds(self):
        return round(time.time() - self.begun, 1)

    def states(self, lines):
        known, heads, least = {json.dumps(d["program"]["steps"]) for d in self.memory.of("state")}, {}, take.least_saved(self.memory.dearest())
        for d in lines:
            steps, cut = d["program"]["steps"], d.get("cut")
            for k in {cut[0], *([cut[1]] if self.a.grow else [])} if cut else {1, len(steps) - 1}:
                if 0 < k < len(steps) and sum(map(count, steps[:k])) >= LARGE_STATE_CALLS:
                    heads.setdefault(json.dumps(steps[:k]), steps[:k])

        def one(steps):
            calls = pairs.light_calls(self.schema, steps)
            a = replay.run(self.folder / "worker", {"steps": steps, "digest": "none", "max_ins": int(STATE_RUN_CAP), "only": ["meters", "spent", "setup", "odd", "steps", "ins"], "tries": [{"steps": finished(self.schema, f.steps), "digest": "none", "max_ins": int(pairs.LIGHT_CALL_COST)} for f in calls]})
            if not a.get("ok") or a.get("stopped") or a.get("odd") or not a.get("meters"):
                return None
            light = {f.name: int(pairs.LIGHT_CALL_COST) if t.get("stopped") else sum(z["ins"] for z in t["steps"]) for f, t in zip(calls, a["tries"]) if t.get("ok")}
            return {"what": "state", "program": {"steps": steps}, "meters": a["meters"], "spent": a["setup"], "light": {name: cost for name, cost in light.items() if cost >= least}}
        with ThreadPoolExecutor(max(1, self.jobs // 4)) as pool:
            return [d for d in pool.map(one, [s for t, s in heads.items() if t not in known]) if d]


def heap_file(memory, name):
    return Path(memory) / "heap" / f"{name}.jsonl"


@functools.lru_cache(MEMORIES_READ)
def kept_of_heap(path, _, key):
    return heap_search.read(path, key, False)


def schema_in(folder):
    path = folder / "schema.json"
    return schema_at(path, path.stat().st_mtime_ns)


@functools.lru_cache(MEMORIES_READ)
def schema_at(path, _):
    return Schema(json.loads(path.read_text()))


@functools.lru_cache(MEMORIES_READ)
def remembered(path, _, schema):
    lines = take.Memory(path.parent, path.stem, schema).lines()
    return lines, [[*([state] if state else []), *finds] for state, finds in take.remembered_groups(lines)]


@functools.cache
def known_states(path, inner, outer):
    return {}


def execution_of(a, target):
    kind, name = target.split(":", 1)
    parts = a.get("whole", {}).get(caller(name), {})
    if by_time(target) or kind == "call" or not parts:
        return a.get("calls", {}).get(caller(name)), caller(name)
    fits = [c for part, c in parts.items() if name in (caller(name), caller(name) + PART_SEPARATOR + part)]
    return max(fits, key=lambda c: c["max"], default=None), ""


def cost_of_target(a, target):
    if not a.get("ok") or a.get("odd"):
        return 0
    if by_time(target):
        found = times(a)
        return max((found.get(n, 0) for n in same_execution(target)), default=0)
    kind, name = target.split(":", 1)
    parts = a.get("whole", {}).get(caller(name), {})
    if kind == "call" or not parts:
        return a["calls"].get(name, {}).get("max", 0)
    return max((c["max"] for part, c in parts.items() if name in (caller(name), caller(name) + PART_SEPARATOR + part)), default=0)


def counts_of_target(a, target):
    kind, name = target.split(":", 1)
    some = [c for n, c in counts(a).items() if n in same_execution(name) or kind == "step" and caller(n) == name]
    if not some:
        return {}
    ins, *counted = max(some, key=lambda c: estimated_time(*c) if by_time(target) else c[0])
    return {**({"instructions": ins} if by_time(target) else {}), **kept_counts(*counted)}


def history(path):
    return [json.loads(line) for line in Path(path).read_text().splitlines()] if Path(path).exists() else []


def memory_used(jobs):
    inside = collections.defaultdict(list)
    for path in Path("/proc").glob("[0-9]*/stat"):
        with contextlib.suppress(OSError):
            inside[int(path.read_text().rpartition(")")[2].split()[1])].append(int(path.parent.name))
    for job in jobs:
        kib, left = 0, [job.process.pid] if job.process and job.process.returncode is None else []
        while left:
            pid = left.pop()
            left += inside[pid]
            with contextlib.suppress(OSError):
                kib += next((int(line.split()[1]) for line in Path(f"/proc/{pid}/smaps_rollup").read_text().splitlines() if line.startswith("Pss:")), 0)
        job.used = kib * 1024 / 1e9
        job.peak = max(job.peak, job.used)


def fitting(log, way, most_jobs, free, room, alone, most=math.inf):
    rows = [r for r in log if r["component"] == way[0] and r.get("jobs")]
    own = [r for r in rows if r["kind"] == way[1]]
    limit = max(1, min([most_jobs, *(r["jobs"] // 2 for r in own if r.get("short"))]))
    each = lambda rows: [r["memory"] / r["jobs"] * (1 + bool(r.get("short"))) for r in rows if r.get("memory")]
    need = MEMORY_MARGIN * max(each(own) or [GUESSED_GB_PER_PROCESS, *each(rows)])
    need = min(need, most) if alone else need
    jobs = min(limit, free, int(room / need))
    return (jobs, jobs * need) if jobs >= (1 if alone else (limit + 1) // 2) else None


def of_this_worker(log, key):
    return [r for r in log if r.get("worker", key) == key]


def keeps_failing(rows, kind):
    rows = [r for r in rows if r["kind"] == kind][-FAILED_JOBS_IN_A_ROW:]
    return len(rows) == FAILED_JOBS_IN_A_ROW and all(r.get("failed") and not (r.get("short") and r["jobs"] > 1) for r in rows)


def turn_of_loops(rows, share):
    before = seconds(r for r in rows if r["kind"] == "loops")
    due = share * seconds(rows) - before
    return due, min(LONGEST_LOOPS_S, max(SHORTEST_LOOPS_S, before))


def better_open(lines):
    best = {}
    for d in lines:
        if take.steady(d):
            best[take.kind_of_loop(d)] = max(best.get(take.kind_of_loop(d), 0), d["cost"])
    return [d for d in lines if d["what"] == "open" and d["cost"] > CLEARLY_MORE * best.get(take.kind_of_loop(d), 0) and d["cost"] >= take.LEAST_RATES[d["list"] == "per_second"]]


def longer_turns(memories):
    out = []
    for name, lines in memories:
        tried = collections.Counter({json.dumps(d["program"]["steps"]): (not d["ended_s"], d["tried_s"], d["ended_s"]) for d in better_open(lines) if d.get("tried_s") and "ended_s" in d}.values())
        out += [f"{name}: {n:,} " + (f"{'loop waits' if n == 1 else 'loops wait'} for a turn longer than {seconds:,} s" if ran_out else f"{'loop stays' if n == 1 else 'loops stay'} open, not for lack of time: a turn of {seconds:,} s ended by itself after {ended:,} s") for (ran_out, seconds, ended), n in sorted(tried.items(), reverse=True)]
    return out


def how_long(due, turn, waits):
    return (CLOSING_LOOPS_S, "--confirm") if due <= 0 and waits else (turn,)


def place_in_turn(rows, waits, share, longest):
    due, turn = turn_of_loops(rows, share)
    before = [r for r in rows if r["kind"] == "loops"]
    if longest and waits and not any(r["score"] == 0 for r in [r for r in before if not r.get("failed")][-1:]):
        return True, -max((r["at"] for r in before), default=-math.inf)
    return (False, due / turn) if due >= turn or waits and due > 0 else None


def without_gain(rows):
    return rows[max((i for i, r in enumerate(rows) if r["score"] > 0), default=-1) + 1:]


def seconds(rows):
    return sum(r["seconds"] for r in rows)


def is_dry(rows, kind):
    rows = [r for r in rows if r["kind"] == kind and not (r.get("failed") and r.get("short"))]
    idle, patience = without_gain(rows), SEARCH_PATIENCE_S if kind == "search" else USUAL_PATIENCE_S
    return len(idle) > (kind in DRAWN_AT_RANDOM) and seconds(idle) > max(patience, RESTING_TIME_SHARE * seconds(rows))


def something_new(log, component, kind, givers=None, makers=()):
    last = [r for r in log if (r["component"], r["kind"]) == (component, kind)][-1]
    since = [r for r in log if r["at"] > last["at"] - last["seconds"] - last.get("heap_seconds", 0) and r is not last]
    if kind == "pairs":
        return any(r["states"] for r in since if r["component"] == component)
    others = {component} if kind == "loops" else ({r["component"] for r in since} - {component} if givers is None else givers) | ({component} if makers else set())
    return kind in ("loops", "carry") and any((r["score"] > 0 or r.get("woken", 0) > 0) for r in since if r["component"] in others and (r["kind"] != "loops" or kind == "carry" and r["component"] in makers))


def resting(log, rows, component, givers=None, makers=()):
    return [k for k in dict.fromkeys(r["kind"] for r in rows) if is_dry(rows, k) and not something_new(log, component, k, givers, makers)]


def brought_last(rows, component):
    idle = without_gain(rows)
    if len(idle) == len(rows):
        return f"{component}: nothing"
    r = rows[-len(idle) - 1]
    best = [f"{what} {now:.3g} (before {old:.3g})" for what, old, now in sorted([*r["gains"], *r.get("loops", ())], key=lambda g: -g[2] / max(1, g[1]))[:1]]
    return f"{component}: {', '.join([*best, f'gain {r['score']}'])} by {r['kind']} after {r['at'] / 60:.0f} minutes, then {seconds(idle) / 60:.0f} minutes of its own without anything"


def outcome(log, rows, component, givers=None, makers=()):
    last = {r["kind"]: r for r in rows}
    failing = [f"{k} {'keeps failing' if keeps_failing(rows, k) else 'failed'}, last with: {r['failed']}" for k, r in last.items() if r.get("failed")]
    return "; ".join([brought_last(rows, component), *[f"at rest: {', '.join(l)}" for l in [resting(log, rows, component, givers, makers)] if l], *failing])


def next_job(ways, log):
    def hope(way):
        own = [r for r in log if (r["component"], r["kind"]) == way]
        rows = own[max(0, len(own) - len(without_gain(own)) - 1):] or [r for r in log if r["kind"] == way[1] and way[1] not in ("forms", "wake")]
        return not own, (1 + sum(r["score"] for r in rows)) / max(1, seconds(rows)) if rows else math.inf
    return max(ways, key=hope)


def seconds_for_heap(rows, running, share, jobs):
    paid = lambda rows: sum(r["seconds"] * r.get("jobs", 1) for r in rows)
    own, rest = (paid(r for r in rows if (r["kind"] == "heap") == it) for it in (True, False))
    own += sum(job.jobs * job.what[1] for job in running if job.kind == "heap")
    rest += sum(job.jobs * job.seconds() for job in running if job.kind != "heap")
    return (share * (own + rest) - own) / jobs


def first_heap(processes, most_jobs, hours, components):
    jobs = min(most_jobs, processes - min(most_jobs, processes) or processes)
    shortest, each = FIRST_HEAP_S * min(1, FIRST_HEAP_PROCESSES / jobs), time_of_first_heap(processes, hours) / (components * jobs)
    return jobs, int(min(FIRST_HEAP_S, max(shortest, each)))


def time_of_first_heap(processes, hours):
    return FIRST_HEAP_SHARE * processes * min(FIRST_HOUR_S, 3600 * hours)


def room_for_first_heap(rows, processes, hours, jobs, turn):
    return time_of_first_heap(processes, hours) >= sum(r["seconds"] * r["jobs"] for r in rows) + turn * jobs


def heap_overview(memories):
    peaks, loops = [], {}
    for name, lines in memories:
        one = next((k.removeprefix("per_") for d in lines if take.steady(d) for k in d if k.startswith("per_") and k != "per_second"), "unit")
        for d in lines:
            of = one if one in d else f"{one}s"
            peaks += [{"call": f"{name} {call}", **p, "of": of, **({"settings": d["settings"]} if d.get("settings") else {})} for call, p in d.get("peaks", {}).items()]
            if take.steady(d) and of in d:
                peaks += [{**heap.peak_of_loop(d, of), "call": f"{name} {d['heap_peak_of']}", "of": of}] if "heap_peak_rounds" in d else []
                loops |= {(name, json.dumps(d["program"]["steps"])): {**d, "call": f"{name} {d['call']}", "of": of}} if "heap_rise" in d else {}
    of = lambda *names: sorted((d for d in loops.values() if "heap_rounds" in d and heap.verdict(d) in names), key=lambda d: -max(d["heap_own"], d.get("heap_open", 0)))
    out = []
    for title, rows, tell in ((f"most heap at once in one call, the largest of all components, {heap.NOT_ONLY_ITS_OWN}", heap.largest(peaks), lambda p: heap.peaks_told([p], p["of"])[1]),
                              ("loops that leave more on the heap in every round, a lead and no proof", of("grows", "rises"), lambda d: heap.loop_told(d, d["of"])),
                              ("loops that leave more on the heap where it isn't decided whether that goes on", of("slowing", "filling", "overdue", "early", "short", "unclear", "open"), lambda d: heap.loop_told(d, d["of"]))):
        out += [title] * bool(rows) + [tell(x) for x in rows[:OVERVIEW_LINES]] + [f"  {len(rows) - OVERVIEW_LINES:,} more"] * (len(rows) > OVERVIEW_LINES)
    short = sum(bool(heap.short(d)) for d in loops.values())
    waiting = sum(heap.unseen(d) and not heap.short(d) for d in loops.values())
    return out + [f"  {waiting:,} {'loop' if waiting == 1 else 'loops'} not looked at yet"] * bool(waiting) + [f"  {short:,} {'loop' if short == 1 else 'loops'} not looked at, or not for longer, for lack of heap or instructions"] * bool(short)


def swept_overview(folder, keys, failed={}):
    out, found = ["the search for heap, every component"] * bool(keys), {}
    for name, key in keys.items():
        known, same = heap_search.read(heap_file(folder, name), key, False)
        what = "never swept" if not known else "swept with another worker only, comes again" if not same else known.get("without") or heap_search.in_short(known)
        out.append(f"  {name}: {what}" + f"; the last job FAILED: {failed.get(name)}" * (name in failed))
        if known and same and "without" not in known:
            found[name] = known
    for k, (title, tell) in heap_search.TOLD_AS.items():
        rows = sorted(((name, known, d) for name, known in found.items() for d in heap_search.told_apart(known["lines"][k])[0]), key=lambda t: heap_search.order(t[2]))
        out += [title] * bool(rows) + [heap.told(lambda: [tell({**d, "call": f"{name} {d['call']}"}, known["sent"], known["one"])])[0] for name, known, d in rows[:OVERVIEW_LINES]] + [f"  {len(rows) - OVERVIEW_LINES:,} more"] * (len(rows) > OVERVIEW_LINES)
    return out


def memories(folder, components=()):
    paths = sorted(Path(folder).glob("*.jsonl")) if folder else ()
    return [(path.stem, take.Memory(path.parent, path.stem).lines()) for path in paths if not components or path.stem in components]


def report(log):
    out, end = [], log[-1]["at"] if log else 0
    out.append(f"{len(log)} jobs in {end / 3600:.1f} h")
    for word, at in (("5 minutes", 300), ("1 hour", 3600), ("now", end)):
        some = [r for r in log if r["at"] <= at]
        out.append(f"after {word:9}: " + "; ".join(f"{c} {sum(r['score'] for r in some if r['component'] == c):.1f}" for c in dict.fromkeys(r["component"] for r in log)))
    out.append("gain by eighths of the time: " + " ".join(f"{sum(r['score'] for r in log if i * end / 8 < r['at'] <= (i + 1) * end / 8):.1f}" for i in range(8)))
    ways = collections.defaultdict(list)
    for r in log:
        ways[r["component"], r["kind"]].append(r)
    for (c, k), l in ways.items():
        out.append(f"{c:12} {k:8} {len(l):4} jobs {sum(r['seconds'] for r in l) / 60:6.0f} min  gain {sum(r['score'] for r in l):6.1f}  of it in the second half {sum(r['score'] for r in l if r['at'] > end / 2):6.1f}  states {sum(r['states'] for r in l):3}  failed {sum(bool(r.get('failed')) for r in l)}")
    for c in dict.fromkeys(r["component"] for r in log):
        rows = [r for r in log if r["component"] == c]
        rows = [r for r in rows if r["kind"] != "heap"] or rows
        out.append(outcome([r for r in log if r["kind"] != "heap"] or log, of_this_worker(rows, rows[-1].get("worker")), c))
    best = sorted((g for r in log for g in r["gains"]), key=lambda g: -g[2])
    out += [f"  {g[2]:.2e} (before {g[1]:.2e}) {g[0]}" for g in best[:15]]
    causes = [(r, c) for r in log for c in r.get("causes", ())]
    out += [f"different causes: {len(causes)}, " + ", ".join(f"{n} {k}" for n, k in collections.Counter(r["component"] for r, _ in causes).items())] * bool(causes)
    out += [f"  {cost:12.2e} {r['component']} {target}: {where} ({r['kind']}, minute {r['at'] / 60:.0f})" for r, (target, cost, where) in sorted(causes, key=lambda c: -c[1][1])]
    loops = {(r["component"], g[0]): (r, g) for r in log for g in r.get("loops", ())}
    out += [f"  {g[2]:12,.0f} (before {g[1]:12,.0f}) {r['component']} {g[0]}" for r, g in sorted(loops.values(), key=lambda t: (t[1][0].split()[-1], -t[1][2]))]
    starved = collections.Counter((r["component"], r["kind"], p) for r in log for p in r.get("starved", ()))
    if starved:
        out.append("starved phases: " + ", ".join(f"{c} {k}:{p} x{n}" for (c, k, p), n in sorted(starved.items())))
    return out


def fill_memory(memory, components, files):
    for path in files:
        d, name = Path(path).read_text(), Path(path).stem
        if Path(path).suffix == ".jsonl" and name in components:
            c, saved = components[name], [json.loads(line) for line in d.splitlines()]
            new = [{"what": "find", "target": f"call:{t}", "a": "", "operator": x.get("operator", False), "cost": v, "program": {"steps": x["program"]["steps"]}, "from": x.get("from", "saved")} for x in saved if "loop" not in x["program"] for t, v in x["costs"].items()]
            loops = [{"what": "loop", "program": x["program"], "cost": x["costs"].get("loop", 0), "from": x.get("from", "saved")} for x in saved if "loop" in x["program"]]
            c.add([*new, *loops])
            yield path, len(new) + len(loops), len(c.add(c.states(new)))
            continue
        try:
            d = json.loads(d)
            d = d if isinstance(d, dict) else {}
            if d.get("component") in components:
                c = components[d["component"]]
                new = [{**x, "from": "/".join(Path(path).parts[-3:]), **({"old": True} if x["what"] == "find" else {})} for x in take.lines_of_result(d, "")]
                c.add(new)
                states, lines = len(c.add(c.states(new))), c.memory.lines()
                past = {json.dumps(x["steps"]) for x in d.get("states", ())}
                for x in lines:
                    if x["what"] == "state" and json.dumps(x["program"]["steps"]) in past:
                        c.memory.crossed(x["n"], c.mark(lines))
                yield path, len(new), states
        except ValueError:
            continue


def main():
    ap = argparse.ArgumentParser(prog="rounds")
    ap.add_argument("components", nargs="*", help="NAME=FOLDER of its worker")
    ap.add_argument("--memory", help="folder for what is known, a file for each component")
    ap.add_argument("--log", required=True, help="the run goes on from here if it exists")
    ap.add_argument("--hours", type=float, default=8, help="how long")
    ap.add_argument("--jobs", type=int, default=16, help="most processes of one job")
    ap.add_argument("--processes", type=int, default=os.cpu_count() or 1, help="processes of all jobs together, all processors if it is left out")
    ap.add_argument("--gb", type=float, help="memory for all jobs together, most of what is free if it is left out")
    ap.add_argument("--budget", type=float, default=DEFAULT_BUDGET, help="instructions of an ordinary search")
    ap.add_argument("--loop-share", type=float, default=0.25, help="the part of the time of a component that jobs of the kind `loops` get, ahead of all others, unless they bring nothing any more")
    ap.add_argument("--heap-share", type=float, default=0.05, help="the most that jobs of the kind `heap` get of the time of all processes")
    ap.add_argument("--seed", type=int, default=1000, help="seed of the first search; later ones count up")
    ap.add_argument("--kinds", nargs="+", default=JOB_KINDS[:-1], help="kinds of jobs to do")
    ap.add_argument("--leave", nargs="+", default=["begin", "alone"], help="phases that the kind `without` leaves out")
    ap.add_argument("--grow", action="store_true", help="keep the state behind the first call of an expensive pair too, to go on from there")
    ap.add_argument("--fill", nargs="+", default=[], help="results or saved programs to put into the memory")
    ap.add_argument("--states", nargs="+", default=[], help="NAME=FILE with states as pairs.py reads them")
    ap.add_argument("--show", action="store_true", help="only print what the log says, and with --memory what the memories say about the heap")
    a = ap.parse_args()
    log = history(a.log)
    if a.show:
        swept = [r for r in log if r["kind"] == "heap"]
        last = {r["component"]: r for r in swept}
        keys = {name: next((d["key"] for d in lines if d["what"] == "worker"), None) for name, lines in memories(a.memory)} if swept else {}
        print(*report(log), *longer_turns(memories(a.memory)), *heap.told(lambda: heap_overview(memories(a.memory))), *heap.told(lambda: swept_overview(a.memory, keys, {n: r["failed"] for n, r in last.items() if r.get("failed")})), sep="\n")
        return
    warn_of_other_processor()
    components = {n: Component(n, f, a) for n, f in (c.split("=") for c in a.components)}
    for c in components.values():
        if on := json.loads(subprocess.run([str(c.folder / "worker"), "--schema"], capture_output=True, text=True, check=True).stdout).get("on"):
            raise SystemExit(f"{c.name}: the memory is for workers without options, on is {', '.join(on)}")
        c.memory.worker(c.key)
        c.jobs = a.jobs
        c.family = [x for x in components.values() if heap_search.signature(x.schema) == heap_search.signature(c.schema)]
    for path, finds, states in fill_memory(a.memory, components, a.fill):
        print(f"{path}: {finds} finds, {states} new states", flush=True)
    for name, path in (x.split("=", 1) for x in a.states):
        new = [{"what": "state", "program": {"steps": steps}, "meters": d["meters"], "spent": d.get("spent") or 0} for d, steps in pairs.read_states(path) if d.get("meters")]
        print(f"{path}: {len(components[name].add(new))} new states of {len(new)}")
    if a.fill or a.states:
        for c in components.values():
            again = [d for d in c.memory.of("find") if d.get("old")]
            c.waiting(again, None, math.inf)
            print(f"{c.name}: {len(again)} finds run again; now " + ", ".join(f"{n} {w}" for w, n in collections.Counter(d["what"] for d in c.memory.lines()).items()))
        return
    folder, before, start = Path(f"{a.log}.jobs"), log[-1]["at"] if log else 0, time.time()
    heaps, log = [r for r in log if r["kind"] == "heap"], [r for r in log if r["kind"] != "heap"]
    folder.mkdir(parents=True, exist_ok=True)
    a.end = start + 3600 * a.hours
    most, running, late, closed, started = a.gb or FREE_MEMORY_SHARE * memory_left() / 1e9, {}, {}, set(), len(log) + len(heaps)
    keys = {n: c.key[:KEY_PREFIX_LENGTH] for n, c in components.items()}
    room = most * min(1, a.jobs / a.processes)
    print(f"{a.processes} processes and {most:.1f} GB for all jobs together", flush=True)
    for n, c in components.items():
        if len(components) > 1 and not any(k in transfer.makers(c.schema) or transfer.shares_objects(other.schema, c.schema) for k, other in components.items() if k != n):
            print(f"{n}: no call of another component fits, nothing is carried into it", flush=True)

    begun_last = {"kind": None}

    def begin_first_heap(pool):
        (jobs, turn), alone = first_heap(a.processes, a.jobs, a.hours, len(components)), a.processes <= a.jobs
        if "heap" not in a.kinds or alone and begun_last["kind"] == "heap" and {*a.kinds} - {"heap"} or a.end - time.time() < turn or any(job.kind == "heap" for job in running.values()) or a.processes - sum(job.jobs for job in running.values()) < jobs or not room_for_first_heap(heaps, a.processes, a.hours, jobs, turn):
            return None
        for n, c in components.items():
            if not any(r["component"] == n and r["worker"] == keys[n] for r in heaps) and not c.heap_known()[1]:
                fits = fitting(heaps, (n, "heap"), jobs, jobs, left_for_heap(), not running, most)
                return start_job(pool, n, "heap", (False, turn, True), fits, jobs) if fits else None
        return None

    def left_for_heap():
        return min(memory_left() / 1e9, most - sum(job.used for job in running.values())) - sum(max(0, job.need - job.used) for job in running.values())

    def begin_heap(pool, idle=False):
        jobs, ordinary = min(a.jobs, a.processes), {k for k in a.kinds if k != "heap"}
        most_s = seconds_for_heap(heaps + log, running.values(), a.heap_share, jobs) if ordinary and not idle else math.inf
        if "heap" not in a.kinds or a.processes - sum(job.jobs for job in running.values()) < jobs or min(most_s, a.end - time.time()) < SHORTEST_HEAP_S:
            return None
        ended = {(r["component"], r["kind"]) for r in log if r.get("worker") == keys.get(r["component"])}
        begun = ended | {(job.name, job.kind) for job in running.values()}
        waits = lambda n: "search" in ordinary and (n, "search") not in ended or "loops" in ordinary and (n, "loops") not in begun and components[n].candidate("loops", 0) is not None
        own = {n: [r for r in heaps if r["component"] == n and r["worker"] == keys[n]] for n in components}
        for n in sorted(components, key=lambda n: max((r["at"] for r in own[n]), default=-1)):
            if waits(n) and not idle or (n, "heap") in begun or keeps_failing(own[n], "heap") or not (what := components[n].candidate("heap", 0)):
                continue
            turn = min(LONGEST_HEAP_S, max(SHORTEST_HEAP_S, seconds(own[n])))
            fits = fitting(heaps, (n, "heap"), jobs, jobs, left_for_heap(), not running, most)
            return start_job(pool, n, "heap", (*what, min(turn, a.end - time.time())), fits, jobs) if fits and turn <= most_s else None
        return None

    def start_job(pool, n, kind, what, fits, asked=0):
        job = components[n].begin(kind, what, folder / f"{started}.{n}.{kind}", fits[0], room)
        job.need, job.width = fits[1], max(asked, fits[0])
        running[pool.submit(job.whole)] = job
        begun_last["kind"] = kind
        return job

    def ways_now():
        mine = {n: of_this_worker([r for r in log if r["component"] == n], keys[n]) for n in components}
        active = collections.Counter((job.name, job.kind) for job in running.values() if job.kind != "heap")
        done = active + collections.Counter((r["component"], r["kind"]) for r in log)
        crossing = {n: [job.what["n"] for job in running.values() if job.name == n and job.kind == "pairs"] for n in components}
        ways, early = {}, {}
        late.clear()
        loops = [job for job in running.values() if job.kind == "loops"]
        room, longest = sum(job.jobs for job in loops) < a.loop_share * a.processes, (len(loops) + sum(r["kind"] == "loops" for r in log)) % 2 == 0
        for kind in (k for k in a.kinds if k != "heap"):
            for n, c in components.items():
                if kind == "wake" and "search" in a.kinds and not any(r["kind"] == "search" for r in mine[n]):
                    continue
                better_waits, dry = kind == "loops" and c.better_loop_waits(), is_dry(mine[n], kind)
                unproved = dry or kind not in DRAWN_AT_RANDOM and not any(r["score"] > 0 for r in mine[n] if r["kind"] == kind)
                if keeps_failing(mine[n], kind) or active[n, kind] and (unproved or kind in ONE_AT_A_TIME) or dry and not better_waits and not something_new(log, n, kind, c.givers, transfer.makers(c.schema)):
                    continue
                if (what := c.candidate(kind, done[n, kind], crossing[n], dry)) is not None:
                    due, turn = turn_of_loops(mine[n], a.loop_share)
                    if kind == "loops":
                        if room and (place := place_in_turn(mine[n], better_waits, a.loop_share, longest)):
                            late[n, kind] = place
                        (ways if (n, kind) in late or due > -turn * better_waits else early)[n, kind] = (what, *how_long(due, turn, better_waits))
                    else:
                        ways[n, kind] = what
        return ways or ({} if running else early)

    def ways_at_the_end():
        active = {job.name for job in running.values() if job.kind == "loops"}
        done = collections.Counter(r["component"] for r in log if r["kind"] == "loops")
        return {(n, "loops"): (c.candidate("loops", done[n]), CLOSING_LOOPS_S, "--confirm") for n, c in components.items() if "loops" in a.kinds and n not in closed | active and c.better_loop_waits()}

    def begin(pool, now, ways):
        free, used = max(0, a.processes - sum(job.width for job in running.values())), sum(job.used for job in running.values())
        left = min(memory_left() / 1e9, most - used) - sum(max(0, job.need - job.used) for job in running.values())
        while free and ways:
            n, kind = max(ways.keys() & late.keys(), key=late.get, default=None) or next_job(list(ways), now)
            if fits := fitting(log, (n, kind), min(a.jobs, a.processes), free, left, not running, most):
                return start_job(pool, n, kind, ways[n, kind], fits)
            del ways[n, kind]
        return None

    def end(job, gains, states):
        short, starved = job.short_of_memory(), job.starved()
        long, states_left, aside = [cost for cost, why in job.left if why is True], sum(why is None for _, why in job.left), sum(why == "beside" for _, why in job.left)
        woken = sum(what == "woken" for what, *_ in gains)
        row = {"at": round(before + time.time() - start), "component": job.name, "kind": job.kind, "seconds": round(max(0, job.seconds() - job.listened), 1), **({"heap_seconds": job.listened} if job.listened else {}), "score": round(take.doublings(gains, job.least) + NEW_CAUSE_GAIN * len(job.new), 2), "states": len(states), "learned": sum(what == "value" for what, *_ in gains),
               "causes": [[d["target"], d["cost"], places.told(where)] for d, where in job.new],
               "gains": [[f"{line['target']} after {line.get('a') or 'nothing'}", old or 0, now] for what, _, old, now, line in gains if what == "find" and now >= job.least],
               "loops": [[f"{line['call']}{' after ' + ', '.join(line['settings']) if line.get('settings') else ''} {line['list']}", old or 0, now] for old, now, line in take.better_loops(gains)],
               "worker": keys[job.name], "jobs": job.jobs, "memory": round(job.peak, 2), **({"woken": woken} if woken else {}), **({"failed": job.failed} if job.failed else {}), **({"short": True} if short else {}), **({"starved": starved} if starved else {})}
        (heaps if job.kind == "heap" else log).append(row)
        with open(a.log, "a") as f:
            f.write(json.dumps(row) + "\n")
        print(f"[{row['at']}s] {job.name} {job.kind}: {row['seconds']}s" + f" and {job.listened}s for the heap" * bool(job.listened) + f", {job.jobs} processes, {job.peak:.1f} GB, gain {row['score']}, {len(job.new)} new causes, {len(states)} new states" + f", {row['learned']} numbers learned" * bool(row["learned"]) + (f", left out: {len(long)} too long (up to {max(long, default=0):.3g}), {sum(why is False for _, why in job.left)} too cheap" + f", {states_left} states too long" * bool(states_left) + f", {aside} set aside before" * bool(aside) if job.left else "") + ", lost processes to memory" * short + (f", STARVED {', '.join(starved)}" if starved else "") + (f", FAILED {job.failed}" if job.failed else ""), flush=True)

    with ThreadPoolExecutor(a.processes) as pool:
        changed, told = True, False
        while True:
            over = time.time() >= a.end
            if changed and (not over or ways_at_the_end()):
                now = [*(r for r in log if not (r.get("failed") and r.get("short"))), *({"component": job.name, "kind": job.kind, "seconds": max(WAITING_TURN_S, job.seconds()), "score": 0} for job in running.values() if job.kind != "heap")]
                ways = ways_at_the_end() if over else ways_now()
                nothing_left = not ways
                if job := not over and (begin_first_heap(pool) or begin_heap(pool, nothing_left and not running)) or begin(pool, now, ways):
                    closed |= {job.name} if over else set()
                    started += 1
                    continue
                if over and not running:
                    break
                if nothing_left and not running:
                    print("nothing is left to do: every kind of job rests, has nothing to start from or keeps failing", flush=True)
                    break
                if not running and not told:
                    told = True
                    print(f"no job fits into the {memory_left() / 1e9:.1f} GB that are free, waiting for more", flush=True)
            elif not running:
                break
            done, _ = wait(running, WATCH_EVERY_S, FIRST_COMPLETED) if running else (time.sleep(WATCH_EVERY_S), None)
            memory_used(running.values())
            for f in done or ():
                end(running.pop(f), *f.result())
            changed = bool(done) or not running
    print("what each component brought last:", *(outcome(log, of_this_worker([r for r in log if r["component"] == n], keys[n]), n, c.givers, transfer.makers(c.schema)) for n, c in components.items()), *longer_turns(memories(a.memory, components)), sep="\n  ", flush=True)
    last = {r["component"]: r for r in heaps}
    if about := [*heap.told(lambda: heap_overview(memories(a.memory, components))), *heap.told(lambda: swept_overview(a.memory, {n: c.key for n, c in components.items()}, {n: r["failed"] for n, r in last.items() if r.get("failed")}) if "heap" in a.kinds else [])]:
        print(*about, sep="\n", flush=True)


if __name__ == "__main__":
    main()
