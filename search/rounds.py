from __future__ import annotations

import argparse
import collections
import json
import math
import os
import subprocess
import sys
import time
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

import pairs
import replay
import take
from engine import DEFAULT_BUDGET, PART_SEPARATOR, Schema, caller, count, names, settings

HERE = Path(__file__).resolve().parent
LATEST_JOBS, EVEN_TIME_SHARE = 3, 0.3
WAITING_TURN_S, JOB_LIMIT_S = 120, 3600
LARGE_STATE_CALLS, STATE_RUN_CAP = 100, 3e11
CHEAP_STATE_EVERY, SETTING_STATE_EVERY = 6, 10
KEY_PREFIX_LENGTH = 12
FAILURES = OSError, ValueError, subprocess.SubprocessError
JOB_KINDS = "forms", "search", "pairs", "waiting", "loops", "without"
RESTING_TIME_SHARE, LEAST_RESTING_S = 0.5, 1200


class Component:
    def __init__(self, name, folder, a):
        self.name, self.folder, self.a = name, Path(folder), a
        self.memory = take.Memory(a.memory, name)
        self.schema = Schema(json.loads((self.folder / "schema.json").read_text()))
        self.calls = set(self.schema.calls)
        self.key = (self.folder / "key").read_text() if (self.folder / "key").exists() else ""

    def add(self, lines):
        lines = [{**d, "settings": l} if "program" in d and (l := settings(self.schema, d["program"]["steps"])) else d for d in lines if "program" not in d or set().union(*map(names, d["program"]["steps"])) <= self.calls]
        return self.memory.add(lines)

    def mark(self, lines):
        return f"{self.key[:KEY_PREFIX_LENGTH]} {max((d['n'] for d in lines if d['what'] == 'form'), default=0)}"

    def candidate(self, kind, done):
        lines = self.memory.lines()
        if kind == "forms":
            return None if any(d["what"] == "worker" and d.get("forms") for d in lines) else True
        if kind in ("search", "without"):
            return self.a.seed + done
        if kind == "pairs":
            mark = self.mark(lines)
            states = [d for d in lines if d["what"] == "state" and d.get("crossed") != mark and not d.get("failed")]
            turn = done % SETTING_STATE_EVERY == SETTING_STATE_EVERY - 1
            states = [d for d in states if bool(d.get("settings")) == turn] or [d for d in states if turn or not d.get("settings")]
            finds = [(json.dumps(d["program"]["steps"]), d["cost"]) for d in lines if d["what"] == "find"]

            def value(d):
                head = json.dumps(d["program"]["steps"])[:-1]
                return max((c for t, c in finds if t.startswith(head)), default=0)
            return min(states, key=lambda d: d.get("spent", 0) if done % CHEAP_STATE_EVERY == CHEAP_STATE_EVERY - 1 else (-value(d), -d.get("spent", 0)) if done % 2 == 0 else -d["n"], default=None)
        if kind == "loops":
            return self.a.seed + done if any(d["what"] in ("find", "loop") for d in lines) else None
        some = [d for d in lines if d["what"] == "later" or d["what"] == "find" and d.get("old")]
        return sorted(some, key=lambda d: -d["cost"] / max(1e9, d.get("price") or d["cost"])) or None

    def run(self, kind, what, out):
        return {"forms": self.forms, "search": self.search, "pairs": self.crossing, "waiting": self.waiting, "loops": self.loops, "without": self.without}[kind](what, out)

    def call(self, program, *more, out):
        with open(f"{out}.log", "w") as log:
            subprocess.run([sys.executable, "-B", str(HERE / f"{program}.py"), self.name, *map(str, more), "--adapter", str(self.folder), "--jobs", str(self.a.jobs), "--out", f"{out}.json"], stdout=log, stderr=log, timeout=JOB_LIMIT_S, check=True)
        return json.loads(Path(f"{out}.json").read_text())

    def forms(self, _, out):
        d = self.call("shapes", out=out)
        self.memory.change(lambda lines: next(x for x in lines if x["what"] == "worker").update(forms=True))
        return [{"what": "form", "form": f, "cost": max([*f["costs"].values(), 0])} for f in d["forms"]]

    def search(self, seed, out):
        return take.lines_of_result(self.call("find", "--seed", seed, "--budget", self.a.budget, out=out), f"search {seed}")

    def without(self, seed, out):
        return take.lines_of_result(self.call("find", "--seed", seed, "--budget", self.a.budget, "--leave", *self.a.leave, out=out), f"search {seed} without {' '.join(self.a.leave)}")

    def crossing(self, state, out):
        lines = self.memory.lines()
        Path(f"{out}.states").write_text(json.dumps({"steps": state["program"]["steps"]}) + "\n")
        Path(f"{out}.forms").write_text(json.dumps({"forms": [{**d["form"], "n": d["n"]} for d in lines if d["what"] == "form"]}))
        try:
            worker, _, since = state.get("crossed", "").partition(" ")
            d = self.call("pairs", f"{out}.states", "--shapes", f"{out}.forms", *(["--since", since] if since and worker == self.key[:KEY_PREFIX_LENGTH] else []), out=out)
        except FAILURES:
            self.memory.change(lambda all: [x.update(failed=True) for x in all if x.get("n") == state["n"]])
            raise
        self.memory.crossed(state["n"], self.mark(lines))
        return take.lines_of_result(d, f"pairs behind {state['n']}")

    def loops(self, seed, out):
        open_before = [d["n"] for d in self.memory.of("open")]
        lines = lambda rows: take.lines_of_loops(rows, f"loops {seed}")
        try:
            rows = self.call("loops", self.memory.path, "--seconds", self.a.loop_seconds, "--seed", seed, "--untimed", out=out)
        except subprocess.SubprocessError:
            if Path(f"{out}.json").exists():
                self.add(lines(json.loads(Path(f"{out}.json").read_text())))
            raise
        self.memory.drop(open_before)
        return lines(rows)

    def waiting(self, some, out, turn=WAITING_TURN_S):
        end, new, gone, again = time.time() + turn, [], [], {}

        def one(d):
            if time.time() > end:
                return d, None
            a = replay.run(self.folder / "worker", {"steps": d["program"]["steps"], "digest": "none", "seed": 1})
            return d, cost_of_target(a, d["target"])
        with ThreadPoolExecutor(max(1, self.a.jobs // 2)) as pool:
            for d, cost in pool.map(one, some):
                if cost is not None and d["what"] == "find":
                    again[d["n"]] = cost
                elif cost is not None:
                    gone.append(d["n"])
                    if cost:
                        new.append({**{k: v for k, v in d.items() if k != "n"}, "what": "find", "cost": min(cost, d["cost"])})
        self.memory.drop([*gone, *(n for n, cost in again.items() if not cost)])
        self.memory.change(lambda lines: [(d.update(cost=again[d["n"]]), d.pop("old", None)) for d in lines if d.get("n") in again])
        return new

    def states(self, lines):
        known, heads = {json.dumps(d["program"]["steps"]) for d in self.memory.of("state")}, {}
        for d in lines:
            steps, cut = d["program"]["steps"], d.get("cut")
            for k in {cut[0], *([cut[1]] if self.a.grow else [])} if cut else {1, len(steps) - 1}:
                if 0 < k < len(steps) and sum(map(count, steps[:k])) >= LARGE_STATE_CALLS:
                    heads.setdefault(json.dumps(steps[:k]), steps[:k])

        def one(steps):
            a = replay.run(self.folder / "worker", {"steps": steps, "digest": "none", "max_ins": int(STATE_RUN_CAP), "only": ["meters", "spent", "odd"]})
            return {"what": "state", "program": {"steps": steps}, "meters": a["meters"], "spent": a["spent"]} if a.get("ok") and not a.get("stopped") and not a.get("odd") and a.get("meters") else None
        with ThreadPoolExecutor(max(1, self.a.jobs // 4)) as pool:
            return [d for d in pool.map(one, [s for t, s in heads.items() if t not in known]) if d]


def cost_of_target(a, target):
    if not a.get("ok") or a.get("odd"):
        return 0
    kind, name = target.split(":", 1)
    parts = a.get("whole", {}).get(caller(name), {})
    if kind == "call" or not parts:
        return a["calls"].get(name, {}).get("max", 0)
    return max((c["max"] for part, c in parts.items() if name in (caller(name), caller(name) + PART_SEPARATOR + part)), default=0)


def history(path):
    return [json.loads(line) for line in Path(path).read_text().splitlines()] if Path(path).exists() else []


def loops_are_due(log, component):
    rows = [r for r in log if r["component"] == component]
    last = max((i for i, r in enumerate(rows) if r["kind"] == "loops"), default=None)
    return bool(rows) if last is None else sum(r["seconds"] for r in rows[last + 1:]) >= rows[last]["seconds"]


def last_gain(log, component):
    return max((i for i, r in enumerate(log) if r["component"] == component and r["score"] > 0), default=-1)


def rests(log, component):
    whole, since = (sum(r["seconds"] for r in rows if r["component"] == component) for rows in (log, log[last_gain(log, component) + 1:]))
    return since > max(LEAST_RESTING_S, RESTING_TIME_SHARE * whole)


def brought_last(log, component):
    i = last_gain(log, component)
    if i < 0:
        return f"{component}: nothing"
    r, idle = log[i], sum(x["seconds"] for x in log[i + 1:] if x["component"] == component)
    best = [f"{what} {now:.3g} (before {old:.3g})" for what, old, now in sorted([*r["gains"], *r.get("loops", ())], key=lambda g: -g[2] / max(1, g[1]))[:1]]
    return f"{component}: {', '.join([*best, f'gain {r['score']}'])} by {r['kind']} after {r['at'] / 60:.0f} minutes, then {idle / 60:.0f} minutes of its own without anything"


def next_job(ways, log):
    spent, last = collections.Counter(), collections.defaultdict(list)
    for r in log:
        spent[r["component"], r["kind"]] += r["seconds"]
        last[r["component"], r["kind"]].append(r)
    fresh = [w for w in ways if w not in last]
    if fresh:
        return fresh[0]
    starved = min(ways, key=lambda w: spent[w])
    if spent[starved] < EVEN_TIME_SHARE * sum(spent[w] for w in ways) / len(ways):
        return starved
    return max(ways, key=lambda w: (sum(r["score"] for r in last[w][-LATEST_JOBS:]) / max(1, sum(r["seconds"] for r in last[w][-LATEST_JOBS:])), -spent[w]))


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
    out += [brought_last(log, c) + ("; it rests" if rests(log, c) else "") for c in dict.fromkeys(r["component"] for r in log)]
    best = sorted((g for r in log for g in r["gains"]), key=lambda g: -g[2])
    out += [f"  {g[2]:.2e} (before {g[1]:.2e}) {g[0]}" for g in best[:15]]
    loops = {(r["component"], g[0]): (r, g) for r in log for g in r.get("loops", ())}
    out += [f"  {g[2]:12,.0f} (before {g[1]:12,.0f}) {r['component']} {g[0]}" for r, g in sorted(loops.values(), key=lambda t: (t[1][0].split()[-1], -t[1][2]))]
    return out


def fill_memory(memory, components, files):
    for path in files:
        d, name = Path(path).read_text(), Path(path).stem
        if Path(path).suffix == ".jsonl" and name in components:
            c, saved = components[name], [json.loads(line) for line in d.splitlines()]
            new = [{"what": "find", "target": f"call:{t}", "a": "", "operator": False, "cost": v, "program": {"steps": x["program"]["steps"]}, "from": x.get("from", "saved")} for x in saved if "loop" not in x["program"] for t, v in x["costs"].items()]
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
    ap.add_argument("--jobs", type=int, default=16, help="processes of each job")
    ap.add_argument("--budget", type=float, default=DEFAULT_BUDGET, help="instructions of an ordinary search")
    ap.add_argument("--loop-seconds", type=float, default=600, help="time of a job of the kind `loops`; the next one of its component comes when its other jobs took as long")
    ap.add_argument("--seed", type=int, default=1000, help="seed of the first search; later ones count up")
    ap.add_argument("--kinds", nargs="+", default=JOB_KINDS[:-1], help="kinds of jobs to do")
    ap.add_argument("--leave", nargs="+", default=["begin", "alone"], help="phases that the kind `without` leaves out")
    ap.add_argument("--grow", action="store_true", help="keep the state behind the first call of an expensive pair too, to go on from there")
    ap.add_argument("--fill", nargs="+", default=[], help="results or saved programs to put into the memory")
    ap.add_argument("--states", nargs="+", default=[], help="NAME=FILE with states as pairs.py reads them")
    ap.add_argument("--show", action="store_true", help="only print what the log says")
    a = ap.parse_args()
    log = history(a.log)
    if a.show:
        print(*report(log), sep="\n")
        return
    components = {n: Component(n, f, a) for n, f in (c.split("=") for c in a.components)}
    for c in components.values():
        if on := json.loads(subprocess.run([str(c.folder / "worker"), "--schema"], capture_output=True, text=True, check=True).stdout).get("on"):
            raise SystemExit(f"{c.name}: the memory is for workers without options, on is {', '.join(on)}")
        c.memory.worker(c.key)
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
    folder.mkdir(parents=True, exist_ok=True)
    while time.time() - start < 3600 * a.hours:
        done = collections.Counter((r["component"], r["kind"]) for r in log)
        awake = {n: c for n, c in components.items() if not rests(log, n)}
        ways = {(n, k): w for k in a.kinds for n, c in awake.items() if (k != "loops" or a.kinds == ["loops"] or loops_are_due(log, n)) and (w := c.candidate(k, done[n, k])) is not None}
        if not ways:
            print(f"nothing to do any more for {', '.join(awake)}" if awake else "all components rest: the latest half of the time of each brought nothing", flush=True)
            break
        n, kind = next_job(list(ways), log)
        c, at, failed, states = components[n], time.time(), None, []
        try:
            new = c.run(kind, ways[n, kind], folder / f"{len(log)}.{n}.{kind}")
            gains = c.add(new)
            states = c.add(c.states([line for what, *_, line in gains if what in ("find", "later")]))
        except FAILURES as x:
            gains, failed = [], repr(x)[:200]
        row = {"at": round(before + time.time() - start), "component": n, "kind": kind, "seconds": round(time.time() - at, 1), "score": round(take.doublings(gains), 2), "states": len(states),
               "gains": [[f"{line['target']} after {line.get('a') or 'nothing'}", old or 0, now] for what, _, old, now, line in gains if what == "find" and now >= take.CAUSE_COST],
               "loops": [[f"{line['call']} {line['list']}", old or 0, now] for old, now, line in take.better_loops(gains)], **({"failed": failed} if failed else {})}
        log.append(row)
        with open(a.log, "a") as f:
            f.write(json.dumps(row) + "\n")
        print(f"[{row['at']}s] {n} {kind}: {row['seconds']}s, gain {row['score']}, {len(states)} new states" + (f", FAILED {failed}" if failed else ""), flush=True)
    print("what each component brought last:", *(brought_last(log, n) for n in components), sep="\n  ", flush=True)


if __name__ == "__main__":
    main()
