from __future__ import annotations

import argparse
import itertools
import json
import os
import random
import sys
import time
from pathlib import Path

import loops
from engine import CAP_MARGIN, COST_FIELDS, SHORT_RUN_CAP, UNLIMITED_BUDGET, Engine, finished, named, names

RAISE_FIELDS = [*COST_FIELDS, "room", "sent", "ret"]
SMALL_PROGRAM_COST, GROWTH_CAPS, FULL_PROGRAM_CAP = 2e8, (1e9, 6e9, 3e10), 6e10
NEAR_FACTORS, FAR_FACTORS, ADDED_REPEATS = (2, 4), (32, 256, 2048), (1, 32, 1024)
LEAST_GROWTH_GAIN, HALVED_VALUE_SHARE = 1.03, 0.7
WAYS_PER_STEP, PROGRAMS_PER_ASK = 500, 3
STARTING_PROGRAMS, OTHER_CALLS, LARGEST_COUNT = 8, 150, 1 << 20


def text(x):
    return json.dumps(x, sort_keys=True)


def numbers(schema, steps):
    for i, j, name, now, limits in loops.sizes_in(schema, steps):
        yield (i, j, name, False), now, limits or (1, LARGEST_COUNT)
    for i, step in enumerate(steps):
        for j, node in enumerate(loops.nodes(step)):
            for a in schema.calls[node["c"]]["args"] if "c" in node else ():
                v = node["a"].get(a["name"])
                if a["kind"] == "list" and isinstance(v, dict) and "n" in v:
                    yield (i, j, a["name"], True), v["n"], (1, a["max_len"])


def put(steps, values):
    out = loops.resized_at(steps, [(i, j, name, v) for (i, j, name, length), v in values.items() if not length])
    for (i, j, name, length), v in values.items():
        if length:
            list(loops.nodes(out[i]))[j]["a"][name]["n"] = v
    return out


def deeper(steps):
    def under(v):
        return {**v, "k": [0, *v["k"]]} if isinstance(v, dict) and "k" in v else [under(x) for x in v] if isinstance(v, list) else v

    out = [loops.copied(s) for s in steps]
    for node in (n for s in out for n in loops.nodes(s) if "a" in n):
        node["a"] = {name: under(v) for name, v in node["a"].items()}
    return out


def rounds_between(steps, end):
    out, part = [], []
    for step in loops.flat(steps):
        if "s" in step and names(step) & end:
            body = next((n["s"] for n in loops.nodes(step) if any(s.get("c") in end for s in n.get("s", ()))), None)
            if body:
                at = next(i for i, s in enumerate(body) if s.get("c") in end)
                out.append([*body[at + 1:], *body[:at]])
            part = []
        elif step.get("c") in end:
            out.append(part)
            part = []
        else:
            part.append(step)
    return [p for p in (*out, part) if p]


class Raise:
    def __init__(self, engine, seed, log):
        self.e, self.s, self.log, self.random = engine, engine.schema, log, random.Random(seed)
        self.end, self.known, self.others = {s["c"] for s in self.s.finish}, {}, []

    def ask(self, some, cap):
        a = self.e.ask({"steps": [], "digest": "none", "only": RAISE_FIELDS, "tries": [{"steps": finished(self.s, s), "digest": "none", "only": RAISE_FIELDS, "max_ins": int(cap)} for s in some]}, 1e14, state=named([]))
        return a["tries"] if a and a.get("tries") else [{} for _ in some]

    def cost(self, forms, cap, each=1):
        todo, out = list({text(s): s for s in forms if text(s) not in self.known}.values()), {}
        parts = [todo[i:i + each] for i in range(0, len(todo), each)]
        for part, got in zip(parts, self.e.map(lambda p: self.ask(p, cap), parts)):
            for s, a in zip(part, got):
                out[text(s)] = a
                if not a.get("stopped") or cap >= FULL_PROGRAM_CAP:
                    self.known[text(s)] = a
        return [self.known.get(k := text(s), out.get(k, {})) for s in forms]

    def value(self, a):
        if not a.get("ok") or a.get("stopped"):
            return 0, 0, 0
        step = a["steps"][-1]
        cost = step["ins"] if step.get("ret") and not a.get("cut") else 0
        full = max((most / of for _, _, of, most in (step.get("room") or {}).values() if of > 0), default=0)
        return cost / full if 0 < full <= 1 else 0, cost, full

    def best(self, forms, cap, each=1):
        return max(((self.value(a), s) for a, s in zip(self.cost(forms, cap, each), forms)), key=lambda x: x[0][0], default=((0, 0, 0), None))

    def small(self, steps):
        while True:
            a = self.cost([steps], GROWTH_CAPS[-1])[0]
            now = self.value(a)
            counts = [(k, n) for k, n, _ in numbers(self.s, steps) if n > 1 and (k[2] is None or k[3])]
            if now[0] and a.get("spent", 0) <= SMALL_PROGRAM_COST or not counts:
                return now, steps
            ways = [put(steps, {k: n // 2}) for k, n in counts]
            got = [(self.value(a)[0], a.get("spent", 0), s) for a, s in zip(self.cost(ways, GROWTH_CAPS[-1]), ways)]
            good = [x for x in got if x[0] and x[0] >= HALVED_VALUE_SHARE * max(now[0], *(y[0] for y in got))]
            if not good:
                return now, steps
            steps = min(good, key=lambda x: x[1])[2]

    def ways(self, steps):
        all = list(numbers(self.s, steps))
        now = {k: n for k, n, _ in all}
        up = {by: {k: min(hi, max(n + 1, n * by)) for k, n, (_, hi) in all if n < hi} for by in (*NEAR_FACTORS, *FAR_FACTORS)}
        down = {by: {k: max(lo, n // by) for k, n, (lo, _) in all if n > lo} for by in NEAR_FACTORS}
        one = [{k: x} for by in (up, down) for l in by.values() for k, x in l.items()]
        two = [{a: up[2][a], b: up[2][b]} for a, b in itertools.combinations(up[2], 2)]
        two += [{a: up[by][a], b: up[2][b]} for by in FAR_FACTORS for a, b in itertools.permutations(up[2], 2)]
        two += [{a: up[by][a], b: down[by][b]} for by in NEAR_FACTORS for a, b in itertools.product(up[by], down[by]) if a != b]
        self.random.shuffle(two)
        return [put(steps, w) for w in (one + two)[:WAYS_PER_STEP] if any(now[k] != v for k, v in w.items())]

    def singles(self):
        out = {}
        for name, c in self.s.calls.items():
            if not c.get("auto") and name not in self.end:
                step = {"c": name, "a": {a["name"]: [] if a["kind"] == "list" else 0 if a.get("options") or a["kind"] == "id" else a["lo"] for a in c["args"]}}
                out[text(step)] = step
        return [*out.values(), *(s for s in self.others if text(s) not in out)]

    def around(self, steps):
        return [form for s in self.singles() for n in ADDED_REPEATS for form in ([*steps, {**s, "n": n}], [{**s, "n": n}, *steps])]

    def grow(self, now, steps, until):
        path, size = [now[0]], 0
        while size < len(GROWTH_CAPS) and self.e.spent < until:
            for more in self.ways, self.around:
                got, form = self.best(more(steps), GROWTH_CAPS[size], PROGRAMS_PER_ASK if not size else 1)
                if got[0] > LEAST_GROWTH_GAIN * now[0]:
                    now, steps = got, form
                    path.append(now[0])
                    break
            else:
                size += 1
        return now, steps, path

    def filled(self, now, steps):
        joints = [[], *([s] for s in self.singles())]
        joint = max(zip((self.value(a)[0] for a in self.cost([[{"n": 3, "s": deeper([*steps, *j])}] for j in joints], GROWTH_CAPS[1])), joints), key=lambda x: x[0])[1]
        most = min(1 / now[2], FULL_PROGRAM_CAP / max(1, now[1])) if now[2] else 1
        forms = [[{"n": max(1, int(most * part)), "s": deeper([*steps, *joint])}] for part in (0.99, 0.9, 0.5, 0.25, 0.06)]
        return max([(now, steps), *((self.value(a), s) for a, s in zip(self.cost(forms, CAP_MARGIN * FULL_PROGRAM_CAP), forms))], key=lambda x: x[0][1])

    def run(self, saved, spend):
        self.ask([[]], SHORT_RUN_CAP)
        saved = list({text(p): p for steps in saved for p in rounds_between(steps, self.end)}.values())
        self.others = list({text(x): x for steps in saved for s in steps for n in loops.nodes(s) if "c" in n and all(isinstance(v, int) for v in n["a"].values()) for x in [{"c": n["c"], "a": n["a"]}]}.values())[:OTHER_CALLS]
        rows = sorted(((self.value(a), steps) for steps, a in zip(saved, self.cost(saved, GROWTH_CAPS[-1]))), key=lambda x: -x[0][0])
        starts = {}
        for now, steps in rows:
            if now[0]:
                starts.setdefault(frozenset().union(*map(names, steps)), (now, steps))
        starts = list(starts.values())[:STARTING_PROGRAMS]
        self.log(f"{len(saved)} programs, {sum(1 for r in rows if r[0][0])} of them meet a limit")
        out = []
        for i, (before, steps) in enumerate(starts):
            if self.e.spent >= spend:
                break
            start = time.time()
            now, steps = self.small(steps)
            now, steps, path = self.grow(now, steps, self.e.spent + (spend - self.e.spent) / (len(starts) - i) * 2)
            done, program = self.filled(now, steps)
            self.log(f"{before[0]:.3g} with its limit full, now {now[0]:.3g} by calculation ({' '.join(f'{x:.2g}' for x in path)}); ran {done[1]:.3g} at {done[2]:.0%} of the limit, {done[0]:.3g} for a full one; {time.time() - start:.0f}s")
            out.append({"target": "call:" + self.s.finish[0]["c"], "claim": done[1], "full": done[2], "calculated": max(done[0], now[0]), "before": before[0], "program": {"steps": finished(self.s, program), "digest": "none"}})
            yield out


def read(path):
    if path.suffix == ".jsonl":
        rows = [json.loads(line) for line in path.read_text().splitlines()]
    else:
        d = json.loads(path.read_text())
        rows = d["results"] if isinstance(d, dict) else d
    return [r["program"]["steps"] for r in rows if "program" in r]


def main():
    ap = argparse.ArgumentParser(prog="raised")
    ap.add_argument("component", help="name of the adapter")
    ap.add_argument("results", nargs="+", help="results or saved programs with a finishing call")
    ap.add_argument("--adapter", required=True, help="folder of the worker")
    ap.add_argument("--jobs", type=int, default=max(1, len(os.sched_getaffinity(0)) // 3), help="processes")
    ap.add_argument("--seed", type=int, default=0, help="what is drawn at random")
    ap.add_argument("--spend", type=float, default=1e13, help="instructions after which no further program is begun")
    ap.add_argument("--out", required=True, help="file for the results")
    a = ap.parse_args()
    e = Engine(Path(a.adapter), UNLIMITED_BUDGET, a.jobs, print)
    e.record = lambda *_: None
    if not e.schema.finish:
        e.close()
        sys.exit(f"{a.component}: no call ends a program, so nothing says what a limit is full of")
    start = time.time()
    try:
        saved = [x for f in a.results for x in read(Path(f))]
        for out in Raise(e, a.seed, lambda m: print(m, file=sys.stderr, flush=True)).run(saved, a.spend):
            Path(a.out).write_text(json.dumps({"component": a.component, "results": out}))
        print(f"{e.spent:.3g} instructions, {time.time() - start:.0f}s")
    finally:
        e.close()


if __name__ == "__main__":
    main()
