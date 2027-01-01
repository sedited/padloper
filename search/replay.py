from __future__ import annotations

import argparse
import hashlib
import json
import os
import subprocess
import sys
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))

from engine import made_by, spelled
from project import place

SLOWER_FACTOR, CHEAPER_FACTOR, LEAST_REPORTED_COST = 1.25, 0.8, 5000
REPLAY_SEEDS, SAME_COST_TOLERANCE = (0, 1, 2), 1e-4


def build(component, src, out):
    return build_in(Path(out) / component, component, src)


def build_in(d, component, src, *how):
    r = subprocess.run([str(place("build", HERE.parent / "build.sh")), *how, component, str(src), str(d)], capture_output=True, text=True)
    if r.returncode:
        raise SystemExit(f"{component}: build failed\n{r.stderr[-2000:]}")
    return d


def run(worker, program):
    r = subprocess.run([str(worker)], input=spelled(Path(worker).parent, program) + "\n", capture_output=True, text=True)
    try:
        return json.loads(r.stdout.splitlines()[-1])
    except (IndexError, ValueError):
        return {"ok": False, "err": f"worker exit {r.returncode}"}


def cost(answer, target):
    if not answer.get("ok"):
        return None
    if target == "loop":
        loop = answer.get("loop") or {}
        return loop.get("cost") if loop.get("stable") else 0
    return answer["calls"].get(target, {}).get("max", 0)


def verdict(old, new):
    if new is None:
        return "ERROR"
    if new > SLOWER_FACTOR * old and new > LEAST_REPORTED_COST:
        return "SLOWER"
    if new < CHEAPER_FACTOR * old and old > LEAST_REPORTED_COST:
        return "cheaper"
    return "same"


def load(names):
    out = []
    for p in sorted(place("corpus").glob("*.jsonl")):
        if not names or p.stem in names:
            for i, line in enumerate(p.read_text().splitlines(), 1):
                out.append((f"{p.stem}:{i}", {"component": p.stem, **json.loads(line)}))
    return out


def text(entries):
    return "".join(json.dumps({k: d[k] for k in ("costs", "from", "operator", "program") if k in d}, separators=(",", ":")) + "\n" for d in entries)


def save(entries):
    by = {}
    for _, d in entries:
        by.setdefault(d["component"], []).append(d)
    for c, some in by.items():
        (place("corpus") / f"{c}.jsonl").write_text(text(some))


def near(old, new):
    return new is not None and abs(new - old) <= SAME_COST_TOLERANCE * old


def settled(rows, again):
    if all(r[5] not in ("SLOWER", "cheaper") for r in rows):
        return rows
    answers = [again(seed) for seed in REPLAY_SEEDS]
    return [(*r[:5], "layout" if r[5] in ("SLOWER", "cheaper") and any(near(r[3], cost(a, r[2])) for a in answers) else r[5]) for r in rows]


def compare(entries, dirs, jobs):
    def one(e):
        p, d = e
        a = run(dirs[d["component"]] / "worker", d["program"])
        rows = []
        for t, old in d["costs"].items():
            new = cost(a, t)
            rows.append((p, d, t, old, new, verdict(old, new)))
        return settled(rows, lambda seed: run(dirs[d["component"]] / "worker", {**d["program"], "seed": seed}))
    with ThreadPoolExecutor(jobs) as ex:
        return [r for rows in ex.map(one, entries) for r in rows]


def state(d, component):
    try:
        saved = (place("corpus") / f"{component}.jsonl").read_text()
        others = made_by([json.loads(line) for line in saved.splitlines()]) if '"made_by"' in saved else ()
        return hashlib.sha256(b"".join((folder / "key").read_bytes() for folder in (d, *(d.parent / n for n in sorted(others)))) + saved.encode()).hexdigest()
    except OSError:
        return None


def changed(dirs):
    def clean(c, d):
        return (d / "clean").exists() and (d / "clean").read_text() == state(d, c)
    return {c: d for c, d in dirs.items() if not clean(c, d)}


def remember(dirs, rows):
    bad = {d["component"] for _, d, *_, v in rows if v not in ("same", "layout")}
    for c, d in dirs.items():
        if c in bad:
            (d / "clean").unlink(missing_ok=True)
        elif now := state(d, c):
            (d / "clean").write_text(now)


def main():
    ap = argparse.ArgumentParser(prog="replay")
    ap.add_argument("components", nargs="*", help="names; none: those that changed since their last clean replay")
    ap.add_argument("--src", default="", help="source tree to build from, in place of the usual one")
    ap.add_argument("--out", help="folder for the workers")
    ap.add_argument("--jobs", type=int, default=min(16, os.cpu_count() or 1), help="processes")
    ap.add_argument("--record", action="store_true", help="store the new costs")
    ap.add_argument("--every", action="store_true", help="all components, also those that did not change")
    ap.add_argument("--json", help="file for every cost, old and new")
    ap.add_argument("--take", nargs="+", metavar="RESULTS", help="save what is worth it from these results, on a branch of its own")
    ap.add_argument("--branch", default="saved-programs", help="name of that branch")
    a = ap.parse_args()
    a.out = a.out or place("out")
    if a.take:
        import take
        return take.main(a.take, lambda c: build(c, a.src, a.out), load([]), a.branch, a.jobs)
    entries = load(a.components)
    if not entries:
        raise SystemExit("no saved programs for " + " ".join(a.components))
    names = {d["component"] for _, d in entries}
    built = sorted(names | made_by(entries))
    with ThreadPoolExecutor(4) as ex:
        dirs = {c: d for c, d in zip(built, ex.map(lambda c: build(c, a.src, a.out), built)) if c in names}
    if not a.components and not a.every and not a.record:
        new = changed(dirs)
        if len(new) < len(dirs):
            print(f"{len(dirs) - len(new)} components are as they were at their last clean replay (--every runs them too): {' '.join(sorted(set(dirs) - set(new)))}")
        dirs, entries = new, [e for e in entries if e[1]["component"] in new]
    rows = compare(entries, dirs, a.jobs)
    if a.record:
        for p, d in entries:
            mine = {t: old if v == "layout" else new for q, _, t, old, new, v in rows if q == p and new}
            d["costs"] = mine or d["costs"]
        save(entries)
    remember(dirs, [r for r in rows if not a.record or r[5] == "ERROR"])
    shown = [r for r in rows if r[5] != "same"]
    for p, d, t, old, new, v in sorted(shown, key=lambda r: -(r[4] or 0) / max(r[3], 1)):
        print(f"{v:8} {d['component']:12} {t:28} {old:>15,} -> {new if new is None else format(new, ','):>15}  {p}")
    if a.json:
        Path(a.json).write_text(json.dumps([{"program": p, "target": t, "old": old, "new": new, "verdict": v} for p, _, t, old, new, v in rows]))
    count = {v: sum(r[5] == v or v == "same" and r[5] == "layout" for r in rows) for v in ("same", "SLOWER", "cheaper", "ERROR")}
    print(f"{len(entries)} programs, {len(rows)} costs: " + ", ".join(f"{n} {v}" for v, n in count.items()))
    print(f"{sum(r[5] in ('layout', 'SLOWER', 'cheaper') for r in rows)} costs differed and were repeated with seeds {', '.join(map(str, REPLAY_SEEDS))}: {sum(r[5] == 'layout' for r in rows)} gave the saved cost again")
    sys.exit(1 if count["SLOWER"] or count["ERROR"] else 0)


if __name__ == "__main__":
    main()
