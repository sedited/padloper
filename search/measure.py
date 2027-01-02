from __future__ import annotations

import collections
import math
import os
import statistics
from pathlib import Path

import heap
from engine import PART_SEPARATOR, caller, estimated_time, kept_counts, untimed

MEASURED_RUNS, CPUS_PER_RUN = 5, 8
MEASURE_SHARE, LEAST_MEASURE_BUDGET = 0.15, 1e11
NANOSECONDS_PER_SECOND = 1e9
COST_KINDS = ("ins", "ns", "kins", "l2", "allocs", "got", "freed", "peak", "alloc_ins")
MEASURE_FIELDS = ["steps", "meters", "sent", "paid", "calls", "max", "max_step", "whole", "loop", "parts", *COST_KINDS, *("max_" + k for k in COST_KINDS), *heap.PEAK_FIELDS.values()]
COST_NAMES = {"l2": "misses", "kins": "kernel_ins", "allocs": "allocations", "got": "allocated_bytes", "freed": "freed_bytes", "peak": "peak_bytes"}


def running():
    return int(Path("/proc/loadavg").read_text().split()[3].split("/")[0])


def estimate(find, m):
    ways = [(m["kernel_ins"] if kernel is None and m else kernel, misses) for kernel, misses in ([find.other[1:]] if find.other else [])]
    ways += [(m["kernel_ins"], m["misses"])] if m else []
    if not ways:
        return {"estimate": find.time}
    low = min(ways, key=lambda w: estimated_time(find.ins, *w))
    return {"estimate": estimated_time(find.ins, *low), **kept_counts(*low)}


def parts(a, target, program=None, sent="sent"):
    target = untimed(target)
    if a.get("rounds"):
        late = a["rounds"][len(a["rounds"]) // 2:]
        return {k: (max if k == "peak" else statistics.fmean)([r[k] for r in late]) for k in COST_KINDS}
    steps = a.get("whole", {}).get(caller(target), {})
    c = a["calls"].get(target) if PART_SEPARATOR not in target else steps.get(target.split(PART_SEPARATOR)[1]) or max([*steps.values(), a["calls"].get(caller(target), {"max": 0})], key=lambda c: c["max"])
    return {**{k: c["max" if k == "ins" else "max_" + k] for k in COST_KINDS}, "parts": c.get("parts"), "state": prior(a, program, c.get("max_step", 0)) if program else None, "price": price(a.get("steps", ()), sent)} if c and c["max"] else None


def price(steps, sent):
    paid = collections.Counter()
    for s in steps:
        for k, v in {sent: s.get("sent", 0), **s.get("paid", {})}.items():
            paid[k] += v
    return dict(paid)


def prior(a, program, at):
    done = a.get("steps", ())
    if at >= len(done):
        return None
    step = program["steps"][at]
    end = at + ("s" in step or step.get("n", 1) > 1)
    return {"steps": end, "meters": done[end - 1]["meters"], "spent": a["spent"]} if end and "meters" in done[end - 1] else None


def shares(p):
    return {n: {"time_s": q["ns"] / NANOSECONDS_PER_SECOND, "misses": q["l2"], **({"times": q["times"]} if q["times"] else {})} for n, q in sorted(p.items(), key=lambda t: -t[1]["ns"])}


def measured(engine, rows, most):
    programs = {}
    for i, (target, program, cap) in enumerate(rows):
        programs.setdefault(str(program), (program, cap, []))[2].append((i, target))

    def run(job):
        (program, cap, wanted), inside = job
        engine.renew("worker_full")
        others = running()
        a = engine.ask({**program, "digest": "none", "only": MEASURE_FIELDS, "inside": inside}, cap, most / engine.budget, "worker_full")
        if not a or a.get("stopped"):
            return []
        high = None if inside else heap.listened(engine, lambda: heap.peaks(a.get("calls", {}), engine.schema), None)
        high = high and {"program": program, "calls": high, "sent": price(a.get("steps", ()), engine.schema.sent)[engine.schema.sent]}
        return [(i, inside, others, parts(a, target, program, engine.schema.sent), high) for i, target in wanted]

    jobs = [(p, False) for p in programs.values()] + [(p, inside) for p in programs.values() for inside in (True, *[False] * (MEASURED_RUNS - 1))]
    found = [t for l in engine.map(run, jobs, math.ceil(engine.jobs * CPUS_PER_RUN / (os.cpu_count() or 1))) for t in l if t[3]]
    out = []
    for i in range(len(rows)):
        runs = [(others, p) for j, inside, others, p, _ in found if j == i and not inside]
        split = [p["alloc_ins"] / max(1, p["ins"]) for j, inside, _, p, _ in found if j == i and inside]
        high = next((h for j, *_, h in found if j == i and h), None)
        times = [p["ns"] / NANOSECONDS_PER_SECOND for _, p in runs]
        best = min((p for _, p in runs), key=lambda p: p["ns"], default={}).get("parts")
        out.append({"time_s": min(times), "time_median_s": statistics.median(times), "runs": len(times), **{name: round(min(p[k] for _, p in runs)) for k, name in COST_NAMES.items()},
                    **({"allocator": round(split[0], 3)} if split else {}), **({"parts": shares(best)} if best else {}), **({"state": runs[0][1]["state"]} if runs[0][1].get("state") else {}), **({"price": runs[0][1]["price"]} if runs[0][1].get("price") else {}), **({"peaks": high} if high else {}), "running": round(statistics.median(others for others, _ in runs)), "cpus": os.cpu_count()} if runs else None)
    return out


def told(m):
    expensive = [f"{n} {q['time_s']:.2g} s, {q['misses']:.2g} misses" + (f", {q['times']:,} times" if q.get("times", 0) > 1 else "") for n, q in [*m.get("parts", {}).items()] if q["time_s"] > m["time_s"] / 50]
    price = f"the program costs {', '.join(f'{v:,} {k}' for k, v in m['price'].items())}; " if "price" in m else ""
    share = f" ({m['allocator']:.0%} of the instructions allocate and free)" if "allocator" in m else ""
    return (price + f"{m['time_s']:.3g} s (median of {m['runs']}: {m['time_median_s']:.3g}), {m['misses']:.3g} cache misses, {m['kernel_ins']:.3g} kernel instructions, "
            f"{m['allocations']:,} allocations, {m['allocated_bytes']:,} bytes allocated, {m['freed_bytes']:,} freed{share}, peak {m['peak_bytes']:,}" + (f"; {'; '.join(expensive)}" if expensive else ""))


def loaded(rows):
    busy = [m for m in rows if m and 2 * m["running"] > m["cpus"]]
    return [f"THE MACHINE WAS LOADED: {min(m['running'] for m in busy)} to {max(m['running'] for m in busy)} processes running on {busy[0]['cpus']} CPUs in {len(busy)} of {sum(map(bool, rows))} measurements; their times and cache misses are too high"] if busy else []
