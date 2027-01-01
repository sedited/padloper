from __future__ import annotations

import collections
import json
import math
import os
import statistics
from pathlib import Path

from engine import PART_SEPARATOR, caller, estimated_time, kept_counts, untimed

MEASURED_RUNS, CPUS_PER_RUN = 5, 8
MEASURE_SHARE, LEAST_MEASURE_BUDGET = 0.15, 1e11
NANOSECONDS_PER_SECOND = 1e9
COST_KINDS = ("ins", "ns", "kins", "l2", "allocs", "got", "freed", "peak", "alloc_ins")
PEAK_FIELDS = {"bytes": "top_peak", "step": "top_step", "at": "top_at", "ins": "top_ins"}
MAKERS = {"heap_own": "component", "heap_returned": "returned", "heap_outside": "outside"}
GROWTH_FIELDS = ["loop", "ins", "held", "made", *MAKERS.values()]
HEAP_RESULTS = *MAKERS, "heap_rounds", "heap_sizes", "heap_size", "heap_done", "heap_long", "heap_until", "heap_stops", "heap_slower"
HEAP_COLUMNS = {"peaks", "heap_rise", "heap_rise_rounds", "heap_peak", "heap_peak_of", *HEAP_RESULTS}
# over 30 rounds 254 of 781 loops left more and more heap, 30 of them by the component itself; 300 rounds at two sizes sorted them rightly
GROWTH_ROUNDS, GROWTH_SIZES = 300, 2
# 3,000 rounds left four structures of those that the component had filled for 300, and two of these four end later still
LONG_GROWTH_ROUNDS = 3000
# what the rule was tried on kept at least so many bytes a round
LEAST_GROWTH = 100
FULL_SHARE = 0.99
MEASURE_FIELDS = ["steps", "meters", "sent", "paid", "calls", "max", "max_step", "whole", "loop", "parts", *COST_KINDS, *("max_" + k for k in COST_KINDS), *PEAK_FIELDS.values()]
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


def peaks(calls, schema, since=0):
    return {n: {k: c[field] for k, field in PEAK_FIELDS.items() if field in c} for n, c in calls.items() if c.get("top_peak") and c.get("top_step", 0) >= since and n not in schema.build}


def largest(found):
    best = {}
    for p in sorted(found, key=lambda p: -p["bytes"]):
        best.setdefault((p["call"], bool(p.get("settings"))), p)
    return [*best.values()]


def rise(values, looks, begin, end):
    before, inside = ([v for v, r in zip(values, looks) if low <= r < high] for low, high in ((0, begin), (begin, end)))
    return max(0, max(inside) - max(before)) / (end - begin) if before and inside else 0


def last_third(values, looks, rounds):
    return rise(values, looks, math.ceil(2 * rounds / 3), rounds)


def growth(l, rounds):
    made, looks = l.get("made") or {}, l.get("looks") or range(rounds)
    found = {name: last_third(made[k], looks, rounds) for name, k in MAKERS.items() if k in made}
    if "heap_own" in found and 2 * found["heap_own"] < rise(made["component"], looks, rounds // 10, math.ceil(13 * rounds / 30)):
        found |= {"heap_own": 0, **({"heap_slower": found["heap_own"]} if found["heap_own"] >= LEAST_GROWTH else {})}
    return {"heap_rounds": rounds, **{k: round(v, 1) for k, v in found.items()}}


def full_at(l, rounds):
    seen = [(r, v) for r, v in zip(l.get("looks") or range(rounds), l["made"]["component"]) if r < rounds]
    low, high = min(v for _, v in seen), max(v for _, v in seen)
    return next(r for r, v in seen if v >= low + FULL_SHARE * (high - low)) + 1


def longer_look(first, more, size):
    if not more or "heap_own" not in more or more["heap_own"] >= size * LEAST_GROWTH:
        return {}
    return {"heap_own": 0, "heap_until": first["heap_own"], **({"heap_slower": more["heap_slower"]} if "heap_slower" in more else {"heap_stops": size * more["heap_full"]} if size >= 1 else {})}


def grows(row):
    return row.get("heap_own", 0) >= LEAST_GROWTH


def surely(row):
    return grows(row) and row["heap_rounds"] >= GROWTH_ROUNDS and row.get("heap_sizes") == GROWTH_SIZES


def unseen(row):
    return row.get("heap_rise", 0) >= LEAST_GROWTH and not row.get("heap_done")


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
        if high := not inside and peaks(a.get("calls", {}), engine.schema):
            high = {"program": program, "calls": high, "sent": price(a.get("steps", ()), engine.schema.sent)[engine.schema.sent]}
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


def highest(measurements):
    return largest({"call": n, **p, "sent": high["sent"], "program": high["program"]} for m in measurements if m and (high := m.pop("peaks", None)) for n, p in high["calls"].items())


def peaks_told(found, sent):
    where = lambda p: f", the call {p['at'] + 1:,} of step {p['step']}" if "step" in p and "at" in p else ""
    return ["most heap at once in one call"] * bool(found) + [f"  {p['call']:28} {p['bytes']:>15,} bytes" + (f" with {p['ins']:,} instructions" if "ins" in p else "") + where(p) + (f", in a round of {p['a_round']:,} {sent}" if "a_round" in p else f", in a program of {p['sent']:,} {sent}") + (f", with the setting {', '.join(p['settings'])}" if p.get("settings") else "") for p in found]


def growing_told(r, sent):
    seen = [f"{r['heap_rounds']:,}", *([f"{4 * r['heap_rounds']:,}"] if r.get("heap_size") == 4 else []), *([f"{r['heap_long']:,}"] if r.get("heap_long") else [])]
    seen = " and ".join([", ".join(seen[:-1]), seen[-1]] if seen[1:] else seen) + " rounds" + ", also at a quarter of the size" * (r.get("heap_size") == 1 / 4)
    return f"  {r['call']:28} {'grows' if surely(r) else 'grows so far'} by {r['heap_own']:,.0f} bytes a round that the component made, for {r[sent]:,} {sent}, seen for {seen}; {r.get('heap_returned', 0):,.0f} handed back or the adapter's, {r.get('heap_outside', 0):,.0f} made outside the measured calls"


def growth_told(rows, sent):
    some = [*{json.dumps(r["program"]["steps"]): r for r in rows if r.get("heap_rise", 0) >= LEAST_GROWTH}.values()]
    looked = [r for r in some if "heap_rounds" in r]
    out = ["what loops leave on the heap"] * bool(some) + [growing_told(r, sent) for r in sorted(filter(grows, looked), key=lambda r: -r["heap_own"])]
    for r in sorted((r for r in looked if "heap_until" in r), key=lambda r: -r["heap_until"]):
        out.append(f"  {r['call']:28} " + (f"stops at {r['heap_stops']:,.0f} rounds" if "heap_stops" in r else "slows down to less than half" if "heap_slower" in r else "stops at a quarter of the size") + f", before that {r['heap_until']:,.0f} bytes a round that the component made, for {r[sent]:,} {sent}")
    others = sorted((r for r in looked if "heap_own" in r and r["heap_own"] < LEAST_GROWTH and "heap_until" not in r), key=lambda r: -r.get("heap_outside", 0))
    for r in (r for r in others if r.get("heap_outside", 0) >= LEAST_GROWTH):
        out.append(f"  {r['call']:28} stays: {r['heap_own']:,.0f} bytes a round that the component made and {r['heap_outside']:,.0f} made outside the measured calls, for {r[sent]:,} {sent}; the adapter's own or kept by the component, that isn't told apart; {r['heap_rounds']:,} rounds")
    told = ((len(some) - len(looked), "not looked at yet, whether the component keeps something isn't known"),
            (sum("heap_slower" in r for r in others), "where what the component made rises by less than half as much at the end as at the beginning"),
            (sum(r.get("heap_outside", 0) < LEAST_GROWTH and "heap_slower" not in r for r in others), f"ran again and kept less than {LEAST_GROWTH} bytes a round of what the component made or what was made outside the measured calls"),
            (sum("heap_own" not in r and r["heap_rounds"] > 0 for r in looked), "where the worker doesn't say who made what stays"),
            (sum(not r["heap_rounds"] for r in looked), "that could not run again"))
    return out + [f"  {n:,} {'loop' if n == 1 else 'loops'} {text}" for n, text in told if n]
