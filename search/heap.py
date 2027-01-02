from __future__ import annotations

import itertools
import json
import math
import sys

PEAK_FIELDS = {"bytes": "top_peak", "step": "top_step", "at": "top_at", "ins": "top_ins"}
MAKERS = {"heap_own": "component", "heap_returned": "returned", "heap_outside": "outside"}
LOOK_FIELDS = ["loop", "ins", "held", "made", "meters", *MAKERS.values()]
METER_FIELDS = "heap_meter", "heap_meter_max", "heap_meter_pace", "heap_meter_rounds"
UNKNOWN = {"heap_slower": 0, "heap_open": 0, "heap_jump": 0, "heap_jump_round": 0, "heap_filling": "", "heap_beside": ""}
RESULTS = *MAKERS, *METER_FIELDS, *UNKNOWN, "heap_rounds", "heap_second", "heap_quarter", "heap_long", "heap_one", "heap_other", "heap_until", "heap_stops", "heap_still", "heap_done"
COLUMNS = {"peaks", "heap_rise", "heap_rise_rounds", "heap_peak", "heap_peak_of", "heap_peak_rounds", *RESULTS}
# over 300 rounds 254 of 781 loops left more and more heap, 31 of them by the component itself; told apart by who made it, and at two sizes, they were sorted rightly
ROUNDS = 300
# 3,000 rounds left four structures of those that the component had filled for 300, and two of these four end later still
LONG_ROUNDS = 3000
# an answer has all numbers of every round
MOST_ROUNDS = 30000
# a loop that is too expensive for so many rounds runs as many as fit, and in a later job again only if it is worth the difference
WORTH_ANOTHER_LOOK = 2
# a look takes no more memory than the search did before it, or this, so that later jobs are given as many processes as without it
LEAST_LOOK_HEAP = 1e8
# a run is that much longer than what a level needs to get full, so that its last third comes after that
FILLED_FACTOR = 1.8
# a judgement, it only decides which of several levels is named and from where on a loop can have slowed down
EXPLAINED_SHARE = 0.5
# what the rule was tried on kept at least so many bytes a round
LEAST_GROWTH = 100
# a structure that doubles, or takes half as much again, was at least a quarter as large two jumps before
JUMP_SHARE = 0.25
UNREADABLE = TypeError, ValueError, KeyError, IndexError, AttributeError, ArithmeticError
NOT_ONLY_ITS_OWN = "may hold memory of the adapter"


def listened(engine, f, otherwise):
    try:
        return f()
    except UNREADABLE as x:
        before = engine.sums["unread"]
        engine.sums.add("unread", 1)
        if not before:
            print(f"some of what the worker says about the heap can't be read and is left out: {type(x).__name__} {x}", file=sys.stderr, flush=True)
        return otherwise


def numbers(values, n, name):
    if len(values) < n or not all(isinstance(v, (int, float)) for v in values):
        raise ValueError(f"{name} has {len(values)} of {n} numbers")
    return values[:n]


def peaks(calls, schema, since=0):
    return {n: {k: c[field] for k, field in PEAK_FIELDS.items() if isinstance(c.get(field), (int, float))} for n, c in calls.items() if isinstance(c.get("top_peak"), (int, float)) and c["top_peak"] > 0 and (c.get("top_step") or 0) >= since and n not in schema.build}


def largest(found):
    best = {}
    for p in sorted(found, key=lambda p: -p["bytes"]):
        best.setdefault((p["call"], bool(p.get("settings"))), p)
    return [*best.values()]


def highest(measurements):
    return largest({"call": n, **p, "sent": high["sent"], "program": high["program"]} for m in measurements if m and (high := m.pop("peaks", None)) for n, p in high["calls"].items())


def confirmed(a, l, rounds, schema, since):
    out = {}
    if "held" in l:
        looks = [r for r in l.get("looks") or range(rounds) if r < rounds]
        held = numbers(l["held"], len(looks), "held")
        out = {"heap_rise": round((max(held) - held[0]) / max(1, looks[-1] - looks[0]), 1), "heap_rise_rounds": rounds}
    high = max(peaks(a.get("calls", {}), schema, since).items(), key=lambda t: t[1]["bytes"], default=None)
    return {**out, **({"heap_peak": high[1]["bytes"], "heap_peak_of": high[0], "heap_peak_rounds": rounds} if high else {})}


def rises(values):
    top = [*itertools.accumulate(values, max)]
    return [(r, top[r] - top[r - 1], top[r - 1]) for r in range(1, len(top)) if top[r] > top[r - 1]]


def pace(steps, begin, end):
    return sum(more for r, more, _ in steps if begin <= r < end) / max(1, end - begin)


def levels(l, rounds, schema, own):
    late, out = math.ceil(2 * rounds / 3), []
    for m, level in zip(schema.raw["meters"], zip(*l.get("meters", ())[:rounds])):
        steps = rises(level) if m.get("max") else []
        if not steps:
            continue
        higher, now = {r for r, *_ in steps}, pace(steps, late, rounds)
        begin, end = (late, rounds) if now else (1, steps[-1][0] + 1)
        more = {r: max(0, own[r] - own[r - 1]) for r in range(begin, end)}
        out.append({"name": m["name"], "at": max(level), "max": m["max"], "pace": now, "last": steps[-1][0], "explains": sum(v for r, v in more.items() if r in higher) >= EXPLAINED_SHARE * max(1, sum(more.values()))})
    return sorted(out, key=lambda m: (-m["explains"], -m["at"] / m["max"]))


def course(own, full=0):
    n, steps = len(own), rises(own)
    late, unlikely = math.ceil(2 * n / 3), lambda r, more: more < LEAST_GROWTH * (n - 1 - r)
    last = [more for r, more, _ in steps if r >= late]
    begin = max(n // 3, full)
    early = pace(steps, begin, late) if begin < late else 0
    if last and 2 * max(last) < sum(last):
        now = sum(last) / (n - late)
        return {"own": now, "slower": early if 2 * now < early else 0}
    at, jump, before = max(((r, more, before) for r, more, before in steps if not unlikely(r, more)), key=lambda s: (s[1], s[0]), default=(0, 0, 0))
    if not jump:
        return {"own": 0}
    jumps = [s for s in steps if s[0] <= at and s[1] >= JUMP_SHARE * jump]
    between = [(b[2] - a[2]) / (b[0] - a[0]) for a, b in itertools.pairwise(jumps)][-2:]
    beside = (sum(last) - max(last, default=0)) / (n - late)
    if between and between[-1]:
        return {"own": 0} if n - 1 - at > 2 * jump / between[-1] else {"own": between[-1], "slower": between[0] if 2 * between[-1] < between[0] else 0}
    if beside >= LEAST_GROWTH:
        return {"own": beside, "slower": early if 2 * beside < early else 0}
    return {"own": 0} if n >= LONG_ROUNDS and n >= 2 * (at + 1) and before < jump else {"own": 0, "open": jump / max(1, n - 1 - at), "jump": (at, jump)}


def look(l, rounds, schema, size=1):
    if not rounds or not l.get("made"):
        return {"heap_rounds": rounds}
    made, span = {name: numbers(l["made"][k], rounds, k) for name, k in MAKERS.items() if k in l["made"]}, max(1, size)
    own, late = made["heap_own"], math.ceil(2 * rounds / 3)
    meters, steps = levels(l, rounds, schema, own), rises(own)
    found = course(own, max((m["last"] + 1 for m in meters if m["explains"] and not m["pace"]), default=0))
    out = {"heap_rounds": rounds, **UNKNOWN, **{name: pace(rises(v), late, rounds) / size for name, v in made.items()}, "heap_own": found["own"] / size, "heap_slower": found.get("slower", 0) / size, "heap_open": found.get("open", 0) / size}
    at, jump, _ = max(steps, key=lambda s: s[1], default=(0, 0, 0))
    at, jump = found.get("jump") or ((at, jump) if 2 * jump >= sum(more for _, more, _ in steps) else (0, 0))
    if jump:
        later = [s for s in steps if s[1] >= JUMP_SHARE * jump][-1]
        out |= {"heap_jump": later[1], "heap_jump_round": span * (later[0] + 1)}
    if out["heap_own"] >= LEAST_GROWTH and (rising := [(m, dict(zip(METER_FIELDS, (m["at"], m["max"], m["pace"] / size, span * rounds)))) for m in meters if m["pace"]]):
        far = [x for x in rising if FILLED_FACTOR * until_full(x[1]) > MOST_ROUNDS]
        level, fields = far[0] if far else max(rising, key=lambda x: until_full(x[1]))
        out |= fields | ({"heap_beside": level["name"]} if far else {"heap_filling": level["name"], "heap_slower": 0})
    if out["heap_own"] < LEAST_GROWTH and not out["heap_open"] and steps:
        out["heap_stops"] = span * (steps[-1][0] + 1)
    return {k: round(v, 3) if type(v) is float else v for k, v in out.items()}


def until_full(row):
    return row["heap_meter_rounds"] + math.ceil(max(0, row["heap_meter_max"] - row["heap_meter"]) / row["heap_meter_pace"])


def verdict(row):
    if "heap_own" not in row:
        return "unknown"
    if row.get("heap_open"):
        return "open"
    if row["heap_own"] < LEAST_GROWTH:
        return "ended"
    return "filling" if row.get("heap_filling") else "slowing" if row.get("heap_slower") else "rises" if row.get("heap_beside") else "grows"


def undecided(row):
    return verdict(row) in ("open", "filling", "slowing")


def goes_on(row):
    return verdict(row) in ("grows", "rises")


def surely(row):
    return goes_on(row) and bool(row.get("heap_one") and row.get("heap_other"))


def unseen(row):
    return row.get("heap_rise", 0) >= LEAST_GROWTH and not row.get("heap_done")


def still(row):
    return row.get("heap_rise", LEAST_GROWTH) < LEAST_GROWTH and "heap_rounds" not in row


def after(row, found, size=1):
    now = {k: v for k, v in found.items() if k != "heap_rounds"}
    if goes_on(found):
        now |= {"heap_one" if size == 1 else "heap_other": 1, **({"heap_still": row["heap_filling"]} if row.get("heap_filling") else {})}
    if verdict(found) == "ended" and row.get("heap_own", 0) >= LEAST_GROWTH:
        now["heap_until"] = row.get("heap_slower") or row["heap_own"]
    return now


def wanted_rounds(row):
    if still(row):
        return [MOST_ROUNDS, LONG_ROUNDS]
    until = {"filling": lambda: FILLED_FACTOR * until_full(row), "open": lambda: 1.1 * (row["heap_jump_round"] + row["heap_jump"] / LEAST_GROWTH)}.get(verdict(row), lambda: 0)
    return [*dict.fromkeys((min(MOST_ROUNDS, max(LONG_ROUNDS, math.ceil(until()))), LONG_ROUNDS))]


def peaks_told(found, sent):
    def place(p):
        return f", the call {p['at'] + 1:,} of step {p['step']}" if "step" in p and "at" in p else ""

    def price(p):
        if "rounds" in p:
            return f", within {p['rounds']:,} rounds of {p['a_round']:,} {sent} and {p['setup']:,} before them, {p['setup'] + p['rounds'] * p['a_round']:,} in all"
        return f", in a program of {p['sent']:,} {sent}"
    return [f"most heap at once in one call, {NOT_ONLY_ITS_OWN}"] * bool(found) + [f"  {p['call']:28} {p['bytes']:>15,} bytes" + (f" with {p['ins']:,} instructions" if "ins" in p else "") + place(p) + price(p) + (f", with the setting {', '.join(p['settings'])}" if p.get("settings") else "") for p in found]


def peak_of_loop(row, sent):
    return {"call": row["heap_peak_of"], "bytes": row["heap_peak"], "rounds": row["heap_peak_rounds"], "a_round": row[sent], "setup": row.get(f"setup_{sent}", 0)}


def loop_told(row, sent):
    what, out = verdict(row), f"  {row['call']:28} "
    own = f"{row['heap_own']:,.0f} bytes a round that the component made, for {row[sent]:,} {sent}"
    others = f"; {row.get('heap_returned', 0):,.0f} marked as the adapter's, {row.get('heap_outside', 0):,.0f} made outside the measured calls"
    seen = [f"{n:,}" for n in sorted({row[k] for k in ("heap_rounds", "heap_second", "heap_long") if row.get(k)})]
    seen = " and ".join([", ".join(seen[:-1]), seen[-1]] if seen[1:] else seen) + " rounds" + ", also at a quarter of the size" * bool(row.get("heap_quarter"))
    level = f"{row.get('heap_filling') or row.get('heap_beside')}, at {row['heap_meter']:,.0f} of {row['heap_meter_max']:,} after {row['heap_meter_rounds']:,.0f} rounds" if row.get("heap_filling") or row.get("heap_beside") else ""
    jumps = f", most of it in single jumps, the last one of {row['heap_jump']:,.0f} bytes after {row['heap_jump_round']:,} rounds" if row.get("heap_jump") else ""
    beside = f"; {level}, full only after about {until_full(row):,} rounds" if row.get("heap_beside") else ""
    if what == "open":
        return out + f"undecided: one jump of {row['heap_jump']:,.0f} bytes that the component made, after {row['heap_jump_round']:,} rounds, and nothing since, seen for {seen}: it is full, or a structure that doubles and then leaves at most {row['heap_open']:,.0f} bytes a round, for {row[sent]:,} {sent}" + others
    if what == "filling":
        return out + f"still filling {level}, full after about {until_full(row):,} at this pace: {own}{jumps}{others}"
    if what == "slowing":
        return out + f"undecided: left {row['heap_slower']:,.0f} bytes a round at first and still leaves {own}, seen for {seen}{jumps}{beside}{others}"
    still = f", at the end with {row['heap_still']} standing still" if row.get("heap_still") else ""
    word = f"rises with {row['heap_beside']}" if what == "rises" else "grows" if surely(row) else "grows so far"
    return out + f"{word} by {own}, seen for {seen}{still}{jumps}{beside}{others}"


def loops_told(rows, sent):
    known = {json.dumps(r["program"]["steps"]): r for r in rows if "heap_rise" in r}.values()
    some = [r for r in known if r["heap_rise"] >= LEAST_GROWTH or "heap_rounds" in r and (goes_on(r) or undecided(r))]
    short = [r for r in some if 0 < r.get("heap_rounds", 0) < ROUNDS and verdict(r) == "ended"]
    of = lambda *names: [r for r in some if "heap_rounds" in r and verdict(r) in names and r not in short]
    flat = [r for r in known if r["heap_rise"] < LEAST_GROWTH and "heap_rounds" not in r]
    out = ["what loops leave on the heap"] * bool(some or flat) + [loop_told(r, sent) for l in (of("grows", "rises"), of("slowing"), of("filling"), of("open")) for r in sorted(l, key=lambda r: -max(r["heap_own"], r.get("heap_open", 0)))]
    out += [f"  {r['call']:28} " + (f"stops at {r['heap_stops']:,} rounds" if r["heap_own"] * 2 < 1 else f"slows down to {r['heap_own']:,.0f}") + f", before that {r['heap_until']:,.0f} bytes a round that the component made, for {r[sent]:,} {sent}" for r in sorted((r for r in of("ended") if "heap_until" in r), key=lambda r: -r["heap_until"])]
    rest = sorted((r for r in of("ended") if "heap_until" not in r), key=lambda r: -r.get("heap_outside", 0))
    out += [f"  {r['call']:28} stays: {r['heap_own']:,.0f} bytes a round that the component made and {r['heap_outside']:,.0f} made outside the measured calls, for {r[sent]:,} {sent}; the adapter's own or kept by the component, that isn't told apart; {r['heap_rounds']:,} rounds" for r in rest if r.get("heap_outside", 0) >= LEAST_GROWTH]
    told = ((sum("heap_rounds" not in r for r in some), "not looked at yet, whether the component keeps something isn't known"),
            (sum(r.get("heap_outside", 0) < LEAST_GROWTH for r in rest), f"ran again and kept less than {LEAST_GROWTH} bytes a round at the end, of what the component made or what was made outside the measured calls"),
            (len(short), f"ran again for fewer than {ROUNDS} rounds and kept less than {LEAST_GROWTH} bytes a round in these, which decides nothing"),
            (sum(r["heap_rounds"] > 0 for r in of("unknown")), "where the worker doesn't say who made what stays"),
            (sum(not r["heap_rounds"] for r in of("unknown")), "that could not run again, or whose answer could not be read"),
            (len(flat), f"whose heap did not rise, but that were run for at most {max((r['heap_rise_rounds'] for r in flat), default=0):,} rounds: what gets larger only now and then, as a list that doubles, may not have shown"))
    return out + [f"  {n:,} {'loop' if n == 1 else 'loops'} {text}" for n, text in told if n]
