from __future__ import annotations

import itertools
import json
import math
import statistics
import sys

from engine import CLEARLY_MORE

PEAK_FIELDS = {"bytes": "top_peak", "step": "top_step", "at": "top_at", "ins": "top_ins"}
MAKERS = {"heap_own": "component", "heap_returned": "returned", "heap_outside": "outside"}
LOOK_FIELDS = ["loop", "ins", "sent", "held", "made", "meters", *MAKERS.values()]
METER_FIELDS = "heap_meter", "heap_meter_max", "heap_meter_pace", "heap_meter_rounds"
UNKNOWN = {"heap_slower": 0, "heap_open": 0, "heap_stops": 0, "heap_overdue": 0, "heap_due": 0, "heap_wanted": 0, "heap_steady": 0, "heap_jump": 0, "heap_jump_round": 0, "heap_filling": "", "heap_beside": "", "heap_short_of": 0, "heap_short_of_ins": 0}
RESULTS = *MAKERS, *METER_FIELDS, *UNKNOWN, "heap_rounds", "heap_second", "heap_quarter", "heap_long", "heap_one", "heap_other", "heap_until", "heap_still", "heap_lacks_time", "heap_by_round", "heap_done"
COLUMNS = {"peaks", "heap_rise", "heap_rise_rounds", "heap_rise_last", "heap_rise_end", "heap_rise_due", "heap_peak", "heap_peak_of", "heap_peak_rounds", *RESULTS}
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
# a run is that much longer than what a level needs to get full, so that its last half comes after that
FILLED_FACTOR = 2.1
# what the rule was tried on kept at least so many bytes a round
LEAST_GROWTH = 100
# what is a quarter to four times as large is the same kind of jump: lists take half as much again, twice or four times as much
JUMP_SHARE = 0.25
# a judgement: a round that leaves so many times as much as the middle one is a jump
FAR = 8
# a judgement: so many rounds of the last half have to leave something for a steady rise, fewer are jumps
REGULAR = 8
# a judgement: a store that random keys fill leaves less in every quarter of a run, a leak hardly ever loses so much twice running
FALLING = 0.85
STATES = "ended", "open", "overdue", "on"
# a jump comes a little later than the ones before it tell where the rounds aren't all alike; 600 made-up lists that double or take half as much again never waited longer
DUE_SLACK = 1.1
FULL_SHARE = 0.99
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


def told(f):
    try:
        return f()
    except UNREADABLE as x:
        return [f"what is known about the heap can't be told: {type(x).__name__} {x}"]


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
        each = [held[0], *(a + (b - a) * (k + 1) / (after - r) for (a, b), (r, after) in zip(itertools.pairwise(held), itertools.pairwise(looks)) for k in range(after - r))]
        nearly = min(each) + FULL_SHARE * (max(each) - min(each))
        end = sum(x["own"] for x in course(each).values() if x["is"] == "on")
        in_steps = course([v for v, r, after in zip(held, looks, [*looks[1:], looks[-1] + 1]) for _ in range(after - r)]).get("jumps", {})
        out = {"heap_rise": round(max(v - low for v, low in zip(held, itertools.accumulate(held, min))) / max(1, looks[-1] - looks[0]), 1), "heap_rise_rounds": rounds, "heap_rise_last": looks[0] + 1 + next(r for r, v in enumerate(each) if v >= nearly), "heap_rise_end": round(end, 1), "heap_rise_due": in_steps["due"] if in_steps.get("is") == "on" else 0}
    high = max(peaks(a.get("calls", {}), schema, since).items(), key=lambda t: t[1]["bytes"], default=None)
    return {**out, **({"heap_peak": high[1]["bytes"], "heap_peak_of": high[0], "heap_peak_rounds": rounds} if high else {})}


def rises(values):
    top = [*itertools.accumulate(values, max)]
    return [(r, top[r] - top[r - 1], top[r - 1]) for r in range(1, len(top)) if top[r] > top[r - 1]]


def pace(steps, begin, end):
    return sum(more for r, more, _ in steps if begin <= r < end) / max(1, end - begin)


def state(last, wait, rounds):
    idle, due = rounds - 1 - last, last + 1 + math.ceil(DUE_SLACK * wait)
    return {"due": due, "last": last, "is": "ended" if idle > 2 * DUE_SLACK * wait and rounds >= min(LONG_ROUNDS, 2 * (last + 1)) else "overdue" if rounds > due else "on"}


def steadily(steps, n):
    late = [r for r, *_ in steps if r >= n // 2]
    if len(late) < REGULAR:
        return None
    half, before = pace(steps, n // 2, n), pace(steps, n // 2, 3 * n // 4)
    now, is_now = pace(steps, 3 * n // 4, n), state(late[-1], max(b - a for a, b in itertools.pairwise(late)), n)
    if is_now["is"] == "ended":
        longest = state(late[-1], max(b[0] - a[0] for a, b in itertools.pairwise(steps)), n)
        is_now = longest if longest["is"] == "ended" else {**longest, "is": "overdue"}
    if is_now["is"] != "on":
        return {"own": pace(steps, n // 2, late[-1] + 1), "slower": 0, **is_now}
    falls = now <= FALLING * before <= FALLING ** 2 * pace(steps, n // 4, n // 2)
    return {"own": min(now, half), "slower": before if 2 * now < before or falls else 0, **is_now}


def in_jumps(steps, n):
    out, alike = [], lambda a, b: JUMP_SHARE * b <= a <= b / JUMP_SHARE
    for i, (at, jump, _) in enumerate(steps):
        if any(alike(steps[j][1], jump) for j in range(i + 1, len(steps))):
            continue
        some = [(r, more) for r, more, _ in steps[:i + 1] if alike(more, jump)]
        if len(some) == 1:
            most = jump / max(1, n - 1 - at)
            out += [{"is": "open", "own": most, "slower": 0, "last": at, "jump": jump}] if most >= LEAST_GROWTH else []
            continue
        gaps = [b[0] - a[0] for a, b in itertools.pairwise(some)]
        first = max((i for i, (r, _) in enumerate(some[:-1]) if r < n // 2), default=0)
        mean, now = sum(more for _, more in some[first:-1]) / (at - some[first][0]), some[-2][1] / gaps[-1]
        wait, longer = max(jump / mean, *gaps), max(1, jump / some[-2][1])
        out.append({"own": now if 2 * now < mean else mean, "slower": mean if 2 * now < mean else 0, "jump": jump, "wait": wait, "longer": longer, **state(at, wait, n)})
    return max((x for x in out if x["own"] >= LEAST_GROWTH), key=lambda x: (STATES.index(x["is"]), x["own"]), default=None)


def course(own):
    parts, half = parts_of(own), max(1, len(own) // 2)
    peak = own.index(max(own[:half]))
    low = own.index(min(own[peak:half]), peak)
    if low > peak and not any(x["is"] == "on" for x in parts.values()):
        steady = parts_of(own[low:]).get("steady", {})
        if steady.get("is") == "on":
            return {"steady": {**steady, "last": steady["last"] + low, "due": steady["due"] + low}}
    return parts


def parts_of(own):
    n, steps = len(own), rises(own)
    middle = statistics.median(more for _, more, _ in steps) if steps else 0
    steady = steadily([s for s in steps if s[1] <= FAR * middle], n)
    jumps = in_jumps([s for s in steps if s[1] > FAR * middle] if steady else steps, n)
    parts = {k: x for k, x in (("steady", steady), ("jumps", jumps)) if x and x["own"] >= LEAST_GROWTH}
    on, third = {k: x for k, x in parts.items() if x["is"] == "on"}, max(1, n // 3)
    stays = min(own[-third:]) - min(own[:third])
    if on and 2 * stays < sum(x["own"] for x in on.values()) * (n - third):
        return {} if n >= LONG_ROUNDS else {k: {**x, "is": "overdue"} for k, x in on.items()}
    return on or parts


def next_due_after(rounds, x):
    then, step = x["last"] + 1 + x["wait"], x["wait"]
    while then < rounds:
        step *= x["longer"]
        then += step
    return math.ceil(then + (DUE_SLACK - 1) * step) + 1


def real_size(l, sent, size):
    return statistics.fmean(l["sent"]) / sent if size < 1 and sent and any(l.get("sent") or ()) else size


def look(l, rounds, schema, size=1):
    if not rounds or not l.get("made"):
        return {"heap_rounds": rounds}
    made, span = {name: numbers(l["made"][k], rounds, k) for name, k in MAKERS.items() if k in l["made"]}, max(1, size)
    parts = course(made["heap_own"])
    on, jumps = {k: x for k, x in parts.items() if x["is"] == "on"}, parts.get("jumps", {})
    out = {"heap_rounds": rounds, **UNKNOWN, **{name: pace(rises(v), math.ceil(2 * rounds / 3), rounds) / size for name, v in made.items()}, "heap_own": sum(x["own"] for x in on.values()) / size}
    if on:
        out |= {"heap_steady": on.get("steady", {"own": 0})["own"] / size, "heap_slower": sum(x["slower"] or x["own"] for x in on.values()) / size if all(x["slower"] for x in on.values()) else 0}
    elif parts:
        x = max(parts.values(), key=lambda x: (STATES.index(x["is"]), x["last"]))
        out |= {"heap_stops": span * (x["last"] + 1)} if x["is"] == "ended" else {"heap_open": x["own"] / size} if x["is"] == "open" else {"heap_own": x["own"] / size, "heap_overdue": span * (x["last"] + 1), "heap_due": span * min(x["due"], rounds)}
    if jumps and jumps["is"] != "ended":
        out |= {"heap_jump": jumps["jump"], "heap_jump_round": span * (jumps["last"] + 1)}
        if jumps["is"] == "on" and jumps["wait"] >= 2:
            out |= {"heap_due": span * jumps["due"], "heap_wanted": span * next_due_after(LONG_ROUNDS / span, jumps)}
    if on and (rising := [(m["name"], dict(zip(METER_FIELDS, (max(level), m["max"], now / size, span * rounds)))) for m, level in zip(schema.raw["meters"], zip(*l.get("meters", ())[:rounds])) if m.get("max") and (now := pace(rises(level), math.ceil(2 * rounds / 3), rounds))]):
        near = [x for x in rising if FILLED_FACTOR * until_full(x[1]) <= MOST_ROUNDS]
        name, fields = max(near or rising, key=lambda x: until_full(x[1]) if near else x[1]["heap_meter"] / x[1]["heap_meter_max"])
        out |= fields | ({"heap_filling": name, "heap_slower": 0} if near else {"heap_beside": name})
    return {k: round(v, 3) if type(v) is float else v for k, v in out.items()} | ({"size": size} if size != 1 else {})


def until_full(row):
    return row["heap_meter_rounds"] + math.ceil(max(0, row["heap_meter_max"] - row["heap_meter"]) / row["heap_meter_pace"])


def rounds_seen(row):
    return max(row.get(k, 0) for k in ("heap_rounds", "heap_second", "heap_long"))


def verdict(row):
    seen = rounds_seen(row)
    if "heap_own" not in row:
        return "unknown"
    if row.get("heap_open"):
        return "open"
    if row["heap_own"] < LEAST_GROWTH:
        explained = seen >= 2 * row.get("heap_rise_rounds", 0) or 2 * (row.get("heap_outside", 0) + row.get("heap_returned", 0)) >= row.get("heap_rise_end", 0)
        return "ended" if explained else "unclear"
    if row.get("heap_overdue"):
        return "overdue"
    if seen < row.get("heap_rise_rounds", 0) and 2 * row.get("heap_rise_end", math.inf) < row["heap_own"]:
        return "short"
    if row.get("heap_due") and row.get("heap_steady", 0) < LEAST_GROWTH and max(seen, row.get("heap_rise_rounds", 0) * (row.get("heap_rise_end", 0) >= LEAST_GROWTH)) < ROUNDS:
        return "early"
    return "filling" if row.get("heap_filling") else "slowing" if row.get("heap_slower") else "rises" if row.get("heap_beside") else "grows"


def undecided(row):
    return verdict(row) in ("open", "overdue", "short", "unclear", "early", "filling", "slowing")


def goes_on(row):
    return verdict(row) in ("grows", "rises")


def at_two_sizes(row):
    return goes_on(row) and bool(row.get("heap_one") and row.get("heap_other"))


def surely(row):
    return at_two_sizes(row) and (row.get("heap_steady", 0) >= LEAST_GROWTH or rounds_seen(row) >= LONG_ROUNDS)


def looks_on(row):
    return (goes_on(row) and bool(row.get("heap_one")) or undecided(row)) and ("heap_long" not in row or bool(row.get("heap_lacks_time")))


def first_rounds(row):
    return max(ROUNDS, row.get("heap_rise_rounds", 0))


def unseen(row):
    return row.get("heap_rise", 0) >= LEAST_GROWTH and not row.get("heap_done")


def short(row):
    return {k: row[k] for k in ("heap_short_of", "heap_short_of_ins") if row.get(k)}


def fits(row, most, money):
    return most > CLEARLY_MORE * row.get("heap_short_of", 0) and money > CLEARLY_MORE * row.get("heap_short_of_ins", 0)


def still(row):
    return row.get("heap_rise", LEAST_GROWTH) < LEAST_GROWTH and "heap_rounds" not in row


def by_the_round(row, found):
    size, first, later = found.get("size", 1), row.get("heap_own", 0), found.get("heap_own", 0)
    if size == 1 or min(first, later) <= 0 or any(found.get(k) for k in ("heap_slower", "heap_overdue")) or abs(math.log(size * later / first)) >= abs(math.log(later / first)):
        return found
    return {**found, **{k: round(size * found[k], 3) for k in (*MAKERS, "heap_steady", "heap_slower", "heap_open", "heap_meter_pace") if k in found}, "heap_by_round": 1}


def after(row, found, size=1):
    found = by_the_round(row, found)
    now = {k: v for k, v in found.items() if k not in ("heap_rounds", "size")}
    if size < 1 and goes_on(found):
        return {"heap_other": 1, **{k: 1 for k in ("heap_by_round",) if k in found}}
    if goes_on(found):
        now |= {"heap_one" if size == 1 else "heap_other": 1, **({"heap_still": row["heap_filling"]} if row.get("heap_filling") else {})}
    if verdict(found) == "ended" and row.get("heap_own", 0) >= LEAST_GROWTH:
        now["heap_until"] = row.get("heap_slower") or row["heap_own"]
    return now


def wanted_rounds(row):
    if still(row):
        return [MOST_ROUNDS, LONG_ROUNDS]
    until = {"filling": lambda: FILLED_FACTOR * until_full(row), "open": lambda: 1.1 * (row["heap_jump_round"] + row["heap_jump"] / LEAST_GROWTH)}.get(verdict(row), lambda: row.get("heap_wanted", 0))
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


def seen_told(row):
    seen = [f"{n:,}" for n in sorted({row[k] for k in ("heap_rounds", "heap_second", "heap_long") if row.get(k)})]
    return " and ".join([", ".join(seen[:-1]), seen[-1]] if seen[1:] else seen) + " rounds" + ", also at a quarter of the size" * bool(row.get("heap_quarter")) + ", not longer for lack of time" * bool(row.get("heap_lacks_time"))


def loop_told(row, sent):
    what, out, made = verdict(row), f"  {row['call']:28} ", "made outside the measured calls" if row.get("part") == "outside" else "that the component made"
    own = f"{row['heap_own']:,.0f} bytes a round {made}, {'by the round, not by the call, ' * bool(row.get('heap_by_round'))}for {row[sent]:,} {sent}"
    others = f"; {row.get('heap_returned', 0):,.0f} marked as the adapter's, {row.get('heap_outside', 0):,.0f} made outside the measured calls" if row.get("part") != "outside" else ""
    seen = seen_told(row)
    level = f"{row.get('heap_filling') or row.get('heap_beside')}, at {row['heap_meter']:,.0f} of {row['heap_meter_max']:,} after {row['heap_meter_rounds']:,.0f} rounds" if row.get("heap_filling") or row.get("heap_beside") else ""
    jumps = f", in jumps, the last one of {row['heap_jump']:,.0f} bytes in round {row['heap_jump_round']:,}, the next due by round {row['heap_due']:,}" if row.get("heap_due") else f", most of it in one jump of {row['heap_jump']:,.0f} bytes in round {row['heap_jump_round']:,}" if row.get("heap_jump") else ""
    beside = f"; {level}, full only after about {until_full(row):,} rounds" if row.get("heap_beside") else ""
    if what == "open":
        return out + f"undecided: one jump of {row['heap_jump']:,.0f} bytes {made}, in round {row['heap_jump_round']:,}, and nothing since, seen for {seen}: it is full, or a structure that doubles and then leaves at most {row['heap_open']:,.0f} bytes a round, for {row[sent]:,} {sent}" + others
    parts = f" ({row['heap_steady']:,.0f} steadily, the rest in jumps)" if row.get("heap_due") and row.get("heap_steady") and what != "overdue" else ""
    if what == "overdue":
        return out + f"undecided: {'no jump' if row.get('heap_jump') else 'nothing'} since round {row['heap_overdue']:,}, {'one' if row.get('heap_jump') else 'more'} was due by round {row['heap_due']:,}, seen for {seen}; until then {own}{others}"
    if what == "short":
        return out + f"undecided: {own}, seen for {seen}, but " + (f"at the end of the {row['heap_rise_rounds']:,} rounds that confirmed the loop the heap rose by only {row['heap_rise_end']:,.0f} a round" if row["heap_rise_end"] >= LEAST_GROWTH else f"in the {row['heap_rise_rounds']:,} rounds that confirmed the loop the heap rose in jumps, the next due by round {row['heap_rise_due']:,}" if row.get("heap_rise_due", 0) > row["heap_rise_rounds"] else f"in the {row['heap_rise_rounds']:,} rounds that confirmed the loop the heap did not go on rising, nearly all of it was there by round {row['heap_rise_last']:,}") + others
    if what == "unclear":
        return out + f"undecided: in the {row['heap_rise_rounds']:,} rounds that confirmed the loop the heap went on rising by {row['heap_rise_end']:,.0f} bytes a round, for {row[sent]:,} {sent}, but seen for {seen} it left nothing more at the end{others}"
    if what == "early":
        return out + f"undecided: {own}, in jumps, the last one of {row['heap_jump']:,.0f} bytes in round {row['heap_jump_round']:,}, the next due by round {row['heap_due']:,}, and seen for only {seen}{others}"
    if what == "filling" and row["heap_meter"] >= row["heap_meter_max"]:
        return out + f"undecided: {row['heap_filling']} got to its greatest value of {row['heap_meter_max']:,} only at the end of {row['heap_meter_rounds']:,.0f} rounds, until then {own}{others}"
    if what == "filling":
        return out + f"still filling {level}, full after about {until_full(row):,} at this pace: {own}{jumps}{others}"
    if what == "slowing":
        return out + f"undecided: left {row['heap_slower']:,.0f} bytes a round at first and still leaves {own}, seen for {seen}{jumps}{beside}{others}"
    still = f", at the end with {row['heap_still']} standing still" if row.get("heap_still") else ""
    word = f"rises with {row['heap_beside']}" if what == "rises" else "grows" if surely(row) else "grows so far"
    return out + f"{word} by {own}{parts}, seen for {seen}{still}{jumps}{beside}{others}"


def loops_told(rows, sent):
    known = {json.dumps(r["program"]["steps"]): r for r in rows if "heap_rise" in r}.values()
    some = [r for r in known if r["heap_rise"] >= LEAST_GROWTH or "heap_rounds" in r and (goes_on(r) or undecided(r))]
    few = [r for r in some if 0 < r.get("heap_rounds", 0) < first_rounds(r) and verdict(r) == "ended"]
    of = lambda *names: [r for r in some if "heap_rounds" in r and verdict(r) in names and r not in few]
    flat = [r for r in known if r["heap_rise"] < LEAST_GROWTH and "heap_rounds" not in r]
    out = ["what loops leave on the heap"] * bool(some or flat) + [loop_told(r, sent) for l in (of("grows", "rises"), of("slowing"), of("filling"), of("overdue"), of("early"), of("short"), of("unclear"), of("open")) for r in sorted(l, key=lambda r: -max(r["heap_own"], r.get("heap_open", 0)))]
    out += [f"  {r['call']:28} " + (f"stops at {r['heap_stops']:,} rounds" if r.get("heap_stops") else f"leaves less than {LEAST_GROWTH} bytes a round in a longer look") + f", before that {r['heap_until']:,.0f} bytes a round that the component made, for {r[sent]:,} {sent}, seen for {seen_told(r)}" for r in sorted((r for r in of("ended") if "heap_until" in r), key=lambda r: -r["heap_until"])]
    rest = sorted((r for r in of("ended") if "heap_until" not in r), key=lambda r: -r.get("heap_outside", 0))
    out += [f"  {r['call']:28} stays: {r['heap_own']:,.0f} bytes a round that the component made and {r['heap_outside']:,.0f} made outside the measured calls, for {r[sent]:,} {sent}; the adapter's own or kept by the component, that isn't told apart; {r['heap_rounds']:,} rounds" for r in rest if r.get("heap_outside", 0) >= LEAST_GROWTH]
    told = ((sum("heap_rounds" not in r and not short(r) for r in some), "not looked at yet, whether the component keeps something isn't known"),
            (sum(bool(r.get("heap_short_of")) for r in known), f"not looked at, or not for longer: what stands in front of them, or one round, needs more heap than a job had, at most {max((r.get('heap_short_of', 0) for r in known), default=0):,} bytes"),
            (sum(bool(r.get("heap_short_of_ins")) for r in known), f"not looked at, or not for longer: what stands in front of them, or one round, needs more instructions than a look had, at most {max((r.get('heap_short_of_ins', 0) for r in known), default=0):,}"),
            (sum(r.get("heap_outside", 0) < LEAST_GROWTH for r in rest), f"ran again and kept less than {LEAST_GROWTH} bytes a round at the end, of what the component made or what was made outside the measured calls"),
            (len(few), f"ran again for fewer rounds than it takes ({ROUNDS}, or as many as confirmed them) and kept less than {LEAST_GROWTH} bytes a round in these, which decides nothing"),
            (sum(r["heap_rounds"] > 0 for r in of("unknown")), "where the worker doesn't say who made what stays"),
            (sum(not r["heap_rounds"] for r in of("unknown")), "that could not run again, or whose answer could not be read"),
            (len(flat), f"whose heap did not rise, but that were run for at most {max((r['heap_rise_rounds'] for r in flat), default=0):,} rounds: what gets larger only now and then, as a list that doubles, may not have shown"))
    return out + [f"  {n:,} {'loop' if n == 1 else 'loops'} {text}" for n, text in told if n]
