from __future__ import annotations

import collections
import json

from engine import COST_FIELDS, MICROSECONDS_PER_SECOND, caller, most_expensive
from steps import clock_int_args, count, flat, nodes, wrapped_leaves

SMALL_WAITS, WAITING_SHARE = 64, 0.1
WAITING_FIELDS = [*COST_FIELDS, "loop", "pass", "waited"]


def in_small_steps(schema, steps):
    clock, steps = {n: a for n, a in clock_int_args(schema).items() if a}, flat(steps)

    def amounts(z):
        if z.get("c") not in clock:
            return {}
        spec = {a["name"]: a for a in schema.calls[z["c"]]["args"]}
        return {name: z["a"].get(name, spec[name]["lo"]) for name in clock[z["c"]]}

    def long(z):
        return bool(l := amounts(z).values()) and all(isinstance(v, int) for v in l) and max(l) > 1

    waits = [(count(l), max(amounts(z).values())) for s in steps for l in wrapped_leaves(s) for z in nodes(l) if long(z)]
    times = sum(n for n, _ in waits)
    parts = SMALL_WAITS // max(1, times)
    if not times or parts < 2:
        return None

    def split(z):
        most = min(parts, max(amounts(z).values()))
        first, each = ({**z["a"], **{k: f(v, most) for k, v in amounts(z).items()}} for f in (int.__mod__, int.__floordiv__))
        return {"c": z["c"], "a": first}, {"c": z["c"], "a": each, "n": most}

    def inside(s):
        if "s" in s:
            return {**s, "s": [inside(z) for z in s["s"]]}
        if not long(s):
            return s
        first, each = split(s)
        return {"n": s.get("n", 1), "s": [first, {**each, "pass": True}]}

    at = [i for i, s in enumerate(steps) if any(long(z) for z in nodes(s))]
    if times == 1 and long(steps[at[0]]):
        first, each = split(steps[at[0]])
        reach = [*steps[:at[0]], first, {**each, "n": 1}]
        loop = {"from": len(reach) - 1, "to": len(reach) - 1, "rounds": each["n"]}
    else:
        reach, loop = [inside(s) for s in steps[:at[-1] + 1]], {"from": at[0], "to": at[-1], "rounds": 1}
    return {"steps": reach, "loop": {**loop, "pass": 0}}, steps[at[-1] + 1:], sum(n * min(parts, most) for n, most in waits)


def slower_by_steps(engine, rows, money):
    wanted, reached, end, first = collections.defaultdict(list), {}, engine.spent + money, len(engine.setting)
    for i, (target, program, cap) in enumerate(rows):
        if way := in_small_steps(engine.schema, program["steps"]):
            reach, tail, turns = way
            reached[k := json.dumps(reach)] = reach, turns
            wanted[k].append((i, target, json.dumps(tail), cap))

    caps, left = {k: max(cap for *_, cap in l) for k, l in wanted.items()}, money
    chosen = [k for k, cap in caps.items() if cap <= left and (left := left - cap) >= 0]

    def ask(k):
        (reach, turns), tails = reached[k], {}
        for _, _, tail, cap in wanted[k]:
            tails[tail] = max(cap, tails.get(tail, 0))
        loop = {**reach["loop"], "from": reach["loop"]["from"] + first, "to": reach["loop"]["to"] + first}
        a = engine.ask({"steps": reach["steps"], "loop": loop, "digest": "none", "only": WAITING_FIELDS, "tries": [{"steps": json.loads(tail), "digest": "none", "only": COST_FIELDS, "max_ins": int(cap)} for tail, cap in tails.items()]}, caps[k], end / engine.budget)
        found = dict(zip(tails, a.get("tries", ()) if a else ()))
        return [(i, told(target, a or {}, found.get(tail, {}), turns)) for i, target, tail, _ in wanted[k]]

    return {i: x for l in engine.map(ask, chosen) for i, x in l if x}, sum(map(len, wanted.values()))


def told(target, reach, tail, turns):
    if reach.get("stopped") or tail.get("stopped"):
        return {"steps": turns, "stopped": True}
    if not reach.get("ok") or not tail.get("ok") or reach.get("odd") or tail.get("odd") or not sum(reach["loop"]["waited"]):
        return None

    def cost(a):
        calls = most_expensive(a)
        return calls.get(target) or max((c for t, c in calls.items() if caller(t) == caller(target)), key=lambda c: c["max"], default={"max": 0})

    c, loop = max(cost(reach), cost(tail), key=lambda c: c["max"]), reach["loop"]
    ins, time = sorted((c["max"], c.get("other", (c["max"],))[0]))
    return {"steps": turns, "step_s": sum(loop["waited"]) / turns / MICROSECONDS_PER_SECOND, "claim": ins, "estimate": time, "between": sum(loop["pass"]), **({"most_between": max(loop["pass"])} if len(loop["pass"]) > 1 else {})}


def shown(x):
    if x.get("stopped"):
        return f"the wait in {x['steps']} small steps: not finished, the component does too much by itself in between"
    most = f", at most {x['most_between']:,} in one step" if "most_between" in x else ""
    return f"the wait in {x['steps']} steps of {x['step_s']:,.3g} s: {x['claim']:,}; the component by itself in between {x['between']:,}{most}"
