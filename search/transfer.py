from __future__ import annotations

import collections
import itertools
import json
import math
from pathlib import Path

from engine import TRY_SLACK, Schema, bounds, count, finished, is_object, most_expensive, whole
from fill import FULLER_FACTOR, ROW_ORDER, probes

CARRY_SHARE, CARRIED_STATE_SHARE, CARRIED_STATES_KEPT = 0.1, 0.04, 2
CARRIED_COST_FACTOR, LEAST_COMPARED_COST = 1.5, 1e7
CARRIED_COPY_DIVISOR, LEVEL_LOSS_FACTOR = 32, 4
TOP_NUMBER_SHARE, LEAST_LEVEL_SHARE = 0.9, 0.1


def fits(a, b):
    return (a["name"], a["kind"], a.get("of")) == (b["name"], b["kind"], b.get("of"))


def meant(call, outer):
    found = []
    for n, c in outer.calls.items():
        without = [a for a in call["args"] if not any(fits(a, b) for b in c["args"])]
        same = any(fits(a, c["args"][0]) for a in call["args"]) if n in outer.build else set(call["trigger"]) & set(c["trigger"])
        if not c.get("auto") and n not in outer.outside and same and all(a["kind"] in ("choice", "list") for a in without) and any(a["kind"] != "choice" for a in call["args"] if a not in without):
            found.append((sum(a["kind"] == "list" for a in without), len(without), len(c["args"]) - len(call["args"]) + len(without), n))
    return min(found)[-1] if found else None


def pairs(inner, outer):
    return {n: m for n, c in inner.calls.items() if not c.get("auto") and n not in inner.outside and (m := meant(c, outer))}


def sender(outer, call):
    made = outer.calls[call]["args"][0]
    takes = [(len(c["args"]), n) for n, c in outer.calls.items() if not c.get("auto") and n not in outer.build and n not in outer.outside and any(fits(made, a) for a in c["args"])]
    return min(takes)[1] if call in outer.build and takes else None


def held(a, v):
    lo, hi = bounds(a)
    return min(hi, max(lo, v)) if isinstance(v, int) and a["kind"] in ("int", "choice") else v


def carried(steps, ways, outer):
    out = []
    for s in steps:
        if "s" in s:
            body = carried(s["s"], ways, outer)
            out += [{**s, "s": body}] if body else []
        elif s["c"] in ways:
            args = {a["name"]: a for a in outer.calls[ways[s["c"]]]["args"]}
            step = {**s, "c": ways[s["c"]], "a": {n: held(args[n], v) for n, v in s["a"].items() if n in args}}
            then, made = sender(outer, step["c"]), next(iter(args))
            step.pop("n", None) if then else None
            out.append({"n": s.get("n", 1), "s": [step, {"c": then, "a": {made: step["a"].get(made, 0)}}]} if then else step)
    return out


def before(steps):
    return steps[:-1] if steps and "c" in steps[-1] and steps[-1].get("n", 1) == 1 else steps


def ends(schema, steps, loops=()):
    for s in steps:
        around = (*loops, s.get("n", 1))
        if "s" in s:
            yield from ends(schema, s["s"], around)
            continue
        for a in schema.calls[s["c"]]["args"]:
            v = s["a"].get(a["name"])
            if is_object(a) and v not in (None, []):
                if isinstance(v, list):
                    yield a["of"], max(v), 1
                    continue
                v = v if isinstance(v, dict) else {"b": v}
                steps_by = v.get("k", [])
                last = sum(max(0, k * (n - 1)) for k, n in zip(steps_by, around)) + max(0, v.get("e", 0) * (v.get("n", 1) - 1))
                wide = steps_by[0] if len(steps_by) > 1 and steps_by[0] >= math.prod(around[1:]) > 1 else 1
                yield a["of"], v.get("b", 0) + (min(last, v["m"] - 1) if v.get("m") else last), wide


def sizes(schema, steps):
    top, groups = collections.Counter(), collections.defaultdict(collections.Counter)
    for k, last, wide in ends(schema, steps):
        top[k] = max(top[k], last + 1)
        groups[k][wide] += 1
    return {k: (n, max((w for w in groups[k] if w > 1), default=1)) for k, n in top.items()}


class Carried:
    phases, corners = (), [(1, 1)]

    def __init__(self, schema, body, cost):
        self.body, self.cost, self.twin, self.levels = body, cost, self, {}
        self.sizes = sizes(schema, body)

    def steps(self, n, order=ROW_ORDER):
        return [], self.body

    def holds(self, n):
        return self.sizes

    def known(self, n):
        return self.cost

    def adder(self, n):
        return []


def found(files):
    for f in files:
        if Path(f).suffix == ".jsonl":
            yield Path(f).stem, [(max(d["costs"].values()), d["program"], {}) for d in map(json.loads, Path(f).read_text().splitlines())]
        else:
            d = json.loads(Path(f).read_text())
            yield d["component"], [(r["claim"], r["program"], (r.get("measured") or {}).get("state") or {}) for r in d["results"]]


def kinds(levels):
    some = sorted(m for m, v in levels.items() if v)
    return {**{(m,): levels[m] for m in some}, **{(m, o): levels[m] * levels[o] for m, o in itertools.combinations(some, 2)}}


def highest(all_levels):
    top = collections.Counter()
    for levels in all_levels:
        top |= collections.Counter(kinds(levels))
    return top


def wanted(rows, own):
    out, have, top = [], collections.Counter(own), highest(r[3] for r in rows if r[3])
    for _, spent, steps, meters in sorted((r for r in rows if r[3]), key=lambda r: (-r[0], r[1])):
        levels = kinds(meters)
        if any(v > FULLER_FACTOR * have[k] and v >= LEAST_LEVEL_SHARE * top[k] for k, v in levels.items()):
            out.append((spent, steps, meters))
            have |= collections.Counter(levels)
    return out + [(None, steps, {}) for _, _, steps, meters in sorted(rows, key=lambda r: sum(map(count, r[2]))) if not meters]


def tries(schema, held, expensive=()):
    out, waits = list(expensive), [{"c": n, "a": {a["name"]: a["hi"] for a in c["args"]}} for n, c in schema.calls.items() if "clock" in c["trigger"] and c["args"] and all(a["kind"] == "int" for a in c["args"])]
    for z in probes(schema, True):
        made, then = schema.calls[z["c"]]["args"][0], sender(schema, z["c"])
        new = {made["name"]: held.get(made["of"], (0, 1))[0]}
        out += [[{"c": z["c"], "a": {**z["a"], **new}}, {"c": then, "a": new}]] if then else []
    for z in probes(schema):
        if z["c"] in schema.outside:
            continue
        ids = [a for a in schema.calls[z["c"]]["args"] if a["kind"] == "id"]
        for new in (True, False) if ids else (False,):
            at = {a["name"]: held.get(a["of"], (0, 1))[0] * new + j for j, a in enumerate(ids)}
            step = {"c": z["c"], "a": {**z["a"], **at}}
            out += [[step], *([w, step] for w in waits if new and z["c"] not in [w["c"] for w in waits])]
    return [finished(schema, z) for z in out]


def smaller(steps):
    out, few = [], lambda x: {**x, "n": x["n"] // CARRIED_COPY_DIVISOR} if x.get("n", 1) >= 8 * CARRIED_COPY_DIVISOR else x
    for s in steps:
        if "s" in s:
            out.append(few(s) if few(s) is not s else {**s, "s": smaller(s["s"])})
        else:
            out.append(few({**s, "a": {a: few(v) if isinstance(v, dict) else v[:max(1, len(v) // CARRIED_COPY_DIVISOR)] if isinstance(v, list) and len(v) >= 8 * CARRIED_COPY_DIVISOR else v for a, v in s["a"].items()}}))
    return out


def fills_up(e, steps, meters, cap):
    a = whole(e.ask({"steps": smaller(steps), "digest": "none"}, cap))
    if not a:
        return False, cap
    want = {m: v / CARRIED_COPY_DIVISOR for m, v in meters.items() if v >= 8 * CARRIED_COPY_DIVISOR and m in a["meters"]}
    return sum(max(s["meters"][m] for s in a["steps"]) >= v / LEVEL_LOSS_FACTOR for m, v in want.items()) >= len(want) / 2, a["spent"]


def states(e, files, fills, aside={}):
    out, left, rows, cost_factor, gains, expensive = [], CARRY_SHARE * e.budget, [], CARRIED_COST_FACTOR, [], collections.defaultdict(list)
    for component, programs in found(files):
        inner = Schema(json.loads((e.folder.parent / component / "schema.json").read_text()))
        ways = pairs(inner, e.schema)
        for claim, p, state in programs:
            steps = carried(p["steps"][:state["steps"]] if state else before(p["steps"]), ways, e.schema) if "loop" not in p else []
            last = carried(p["steps"][state["steps"]:][:1], ways, e.schema) if steps and state else []
            if last and last not in expensive[json.dumps(steps)]:
                expensive[json.dumps(steps)].append(last)
            if steps and steps not in [r[2] for r in rows] and all(n < TOP_NUMBER_SHARE * e.schema.top[k] for k, (n, _) in sizes(e.schema, steps).items()):
                rows.append((claim, state.get("spent"), steps, state.get("meters")))
    own = highest([getattr(f, "seen", None) or {m: v * e.schema.maxima[m] for m, v in getattr(f, "levels", {}).items()} for f in fills])
    for spent, steps, meters in wanted(rows, own):
        cap = min(left, 2 * CARRIED_STATE_SHARE * e.budget)
        if spent and cost_factor * spent > cap or cap < e.budget / 1000:
            continue
        if meters and cost_factor * spent > CARRIED_COPY_DIVISOR * 1e8:
            good, paid = fills_up(e, steps, meters, int(cost_factor * spent / CARRIED_COPY_DIVISOR * 4))
            left -= paid
            if not good:
                e.log(f"carried: a small copy does not fill, spent {paid:.3g}")
                continue
        f, old = Carried(e.schema, steps, math.inf), {t: cost for cost, t in sorted((l[0].cost, t) for best in (e.best, aside) for (t, odd), l in best.items() if l and not odd)}
        jobs = tries(e.schema, f.sizes, expensive[json.dumps(steps)])
        each = int((cost_factor * spent if spent else cap / 4) / len(jobs) + TRY_SLACK)
        a = whole(e.ask({"steps": steps, "digest": "none", "tries": [{"steps": z, "digest": "none", "max_ins": each} for z in jobs]}, cap, state=((len(fills) + len(out), 0, True), ROW_ORDER)))
        left -= a["spent"] if a else cap
        best = max(((c["max"] / max(LEAST_COMPARED_COST, old.get(t, 0)), t, c["max"]) for b in a["tries"] if b.get("ok") and not b.get("odd", 0) > a.get("odd", 0) for t, c in most_expensive(b).items()), default=(0, "", 0)) if a else (0, "", 0)
        if a:
            f.cost, cost_factor = a["setup"], max(cost_factor, a["setup"] / spent) if spent else cost_factor
        gains.append((best[0], len(fills) + len(out)))
        out.append(f)
        e.log(f"carried: {f.cost:.3g} and {len(jobs)} tries for {a['spent'] - f.cost if a else 0:.3g}; {best[1]} {best[2]:.3g}, {best[0]:.3g} times as expensive; " + ", ".join(f"{m} {v:,}" for m, v in (a["meters"] if a else {}).items() if v))
    return out, [i for gain, i in sorted(gains, reverse=True)[:CARRIED_STATES_KEPT] if gain > FULLER_FACTOR]
