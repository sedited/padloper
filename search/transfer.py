from __future__ import annotations

import collections
import functools
import itertools
import json
import math
import multiprocessing
import re
import time
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

from engine import LARGE_STATE_CALLS, LARGEST_BATCH_DIVISOR, LARGEST_RUN_DIVISOR, MAKE_CAP, PART_SEPARATOR, TRY_SLACK, Schema, Shared, bounds, by_time, count, finished, in_turns, instructions, is_object, made, most_expensive, named, names, target_name, whole
from fill import FULLER_FACTOR, ROW_ORDER, probes

CARRY_SHARE, CARRY_ALONE_SHARE, CARRIED_STATE_SHARE, CARRIED_STATES_KEPT = 0.1, 0.3, 0.04, 2
CARRIED_COST_FACTOR, LEAST_COMPARED_COST = 1.5, 1e7
CARRIED_COPY_DIVISOR, LEVEL_LOSS_FACTOR = 32, 4
TOP_NUMBER_SHARE, LEAST_LEVEL_SHARE = 0.9, 0.1
MAKING_PROGRAMS, MAKING_ROUNDS, DENSEST_VALUES, SMALL_USE_COST, LARGE_USE_SHARES = 10, 2, 3, 1e9, (1, 0.9, 0.5, 0.2)
SAME_SUM_SHARE = 0.9
VALUE_STEP_FACTOR, FIRST_LOOK_SHARE = 4, 0.9
# measured: what a program that fills a state costs for each call and each object in its lists, the middle one of the known programs of two components
USUAL_OBJECT_COST = 2e5


def said(a):
    return a["name"].removesuffix("s")


def equal(a, b):
    return (a["name"], a["kind"], a.get("of")) == (b["name"], b["kind"], b.get("of"))


def fits(a, b):
    return equal(a, b) or (a["kind"], b["kind"]) == ("id", "list") and (said(a), a["of"]) == (said(b), b["of"])


def words(name):
    return [w.lower() for w in re.findall(r"[A-Z]*[a-z0-9]+|[A-Z]+", name)]


def told_apart(one, other):
    short, long = sorted((words(one), words(other)), key=lambda l: len("".join(l)))
    return len("".join(long)) - len("".join(short)) if "".join(long).startswith("".join(short)) or all(any(w.startswith(v) for w in long) for v in short) else math.inf


def meant(call, outer):
    found = []
    for n, c in outer.calls.items():
        if any(map(is_object, c["args"])) and not any(map(is_object, call["args"])):
            continue
        without, apart = [a for a in call["args"] if not any(fits(a, b) for b in c["args"])], told_apart(call["name"], n)
        same = any(fits(a, c["args"][0]) for a in call["args"]) if n in outer.build else set(call["trigger"]) & set(c["trigger"])
        shared = [a for a in call["args"] if a not in without and a["kind"] != "choice"]
        telling = apart < math.inf or any(not is_object(a) or said(a) != a["of"] for a in shared)
        if not c.get("auto") and n not in outer.outside and same and shared and telling and all(a["kind"] in ("choice", "list") for a in without):
            found.append((sum(a["kind"] == "list" for a in without), apart == math.inf, len(without), len(c["args"]) - len(call["args"]) + len(without), apart, n))
    return min(found)[-1] if found else None


def pairs(inner, outer):
    return {n: m for n, c in inner.calls.items() if not c.get("auto") and n not in inner.outside and (m := meant(c, outer))}


def shares_objects(inner, outer):
    return any(is_object(a) for n in pairs(inner, outer) for a in inner.calls[n]["args"])


def sender(outer, call):
    made = outer.calls[call]["args"][0]
    takes = [(len(c["args"]), n) for n, c in outer.calls.items() if not c.get("auto") and n not in outer.build and n not in outer.outside and any(equal(made, a) for a in c["args"])]
    return min(takes)[1] if call in outer.build and takes else None


def held(a, v):
    lo, hi = bounds(a)
    return min(hi, max(lo, v)) if isinstance(v, int) and a["kind"] in ("int", "choice") else v


def placed(args, name, v):
    a = args.get(name) or next((a for a in args.values() if a["kind"] == "list" and is_object(a) and said(a) == name.removesuffix("s")), None)
    if not a:
        return {}
    if a["kind"] == "list" and is_object(a) and not isinstance(v, list):
        v = {**v, "n": v.get("n", 1)} if isinstance(v, dict) else [v]
    return {a["name"]: held(a, v)}


def carried(steps, ways, outer):
    out = []
    for s in steps:
        if "s" in s:
            body = carried(s["s"], ways, outer)
            out += [{**s, "s": body}] if body else []
        elif s["c"] in ways:
            args = {a["name"]: a for a in outer.calls[ways[s["c"]]]["args"]}
            step = {**s, "c": ways[s["c"]], "a": {k: x for n, v in s["a"].items() for k, x in placed(args, n, v).items()}}
            then, made = sender(outer, step["c"]), next(iter(args))
            step.pop("n", None) if then else None
            out.append({"n": s.get("n", 1), "s": [step, {"c": then, "a": {made: step["a"].get(made, 0)}}]} if then else step)
    return out


def before(steps):
    ahead = steps[:-1] if steps and "c" in steps[-1] and steps[-1].get("n", 1) == 1 else steps
    large = [i for i, s in enumerate(ahead) if count(s) >= LARGE_STATE_CALLS]
    return ahead[:large[-1] + 1] if large else ahead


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


def remembered(lines):
    states, finds = [(json.dumps(d["program"]["steps"])[:-1] + ",", d) for d in lines if d["what"] == "state"], collections.defaultdict(list)
    states, alone = sorted(states, key=lambda t: -len(t[0])), []
    for d in lines:
        if d["what"] == "find":
            d, text = {**d, "cost": instructions(d)}, json.dumps(d["program"]["steps"])
            state = next((s for head, s in states if text.startswith(head)), None)
            finds[state["n"]].append(d) if state else alone.append((None, [d]))
    return sorted([*((s, finds[s["n"]]) for _, s in states), *alone], key=lambda t: -max((d["cost"] for d in t[1]), default=0))


def loops_in_turns(rows, value):
    return [(value(r), r["program"], {}) for r in in_turns(sorted(rows, key=lambda r: -value(r)), lambda r: r.get("list"))]


def found(files):
    for f in files:
        lines = [json.loads(line) for line in Path(f).read_text().splitlines()] if Path(f).suffix == ".jsonl" else []
        if any("what" in d for d in lines):
            rows = []
            for state, finds in remembered(lines):
                prior = {"steps": len(state["program"]["steps"]), "meters": state["meters"], "spent": state["spent"]} if state else {}
                rows += [(d["cost"], d["program"], prior) for d in finds] or [(0, state["program"], prior)]
            yield Path(f).stem, rows + loops_in_turns([d for d in lines if d["what"] in ("loop", "open")], lambda d: d["cost"])
        elif lines:
            yield Path(f).stem, [(max(d["costs"].values()), d["program"], {}) for d in lines]
        else:
            d = json.loads(Path(f).read_text())
            if isinstance(d, dict):
                yield d["component"], [(r["claim"], r["program"], (r.get("measured") or {}).get("state") or {}) for r in d["results"]]
            for component in dict.fromkeys(r["component"] for r in d) if isinstance(d, list) else ():
                yield component, loops_in_turns([r for r in d if r["component"] == component], lambda r: r.get(r.get("list"), 0))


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
    return out + [(None, steps, {}) for _, _, steps, meters in sorted(rows, key=lambda r: (-r[0], sum(map(count, r[2])))) if not meters]


def tries(schema, held, expensive=()):
    out, waits = list(expensive), [{"c": n, "a": {a["name"]: a["hi"] for a in c["args"]}} for n, c in schema.calls.items() if "clock" in c["trigger"] and c["args"] and all(a["kind"] == "int" for a in c["args"])]
    for z in probes(schema, True):
        made, then = schema.calls[z["c"]]["args"][0], sender(schema, z["c"])
        new = {made["name"]: held.get(made["of"], (0, 1))[0]}
        both = [{"c": z["c"], "a": {**z["a"], **new}}, {"c": then, "a": new}]
        out += [both, *([w, *both] for w in waits)] if then else []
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


def states(e, files, fills, aside={}, share=CARRY_SHARE):
    out, left, rows, cost_factor, each_call, gains, expensive, claims = [], share * e.budget, [], CARRIED_COST_FACTOR, 0, [], collections.defaultdict(list), collections.Counter()
    for component, programs in found(files):
        inner = Schema(json.loads((e.folder.parent / component / "schema.json").read_text()))
        ways = pairs(inner, e.schema)
        if not ways and component not in makers(e.schema):
            e.log(f"no call of {component} fits one here, nothing is carried over from it")
        for claim, p, state in programs:
            head = state["steps"] if state else len(before(p["steps"]))
            steps = carried(p["steps"][:head], ways, e.schema) if "loop" not in p else []
            last = carried(p["steps"][head:], ways, e.schema) if steps else []
            claims[json.dumps(steps)] = max(claims[json.dumps(steps)], claim)
            if last and last not in expensive[json.dumps(steps)]:
                expensive[json.dumps(steps)].append(last)
            if steps and steps not in [r[2] for r in rows] and all(n < TOP_NUMBER_SHARE * e.schema.top[k] for k, (n, _) in sizes(e.schema, steps).items()):
                rows.append((claim, state.get("spent"), steps, state.get("meters")))
    own = highest([getattr(f, "seen", None) or {m: v * e.schema.maxima[m] for m, v in getattr(f, "levels", {}).items()} for f in fills])
    for spent, steps, meters in wanted(rows, own):
        cap, calls = min(left, 2 * CARRIED_STATE_SHARE * e.budget), sum(map(count, steps))
        if (cost_factor * spent if spent else each_call * calls) > cap or cap < e.budget / 1000:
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
        a = whole(e.ask({"steps": steps, "digest": "none", "tries": [{"steps": z, "digest": "none", "max_ins": each} for z in jobs]}, cap, state=named(steps)))
        left -= a["spent"] if a else cap
        cut = in_turns([z for z, b in zip(jobs, a["tries"]) if b.get("stopped")] if a else [], lambda z: tuple(sorted(set().union(*map(names, z)))))
        each, money = CARRIED_COST_FACTOR * max(claims[json.dumps(steps)], each), min(left, CARRIED_STATE_SHARE * e.budget)
        while some := cut[:max(0, int(money / each))]:
            cut = cut[len(some):]
            again = [b for b in e.map(lambda z: whole(e.ask({"steps": steps, "digest": "none", "tries": [{"steps": z, "digest": "none", "max_ins": int(each)}]}, each, state=named(steps))), some) if b]
            paid = sum(b["spent"] for b in again)
            if not paid:
                break
            left, money, a = left - paid, money - paid, {**a, "spent": a["spent"] + paid, "tries": [*a["tries"], *(t for b in again for t in b["tries"])]}
        best = max(((c["max"] / max(LEAST_COMPARED_COST, old.get(t, 0)), t, c["max"]) for b in a["tries"] if b.get("ok") and not b.get("odd", 0) > a.get("odd", 0) for t, c in most_expensive(b).items()), default=(0, "", 0)) if a else (0, "", 0)
        if a:
            f.cost, each_call, cost_factor = a["setup"], a["setup"] / calls, max(cost_factor, a["setup"] / spent) if spent else cost_factor
        gains.append((best[0], len(fills) + len(out)))
        out.append(f)
        e.log(f"carried: {f.cost:.3g} and {len(jobs)} tries for {a['spent'] - f.cost if a else 0:.3g}; {best[1]} {best[2]:.3g}, {best[0]:.3g} times as expensive; " + ", ".join(f"{m} {v:,}" for m, v in (a["meters"] if a else {}).items() if v))
    return out, [i for gain, i in sorted(gains, reverse=True)[:CARRIED_STATES_KEPT] if gain > FULLER_FACTOR]


def makers(schema):
    return {component for _, a in schema.taken for component in a["made_by"]}


def made_values(e, files):
    known, by = [*found(files)], collections.defaultdict(list)
    for call, a in e.schema.taken:
        of = collections.defaultdict(list)
        for component, programs in known:
            of[component] += programs if component in a["made_by"] else ()
        jobs = {}
        for component, programs in of.items():
            some = {json.dumps({"steps": p["steps"], **({"loop": {**p["loop"], "rounds": min(p["loop"]["rounds"], MAKING_ROUNDS)}} if "loop" in p else {})}): None for _, p, _ in in_turns(programs, lambda x: "loop" in x[1])}
            jobs |= {(component, text): None for text in [*some][:MAKING_PROGRAMS]}
        rows = collections.defaultdict(dict)
        with ThreadPoolExecutor(e.jobs) as pool:
            for (component, text), (some, spent) in zip(jobs, pool.map(lambda job: made(e.folder.parent / job[0], job[1], MAKE_CAP), jobs)):
                e.sums.add("spent", spent)
                for at, x in enumerate(some):
                    if len(x["value"]) <= a["max_len"]:
                        rows[component].setdefault(str(x["value"]), (x["ins"] / x["sent"], x["ins"], {"c": call, "a": {a["name"]: {"made_by": component, "program": json.loads(text), "at": at}}}))
        by[call].append([sorted(some.values(), key=lambda x: -x[0]) for some in rows.values()])
        if jobs:
            e.log(f"{len(jobs)} programs of {', '.join(sorted({c for c, _ in jobs}))} made {sum(map(len, rows.values()))} values for {call}")
    return [[(max(x[0] for x in xs), sum(x[1] for x in xs), {"c": call, "a": {k: v for *_, put in xs for k, v in put["a"].items()}}) for xs in zip(*some)] for call, args in by.items() for some in itertools.product(*args)]


def uses(schema, taker, n):
    for call, c in schema.calls.items():
        if call == taker or call in schema.outside or call in schema.build or c.get("auto") or c.get("finish") or "clock" in c["trigger"]:
            continue
        ids = itertools.count()
        base = {a["name"]: next(ids) if a["kind"] == "id" else 0 if a["kind"] == "choice" else a["lo"] if a["kind"] == "int" else {"b": 0, "n": 1, "e": 1} if is_object(a) else [bounds(a)[0]] for a in c["args"]}
        for a in c["args"]:
            if a["kind"] == "int" or a["kind"] == "list" and is_object(a):
                size = int(max(a["lo"], 1, min(n, a["hi"] if a["kind"] == "int" else a["max_len"])))
                yield (call, a["name"]), size, {"c": call, "a": {**base, a["name"]: size if a["kind"] == "int" else {**base[a["name"]], "n": size}}}


def values(rows):
    return [x for some in rows for x in [*some[:DENSEST_VALUES], *(x for x in [max(some, key=lambda x: x[1])] if x not in some[:DENSEST_VALUES])]]


def larger_values(some):
    out = []
    for x in some:
        if all(max(x[1], y[1]) >= VALUE_STEP_FACTOR * min(x[1], y[1]) for y in out):
            out.append(x)
    return sorted(out, key=lambda x: x[1])


def without(steps, call):
    out = [{**s, "s": without(s["s"], call)} if "s" in s else s for s in steps if s.get("c") != call]
    return [s for s in out if s.get("s", True)]


def known_costs(finds):
    return {d["target"]: d["cost"] for d in sorted(finds, key=lambda d: d.get("cost", 0)) if d["what"] == "find" and not d.get("old")}


def handled(step):
    return step.get("n", 1) * (sum(map(handled, step["s"])) if "s" in step else 1 + sum(v.get("n", 0) for v in step["a"].values() if isinstance(v, dict)))


def priced(ran, ins, most_uses=math.inf):
    some = sorted(ran)
    rises = [(spent - less) / (more - few) for (few, less, _), (more, spent, _) in itertools.combinations(some, 2) if more >= VALUE_STEP_FACTOR * few and spent > less]
    few, spent, _ = max((t for t in some if t[0] <= ins), default=some[0])
    return spent + max(ins - few, 0) * min(most_uses, spent / few, min(rises, default=math.inf))


def carry_into_finds(e, rows, finds, share=CARRY_SHARE):
    start, money, cap, known, programs = e.spent, share * e.budget, e.budget / LARGEST_BATCH_DIVISOR, known_costs(finds), {}
    for d in sorted((d for d in finds if d["what"] == "find" and not d.get("old") and not by_time(d["target"])), key=lambda d: -d["cost"]):
        if not d.get("settings") and not d.get("met") and '"made_by"' not in json.dumps(d["program"]):
            programs.setdefault(json.dumps(d["program"]["steps"]), d)
    objects = {text: sum(map(handled, d["program"]["steps"])) for text, d in programs.items()}
    prices = {text: max(d["cost"], d.get("price") or 0) + min(USUAL_OBJECT_COST * objects[text], e.budget / LARGEST_RUN_DIVISOR) for text, d in programs.items()}
    texts = [text for text, _ in in_turns(programs.items(), lambda t: t[1]["target"])]
    ladders, running, ran = sorted((larger_values(some) for some in rows), key=lambda l: l[0][1]), Shared({"money": 0}), collections.defaultdict(list)
    gate = multiprocessing.get_context("fork").Lock()

    def price(text, ins):
        return priced(ran[text], ins, objects[text]) if ran[text] else prices[text] + ins * objects[text]

    def look(ways, limit):
        def one(way):
            text, ladder, at = way
            _, ins, put = ladders[ladder][at]
            cost = price(text, ins)
            with gate:
                while e.spent - start + running["money"] + cost > limit:
                    if e.spent - start + cost > limit:
                        return None
                    time.sleep(0.005)
                running.add("money", cost)
            a = e.ask({"steps": [put, *without(json.loads(text), put["c"])], "digest": "none"}, cap)
            running.add("money", -cost)
            return a and (ins, a["spent"], max((c["max"] / max(known.get(target_name(t), 0), LEAST_COMPARED_COST) for t, c in most_expensive(a).items() if not by_time(t)), default=0))
        got = [(way, x) for way, x in zip(ways, e.map(one, ways)) if x]
        for (text, *_), x in got:
            ran[text].append(x)
        return {way for way, _ in got}

    done = look([(texts[k - i], i, 0) for k in range(len(texts) + len(ladders) - 1) for i in range(len(ladders)) if 0 <= k - i < len(texts)], FIRST_LOOK_SHARE * money)
    looked = len(done)
    while True:
        ways = [(text, i, at) for text in sorted(ran, key=lambda text: min(rise for *_, rise in ran[text]) / (max(rise for *_, rise in ran[text]) or 1)) for i, ladder in enumerate(ladders) for at in [next((at for at in range(len(ladder)) if (text, i, at) not in done), None)] if at is not None and price(text, ladder[at][1]) <= min(cap, money + start - e.spent)]
        if not (new := look(ways[:e.jobs], money)):
            break
        done |= new
    most = max((rise for some in ran.values() for *_, rise in some), default=0)
    e.log(f"{len(texts)} programs known, {looked} times with a value of others in front, up to {most:.3g} times what was known, spent {e.spent - start:.3g} of {money:.3g}")


def carry_values(e, files, share=CARRY_SHARE, own=()):
    start, money, judged = e.spent, share * e.budget, collections.defaultdict(list)
    all_values = made_values(e, files)
    some = sorted(values(all_values), key=lambda x: x[1])
    paid = e.spent - start
    if not some:
        return

    def use(put, ways, cap):
        a = ways and whole(e.ask({"steps": [put], "digest": "none", "tries": [{"steps": finished(e.schema, [z]), "digest": "none", "max_ins": int(cap)} for z in ways]}, cap * len(ways) + TRY_SLACK))
        return [{**t["steps"][-1], "spent": t["spent"]} if t.get("ok") and not t.get("stopped") and t["steps"][-1]["sent"] else {} for t in a["tries"]] if a else [{}] * len(ways)

    def judge(value, known=None):
        _, ins, put = value
        ways = [x for x in uses(e.schema, put["c"], max(2, SMALL_USE_COST / ins)) if known is None or x[0] in known]
        got = use(put, [z for *_, z in ways], 8 * max(ins, SMALL_USE_COST) + TRY_SLACK)
        return [(t["ins"] / t["sent"], way, size, t, put) for (way, size, _), t in zip(ways, got) if size > 1 and t.get("ins", 0) >= size * ins / 2]

    first = {(put["c"], *(v["made_by"] for v in put["a"].values())): (at, ins, put) for at, ins, put in reversed(some)}
    rows = e.map(judge, first.values())
    known = {way for l in rows for _, way, *_ in l}
    rows += e.map(lambda value: judge(value, known), [x for x in some if x not in first.values()])
    for l in rows:
        for call in {way[0] for _, way, *_ in l}:
            judged[call].append(max((x for x in l if x[1][0] == call), key=lambda x: x[0]))
    e.log(f"{len(some)} values tried, {sum(map(len, judged.values()))} work in {', '.join(sorted(judged)) or 'no call'}; spent {paid:.3g} to make them and {e.spent - start - paid:.3g} to try them")
    best = known_costs(own)

    def step(put, way, n):
        return next(z for other, _, z in uses(e.schema, put["c"], n) if other == way)

    @functools.lru_cache(None)
    def smaller(call, i):
        _, way, size, _, put = judged[call][i]
        return use(put, [step(put, way, size // 2)], min(e.budget / LARGEST_BATCH_DIVISOR, start + paid + money - e.spent))[0]

    def growing(call, i):
        room, less = judged[call][i][3].get("room", {}), smaller(call, i).get("room", {})
        return {limit: (floor, of, top) for limit, (_, floor, of, top) in room.items() if top > max(floor, less.get(limit, (floor,))[-1])}

    def together(parts, cap):
        steps = [x for put, way, n in parts for x in (put, step(put, way, n))]
        a = whole(e.ask({"steps": steps[:-1], "digest": "none", "tries": [{"steps": finished(e.schema, steps[-1:]), "digest": "none", "max_ins": int(cap)}]}, cap + TRY_SLACK))
        t = a["tries"][0] if a else {}
        return {**t["steps"][-1], "spent": a["spent"] + t["spent"]} if t.get("ok") and not t.get("stopped") else {}

    def fill_up(call, i, large, now):
        def fitting(k):
            room = min(((of - now.get("room", {}).get(limit, (floor,))[-1]) / (top - floor) for limit, (floor, of, top) in growing(call, k).items()), default=0)
            return rows[k][3]["ins"] * room, k, rows[k][2] * room

        rows, left = judged[call], lambda: min(e.budget / LARGEST_BATCH_DIVISOR, start + paid + money - e.spent)
        _, way, size, t, put = rows[i]
        parts, others = [(put, way, large)], [k for k in range(len(rows)) if rows[k][4] != put]
        if not others:
            return
        _, other, n, small, value = rows[others[0]]
        cap = 2 * (t["spent"] + small["spent"])
        if cap > left() or together([(put, way, size), (value, other, n)], cap).get("ins", 0) < SAME_SUM_SHARE * (t["ins"] + small["ins"]):
            return
        while others and left() > now["spent"]:
            _, k, most = max(map(fitting, others))
            if most < 1:
                break
            others.remove(k)
            _, other, n, small, value = rows[k]
            less = smaller(call, k)
            ran = [(n, small["spent"], 0), *([(n // 2, less["spent"], 0)] if less and n > 1 else [])]
            for share in LARGE_USE_SHARES:
                price = now["spent"] + priced(ran, most * share)
                new = together([*parts, (value, other, most * share)], 2 * price) if most * share >= 1 and price <= left() else {}
                if new.get("ins", 0) > now["ins"]:
                    parts, now = [*parts, (value, other, most * share)], new
                    e.log(f"{call} filled up with {other[1]} {int(most * share):,} and what {next(iter(value['a'].values()))['made_by']} made: {now['ins']:.3g}")
                    break

    for call, rows in judged.items():
        rows.sort(key=lambda x: -x[0])
        grown = []
        for i, (_, way, size, t, put) in enumerate(rows[:DENSEST_VALUES]):
            cap, most = min(e.budget / LARGEST_BATCH_DIVISOR, start + paid + money - e.spent), 0
            if cap <= 2 * t["spent"]:
                continue
            half, less = max(1, size // 2), smaller(call, i)
            room = min(((of - floor) / (top - floor) for floor, of, top in growing(call, i).values()), default=math.inf)
            growth = max(1, math.log(t["ins"] / less["ins"], size / half)) if less.get("ins") and half < size else 1
            reach = min((cap / t["spent"]) ** (1 / growth), room)
            likely = t["ins"] * reach ** growth > max(best.get(target_name(call + PART_SEPARATOR + t["part"]), 0), best.get("call:" + t["part"], 0))
            for share in LARGE_USE_SHARES if room > 1 and likely else ():
                large, z = next((n, z) for other, n, z in uses(e.schema, put["c"], size * share * reach) if other == way)
                now = use(put, [z], cap)[0]
                if now.get("ins", 0) > t["ins"]:
                    most = now["ins"]
                    grown.append((i, large, now))
                    e.log(f"{call} with {way[1]} {large:,} and what {next(iter(put['a'].values()))['made_by']} made: {most:.3g}, {most / now['sent']:,.0f} for each {e.schema.one}")
                    break
            if most and room * t["spent"] > cap:
                break
        for i, large, now in sorted(grown, key=lambda x: -x[2]["ins"])[:1]:
            fill_up(call, i, large, now)
    carry_into_finds(e, all_values, own, money / e.budget)
