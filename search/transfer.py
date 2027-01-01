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

import take
from engine import CLEARLY_MORE, LARGE_STATE_CALLS, LARGEST_BATCH_DIVISOR, LARGEST_RUN_DIVISOR, MAKE_CAP, PART_SEPARATOR, TIME_PREFIX, TRY_SLACK, Schema, Shared, by_time, caller, in_turns, made, made_by, most_expensive, named, target_name, whole
from fill import FULLER_FACTOR, ROW_ORDER
from steps import bounds, count, finished, is_object, names, probes, wait_steps

CARRY_SHARE, CARRY_ALONE_SHARE, CARRIED_STATE_SHARE, CARRIED_STATES_KEPT = 0.1, 0.3, 0.04, 2
CARRIED_COST_FACTOR, LEAST_COMPARED_COST = 1.5, 1e7
CARRIED_COPY_DIVISOR, LEVEL_LOSS_FACTOR = 32, 4
TOP_NUMBER_SHARE, LEAST_LEVEL_SHARE = 0.9, 0.1
LARGER_VALUES, LARGER_SHARE, CHANGED_SHARE = 8, 0.1, 0.1
MAKING_PROGRAMS, MAKING_ROUNDS, DENSEST_VALUES, SMALL_USE_COST, LARGE_USE_SHARES = 10, 2, 3, 1e9, (1, 0.9, 0.5, 0.2)
SAME_SUM_SHARE = 0.9
VALUE_STEP_FACTOR = 4
# between two values the parts that do not answer to them rose by up to 1.2 in 95 of 100 readings; the larger this is, the more the second value costs and the fewer programs get both
TELLING_FACTOR, LOOK_SHARE, DENSE_SHARE = 1.5, 0.25, 0.5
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
        if not c.get("auto") and n not in outer.outside and same and shared and telling and all(a["kind"] in ("choice", "list", "int") for a in without) and 2 * sum(a["kind"] == "int" for a in without) < len(shared):
            found.append((sum(a["kind"] != "choice" for a in without), apart == math.inf, len(without), len(c["args"]) - len(call["args"]) + len(without), apart, n))
    return min(found)[-1] if found else None


@functools.cache
def pairs(inner, outer):
    return {n: m for n, c in inner.calls.items() if not c.get("auto") and n not in inner.outside and (m := meant(c, outer))}


def shares_objects(inner, outer):
    return any(is_object(a) for n in pairs(inner, outer) for a in inner.calls[n]["args"])


@functools.cache
def sender(outer, call):
    made = outer.calls[call]["args"][0]
    takes = [(len(c["args"]), n) for n, c in outer.calls.items() if not c.get("auto") and n not in outer.build and n not in outer.outside and any(equal(made, a) for a in c["args"])]
    return min(takes)[1] if call in outer.build and takes else None


def part_of(target):
    return target.split(":", 1)[1].split(PART_SEPARATOR)[-1]


def most_promising(groups, inner, outer, own):
    known, ways = collections.Counter(), pairs(inner, outer)
    for d in own:
        if d["what"] == "find" and not by_time(d["target"]):
            known |= collections.Counter({part_of(d["target"]): d["cost"]})

    def name(part):
        return part if inner.calls.get(part, {}).get("auto") and part in outer.calls else (sender(outer, ways[part]) or ways[part]) if part in ways else None

    def promise(l):
        return max(((d["cost"] / max(known[n], LEAST_COMPARED_COST), n) for d in l if d["what"] == "find" and not by_time(d["target"]) and (n := name(part_of(d["target"])))), default=(0, ""))
    rows = sorted(((promise(l), l) for l in groups), key=lambda t: -t[0][0])
    return [l for _, l in in_turns(rows, lambda t: t[0][1])]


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


def leaves_room(schema, steps):
    return all(n < TOP_NUMBER_SHARE * schema.top[k] for k, (n, _) in sizes(schema, steps).items())


def has_state(group, inner, outer):
    first = group[0]["program"]["steps"]
    steps = carried(first if group[0]["what"] == "state" else before(first), pairs(inner, outer), outer)
    return bool(steps) and leaves_room(outer, steps)


def with_states(groups, inner, outer, known):
    for l in groups:
        if l[0]["n"] not in known:
            known[l[0]["n"]] = has_state(l, inner, outer)
    return [l for l in groups if known[l[0]["n"]]]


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
    out, waits = list(expensive), wait_steps(schema)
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
    for component, programs in take.read_component_programs(files):
        if component == e.schema.raw["component"]:
            continue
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
            if steps and steps not in [r[2] for r in rows] and leaves_room(e.schema, steps):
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


def affordable(programs, money):
    out, dear = [], 0
    for x in programs:
        if len(out) == MAKING_PROGRAMS:
            break
        fits = x[0] <= min(money - sum(y[0] for y in out), MAKE_CAP)
        out, dear = out + [x] * fits, dear + (not fits)
    return out, dear


def made_values(e, files, money=math.inf):
    known, by, left = [*take.read_component_programs(files)], collections.defaultdict(list), money
    for call, a in e.schema.taken:
        of = collections.defaultdict(list)
        for component, programs in known:
            of[component] += programs if component in a["made_by"] else ()
        jobs, dear = {}, 0
        for i, (component, programs) in enumerate(of.items()):
            schema_path = e.folder.parent / component / "schema.json"
            maker = Schema(json.loads(schema_path.read_text())) if schema_path.exists() else None
            some = {}
            for cost, p, _ in in_turns(programs, lambda x: "loop" in x[1]):
                some.setdefault(json.dumps({"steps": p["steps"] if "loop" in p or not maker else finished(maker, p["steps"]), **({"loop": {**p["loop"], "rounds": min(p["loop"]["rounds"], MAKING_ROUNDS)}} if "loop" in p else {})}), 0 if "loop" in p else cost)
            taken, more = affordable([(cost, text) for text, cost in some.items()], left / (len(of) - i))
            left, dear = left - sum(cost for cost, _ in taken), dear + more
            jobs |= {(component, text): None for _, text in taken}
        rows = collections.defaultdict(dict)
        with ThreadPoolExecutor(e.jobs) as pool:
            for (component, text), (some, spent) in zip(jobs, pool.map(lambda job: made(e.folder.parent / job[0], job[1], min(money, MAKE_CAP)), jobs)):
                e.sums.add("spent", spent)
                for at, x in enumerate(some):
                    if len(x["value"]) <= a["max_len"]:
                        rows[component].setdefault(str(x["value"]), (x["ins"] / x["sent"], x["ins"], {"c": call, "a": {a["name"]: {"made_by": component, "program": json.loads(text), "at": at}}}))
        by[call].append([sorted(some.values(), key=lambda x: -x[0]) for some in rows.values()])
        if jobs or dear:
            e.log(f"{len(jobs)} programs of {', '.join(sorted({c for c, _ in jobs} or of))} made {sum(map(len, rows.values()))} values for {call}" + (f", {dear} cost too much for this job" if dear else ""))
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


def replaced(steps, put):
    return [{**s, "s": replaced(s["s"], put)} if "s" in s else {**s, "a": {**s["a"], **put["a"]}} if s["c"] == put["c"] else s for s in steps]


def with_value(schema, steps, put, behind):
    if put["c"] not in behind:
        return [put, *without(steps, put["c"])]
    return replaced(steps, put) if any(put["c"] in names(s) for s in steps) else finished(schema, [*steps, put])


def runs_alone(e, put):
    a = e.ask({"steps": [put], "digest": "none"}, e.budget / LARGEST_BATCH_DIVISOR)
    return not a or not a["steps"][0].get("skipped") and not a["steps"][0].get("refused")


def known_costs(finds):
    return {d["target"]: d["cost"] for d in sorted(finds, key=lambda d: d.get("cost", 0)) if d["what"] == "find" and not d.get("old")}


def bars(finds):
    out = collections.Counter()
    for d in finds:
        if d["what"] == "find" and not d.get("old") and not d.get("operator") and not d.get("settings"):
            out |= collections.Counter({d["target"]: d["cost"]} if by_time(d["target"]) else {d["target"]: d["cost"], TIME_PREFIX + d["target"].split(":")[-1]: d.get("estimate", d["cost"])})
    return out


def handled(step):
    return step.get("n", 1) * (sum(map(handled, step["s"])) if "s" in step else 1 + sum(v.get("n", 0) for v in step["a"].values() if isinstance(v, dict)))


def cost_in_use(steps, call, arg, cost):
    size = lambda v: v.get("n", 1) if isinstance(v, dict) else len(v) if isinstance(v, list) else v
    return sum(s.get("n", 1) * (cost_in_use(s["s"], call, arg, cost) if "s" in s else cost(size(s["a"].get(arg, 0))) if s["c"] == call else 0) for s in steps)


def priced(ran, ins, most_uses=math.inf):
    some = sorted(ran)
    rises = [(spent - less) / (more - few) for (few, less, _), (more, spent, _) in itertools.combinations(some, 2) if more >= VALUE_STEP_FACTOR * few and spent > less]
    few, spent, _ = max((t for t in some if t[0] <= ins), default=some[0])
    return spent + max(ins - few, 0) * min(most_uses, spent / few, min(rises, default=math.inf))


def telling_values(some):
    pairs = [(x, y) for x, y in itertools.permutations(some, 2) if y[0] >= TELLING_FACTOR * x[0] and y[1] >= TELLING_FACTOR * x[1]]
    return min(pairs, key=lambda t: t[0][1] + t[1][1]) if pairs else larger_values(some)[:2]


def answers(runs, value):
    (_, _, (_, less)), (more, _, (dense, cost)) = runs[:2]
    return {t: c * min(value[0] / dense, value[1] / more) for t, c in cost.items() if c > CLEARLY_MORE * less.get(t, 0)}


def carry_into_finds(e, groups, finds, share=CARRY_SHARE, behind=frozenset(), costs=None):
    start, money, cap, programs = e.spent, share * e.budget, e.budget / LARGEST_BATCH_DIVISOR, {}
    for d in sorted((d for d in finds if d["what"] == "find" and not d.get("old") and not by_time(d["target"])), key=lambda d: -d["cost"]):
        if not d.get("settings") and not d.get("operator") and not d.get("met"):
            programs.setdefault(json.dumps(d["program"]["steps"]), d)
    bare = {json.dumps(d["program"]["steps"]) for d in programs.values() if not made_by(d["program"])}
    for text, d in list(programs.items()):
        if made_by(d["program"]) and caller(d["target"]).split(":")[-1] not in behind:
            plain = json.dumps([s for s in d["program"]["steps"] if not made_by(s)])
            if plain in bare or not json.loads(plain):
                del programs[text]
            bare.add(plain)
    records, found = {}, collections.Counter({target_name(t): int(l[0].cost) for t, l in e.finds().items()})
    for d in sorted((d for d in finds if d["what"] == "find" and not d.get("old")), key=lambda d: -d["cost"]):
        records.setdefault(d["target"], (d["cost"], json.dumps(d["program"]["steps"])))
    objects = {text: sum(map(handled, d["program"]["steps"])) for text, d in programs.items()}
    prices = {text: max(d["cost"], d.get("price") or 0) + min(USUAL_OBJECT_COST * objects[text], e.budget / LARGEST_RUN_DIVISOR) for text, d in programs.items()}
    running, ran, trust, first = Shared({"money": 0}), collections.defaultdict(dict), collections.defaultdict(lambda: 1), found | collections.Counter({t: cost for t, (cost, _) in records.items()})
    gate, known, itself = multiprocessing.get_context("fork").Lock(), bars(finds), collections.defaultdict(collections.Counter)
    for d in finds:
        if d["what"] == "find" and json.dumps(d["program"]["steps"]) in programs:
            itself[json.dumps(d["program"]["steps"])] |= collections.Counter({d["target"]: d["cost"]})

    @functools.lru_cache(None)
    def in_use(text, put):
        return sum(cost_in_use(programs[text]["program"]["steps"], *x) for x in (costs or {}).get(put, ()))

    def price(text, group, ins, now=(), put=None):
        runs = [*ran.get(text, {}).get(group, ()), *now] or [x for some in ran.get(text, {}).values() for x in some]
        most_uses = 1 if len(runs) < 2 and group & behind else objects[text]
        return priced(runs, ins, most_uses) if runs else prices[text] + max(ins * most_uses, in_use(text, json.dumps(put)) if put else 0)

    def look(ways, limit):
        def one(way):
            text, group, some = way
            out, e.bar = [], lambda target: max(known[target], itself[text][caller(target)])
            for dense, ins, put in some:
                cost = price(text, group, ins, out, put)
                while True:
                    with gate:
                        most = limit + start - e.spent - running["money"]
                        if cost <= most:
                            running.add("money", cost)
                            break
                    if e.spent - start + cost > limit:
                        return out
                    time.sleep(0.005)
                a = e.ask({"steps": with_value(e.schema, json.loads(text), put, behind), "digest": "none"}, min(cap, most))
                running.add("money", -cost)
                if not a:
                    return out
                out.append((ins, a["spent"], (dense, {target_name(t): c["max"] for t, c in most_expensive(a).items() if not by_time(t)})))
            return out
        got = [(way, runs) for way, runs in zip(ways, e.map(one, ways)) if runs]
        e.bar = None
        for (text, group, _), runs in got:
            ran[text].setdefault(group, []).extend(runs)
            for _, _, (_, cost) in runs:
                found.update({t: max(0, c - found[t]) for t, c in cost.items()})
        return got

    small = {group: telling_values(sorted(some, key=lambda x: x[1])) for group, some in groups.items()}
    planned = [(text, group, some) for text in sorted(programs, key=prices.get) for group, some in small.items() if max(price(text, group, x[1], put=x[2]) for x in some) <= min(cap, LOOK_SHARE * money)]
    look(planned, 2 * LOOK_SHARE * money)
    left = {(text, group): [x for x in groups[group] if x not in small[group]] for text, runs in ran.items() for group in runs if len(runs[group]) == 2}
    looked, given, dense, part = sum(len(l) for runs in ran.values() for l in runs.values()), collections.Counter(), 0, DENSE_SHARE
    # the estimate takes the smaller of two rises and was five times too low for a program that had a value already
    densest = {way: max(l, key=lambda x: x[0]) for way, l in left.items() if l and made_by(programs[way[0]]["program"])}
    while True:
        rest, best, ways = (money + start - e.spent) * part, found | collections.Counter({t: cost for t, (cost, text) in records.items() if text not in ran}), {}
        hopes = []
        for way, x in ((way, x) for way, l in left.items() for x in l):
            _, (_, paid, (_, now)), *_ = runs = ran[way[0]][way[1]]
            hope = answers(runs, x)
            more = sum(c - now[t] for t, c in hope.items() if t.startswith("call:"))
            hopes.append((way, x, {t: c * trust[way, t] for t, c in hope.items() if trust[way, t]}, max(price(*way, x[1]), paid + more)))
        while len(ways) < e.jobs:
            gains = [(max((c / max(best[t], LEAST_COMPARED_COST) for t, c in hope.items()), default=0), i) for i, (way, _, hope, cost) in enumerate(hopes) if way not in ways and cost <= min(cap, rest)]
            *_, i = min(((0, hopes[i][3], 0, i) if hopes[i][1] is densest.get(hopes[i][0]) else (1, given[hopes[i][0][1]], -gain, i) for gain, i in gains if gain > CLEARLY_MORE or gain and hopes[i][1] is densest.get(hopes[i][0])), default=(None,))
            if i is None:
                break
            way, x, hope, cost = hopes[i]
            ways[way], rest = (x, hope), rest - cost
            given[way[1]] += cost
            best |= collections.Counter({t: int(c) for t, c in hope.items()})
        got = look([(*way, [x]) for way, (x, _) in ways.items()], money)
        if not got and part == 1:
            break
        part = DENSE_SHARE if got else 1
        dense += len(got)
        for (*way, (x,)), ((_, _, (_, cost)),) in got:
            left[tuple(way)].remove(x)
            for t, c in ways[tuple(way)][1].items():
                trust[tuple(way), t] *= min(1, cost.get(t, 0) / c)
    most = max((c / max(first[t], LEAST_COMPARED_COST) for runs in ran.values() for l in runs.values() for *_, (_, cost) in l for t, c in cost.items()), default=0)
    e.log(f"{len(programs)} programs known, {len(ran)} tried with values of others, {looked} times with a small one, then {dense} times with a more expensive one, up to {most:.3g} times what was known, spent {e.spent - start:.3g} of {money:.3g}" + (f", {e.spent - start - money:.3g} too much: a call that has begun runs to its end" if e.spent - start > money else ""))
    for group in groups:
        could, did = sum(g == group for _, g, _ in planned), sum(len(runs.get(group, ())) == len(small[group]) for runs in ran.values())
        e.log(f"{len(groups[group])} values that work in {', '.join(sorted(group)) or 'no call alone'}: {did} programs, " + (f"{could - did} more were left out for lack of money" if did < could else f"the other {len(programs) - could} cost too much with them"))


def times_as_large(part, less, growth, cost):
    square = min(1, max(0, (part - less) / (part - part * part)))
    return min(cost ** (1 / growth), ((1 - square) ** 2 + 4 * square * cost) ** 0.5 / (2 * square) - (1 - square) / (2 * square) if square > 1e-9 else cost)


def one_changed(schema, steps, levels=()):
    for i, z in enumerate(steps):
        deep = (*levels, z.get("n", 1))
        if "s" in z:
            yield from ([*steps[:i], {**z, "s": some}, *steps[i + 1:]] for some in one_changed(schema, z["s"], deep))
            continue
        for a in schema.calls[z["c"]]["args"]:
            old, (lo, hi) = z["a"].get(a["name"]), bounds(a) if a["kind"] in ("id", "int") else (0, 0)
            each_its_own = {"b": lo, "k": [math.prod(deep[j + 1:]) for j in range(len(deep))], "m": hi - lo + 1}
            for v in range(len(a["options"])) if a["kind"] == "choice" else (lo, *[each_its_own] * (math.prod(deep) > 1)) if a["kind"] == "id" else (lo, hi) if a["kind"] == "int" else ():
                if v != (0 if old is None and a["kind"] == "choice" else lo if old is None else old):
                    yield [*steps[:i], {**z, "a": {**z["a"], a["name"]: v}}, *steps[i + 1:]]


def varied(e, put):
    for name, v in put["a"].items():
        path = e.folder.parent / v["made_by"] / "schema.json"
        for steps in one_changed(Schema(json.loads(path.read_text())), v["program"]["steps"]) if path.exists() else ():
            yield {**put, "a": {**put["a"], name: {**v, "program": {**v["program"], "steps": steps}}}}


def can_be_made(e, put):
    longest = {a["name"]: a["max_len"] for call, a in e.schema.taken if call == put["c"]}
    for name, v in put["a"].items():
        some, spent = made(e.folder.parent / v["made_by"], json.dumps(v["program"]), MAKE_CAP)
        e.sums.add("spent", spent)
        if v["at"] >= len(some) or len(some[v["at"]]["value"]) > longest[name]:
            return False
    return True


def carry_values(e, files, share=CARRY_SHARE, own=()):
    start, money, judged = e.spent, share * e.budget, collections.defaultdict(list)
    all_values = made_values(e, files, LOOK_SHARE * money)
    some = sorted(values(all_values), key=lambda x: x[1])
    paid = e.spent - start
    if not some:
        return
    behind, groups = frozenset(call for call in {x[2]["c"] for x in some} if not any(runs_alone(e, x[2]) for x in some if x[2]["c"] == call)), collections.defaultdict(list)
    for x in some:
        if x[2]["c"] in behind:
            groups[frozenset({x[2]["c"]})].append(x)
    if behind:
        e.log(f"{', '.join(sorted(behind))} cannot run alone: its values go into known programs that have it, or behind them")
    some = [x for x in some if x[2]["c"] not in behind]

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
    tried = [x for l in rows for x in l]
    for l in rows:
        for call in {way[0] for _, way, *_ in l}:
            judged[call].append(max((x for x in l if x[1][0] == call), key=lambda x: x[0]))
    e.log(f"{len(some)} values tried, {sum(map(len, judged.values()))} work in {', '.join(sorted(judged)) or 'no call'}; spent {paid:.3g} to make them and {e.spent - start - paid:.3g} to try them")
    best = known_costs(d for d in own if not d.get("settings") and not d.get("operator"))
    for x in some:
        groups[frozenset(way[0] for l in rows for _, way, _, t, put in l if put == x[2] and not t.get("refused"))].append(x)

    def step(put, way, n):
        return next(z for other, _, z in uses(e.schema, put["c"], n) if other == way)

    halves = {}

    def half(row):
        _, way, size, _, put = row
        return use(put, [step(put, way, size // 2)], min(e.budget / LARGEST_BATCH_DIVISOR, start + paid + money - e.spent))[0]

    def smaller(row):
        key = json.dumps(row[4]), row[1], row[2]
        if key not in halves:
            halves[key] = half(row)
        return halves[key]

    def growing(row):
        room, less = row[3].get("room", {}), smaller(row).get("room", {})
        return {limit: (floor, of, top) for limit, (_, floor, of, top) in room.items() if top > max(floor, less.get(limit, (floor,))[-1])}

    def rise(row):
        size, t, less = row[2], row[3], smaller(row)
        room = min(((of - floor) / (top - floor) for floor, of, top in growing(row).values()), default=math.inf)
        return room, max(1, math.log(t["ins"] / less["ins"], size / (size // 2))) if less.get("ins") and size > 1 else 1

    def reach(row, money):
        size, t, less, (room, growth) = row[2], row[3], smaller(row), rise(row)
        part = size // 2 / size
        return min(times_as_large(part, less["ins"] / t["ins"] if less.get("ins") else part, growth, max(1, money / t["spent"])), room)

    def promise(row):
        (call, arg), size, (room, growth) = row[1], row[2], rise(row)
        a = next(a for a in e.schema.calls[call]["args"] if a["name"] == arg)
        return math.log(row[3]["ins"]) + growth * math.log(max(1, min(room, (a["hi"] if a["kind"] == "int" else a["max_len"]) / size)))

    def at_size(put, way, n, cap):
        less, more = use(put, [step(put, way, n // 2), step(put, way, n)], cap)
        return ((more["ins"] / more["sent"], way, n, more, put), less) if more.get("ins") else (None, None)

    def remember(answers):
        halves.update({(json.dumps(row[4]), row[1], row[2]): less for row, less in answers if less is not None})
        return sorted((row for row, _ in answers if row), key=promise, reverse=True)

    def halved(rows):
        new = [row for row in rows if (json.dumps(row[4]), row[1], row[2]) not in halves]
        remember(zip(new, e.map(half, new)))

    def larger(rows, each):
        def one(row):
            _, way, size, t, put = row
            n = int(size * reach(row, each / 1.5))
            if n < 2 * size:
                return row, None
            now, less = at_size(put, way, n, 4 * each)
            return (now, less) if now and now[3]["ins"] > t["ins"] else (row, None)
        halved(rows)
        return remember(e.map(one, rows))

    def better(row, money):
        end, seen = e.spent + money, {json.dumps(row[4])}
        while True:
            _, way, size, t, put = row
            puts = [x for x in varied(e, put) if (text := json.dumps(x)) not in seen and not seen.add(text)]
            n = int(size * min(1, max(0, end - e.spent) / (len(puts) + 1) / t["spent"] / 1.5))
            if n < 2 or not puts:
                return row
            (first, _), *_ = answers = e.map(lambda x: at_size(x, way, n, 4 * t["spent"]) if x is put or can_be_made(e, x) else (None, None), [put, *puts])
            new = [x for x in remember(answers) if first and x[3]["ins"] > CLEARLY_MORE * first[3]["ins"] and promise(x) > promise(first)]
            if not new:
                return row
            e.log(f"{way[0]} with {way[1]} {n:,}: {new[0][3]['ins'] / first[3]['ins']:.3g} times as much with one change in what {next(iter(put['a'].values()))['made_by']} makes, one of {len(puts):,}")
            row = new[0]

    def together(parts, cap):
        steps = [x for put, way, n in parts for x in (put, step(put, way, n))]
        a = whole(e.ask({"steps": steps[:-1], "digest": "none", "tries": [{"steps": finished(e.schema, steps[-1:]), "digest": "none", "max_ins": int(cap)}]}, cap + TRY_SLACK))
        t = a["tries"][0] if a else {}
        return {**t["steps"][-1], "spent": a["spent"] + t["spent"]} if t.get("ok") and not t.get("stopped") else {}

    def fill_up(call, i, large, now):
        def fitting(k):
            room = min(((of - now.get("room", {}).get(limit, (floor,))[-1]) / (top - floor) for limit, (floor, of, top) in growing(rows[k]).items()), default=0)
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
            less = smaller(rows[k])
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
        rows[:LARGER_VALUES] = larger(rows[:LARGER_VALUES], LARGER_SHARE * money / LARGER_VALUES)
        if (new := better(rows[0], CHANGED_SHARE * money)) is not rows[0]:
            rows.insert(0, new)
        grown = []
        for i in range(min(DENSEST_VALUES, len(rows))):
            left, most = start + paid + money - e.spent, 0
            if min(e.budget / LARGEST_BATCH_DIVISOR, left) <= 2 * rows[i][3]["spent"]:
                continue
            rows[i], = larger([rows[i]], LARGER_SHARE * left)
            _, way, size, t, put = rows[i]
            cap = start + paid + money - e.spent
            if cap <= 2 * t["spent"]:
                continue
            room, growth = rise(rows[i])
            far = reach(rows[i], cap)
            likely = t["ins"] * far ** growth > max(best.get(target_name(call + PART_SEPARATOR + t["part"]), 0), best.get("call:" + t["part"], 0))
            for share in LARGE_USE_SHARES if room > 1 and likely else ():
                large, z = next((n, z) for other, n, z in uses(e.schema, put["c"], size * share * far) if other == way)
                now = use(put, [z], CARRIED_COST_FACTOR * cap)[0]
                if now.get("ins", 0) > t["ins"]:
                    most = now["ins"]
                    grown.append((i, large, now))
                    e.log(f"{call} with {way[1]} {large:,} and what {next(iter(put['a'].values()))['made_by']} made: {most:.3g}, {most / now['sent']:,.0f} for each {e.schema.one}")
                    break
            if most and room * t["spent"] > cap:
                break
        for i, large, now in sorted(grown, key=lambda x: -x[2]["ins"])[:1]:
            fill_up(call, i, large, now)
    if len(groups) > 1 and (alone := groups.pop(frozenset(), None)):
        e.log(f"{len(alone)} values that no call takes alone are left out of the known programs")
    costs = collections.defaultdict(list)
    grown = [row for rows in judged.values() for row in rows]
    halved(grown)
    have = {(json.dumps(row[4]), row[1]) for row in grown}
    for row in [*grown, *(row for row in tried if (json.dumps(row[4]), row[1]) not in have)]:
        _, (call, arg), size, t, put = row
        room, growth = rise(row) if row in grown else (math.inf, 1)
        costs[json.dumps(put)].append((call, arg, lambda n, ins=t["ins"], size=size, room=room, growth=growth: ins * math.exp(min(99, growth * math.log(max(1e-9, min(n / size, room))))) if n > 0 else 0))
    carry_into_finds(e, groups, own, max(start + paid + money - e.spent, DENSE_SHARE * money) / e.budget, behind, costs)
