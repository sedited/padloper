from __future__ import annotations

import collections
import copy
import json

LATER_ROUNDS = 1000


def is_object(a):
    return a["kind"] == "id" or a["kind"] == "list" and not a.get("options") and a["of"] != "int"


def bounds(a):
    return (0, len(a["options"]) - 1) if a.get("options") else (a["lo"], a["hi"])


def text(x):
    return json.dumps(x, sort_keys=True)


def nodes(step):
    yield step
    for s in step.get("s", []):
        yield from nodes(s)


def wrapped_leaves(step):
    if "s" in step:
        for s in step["s"]:
            for inner in wrapped_leaves(s):
                yield {"n": step.get("n", 1), "s": [inner]}
    else:
        yield copied(step)


def last_call(step):
    return last_call(step["s"][-1]) if "s" in step else step


def names(step):
    return set().union(*map(names, step["s"])) if "s" in step else {step["c"]}


def settings(schema, steps):
    return sorted({n for s in steps for n in names(s)} & schema.settings)


def outside(schema, steps):
    return sorted({n for s in steps for n in names(s)} & schema.outside)


def behind(schema, steps, call, at):
    if not schema.outside:
        return []
    front = outside(schema, steps[:at])
    beside = names(steps[at]) & schema.outside if "s" in steps[at] and call not in schema.outside else set()
    return front + sorted(beside - {*front})


def by_operator(schema, steps):
    return bool({*outside(schema, steps)} - schema.settings)


def pair_by_operator(schema, steps, cut):
    last = {n for s in steps[cut[1]:] for n in names(s)} - {*schema.build}
    return by_operator(schema, steps[:cut[1]]) or bool(last) and last <= schema.outside - schema.settings


def at_step(schema, steps, at):
    return {"step": at, **({"operator": True} if by_operator(schema, steps[:at + 1]) else {})}


def labelled(schema, d):
    if "program" not in d:
        return d
    steps = d["program"]["steps"]
    own = outside(schema, steps) if d["what"] in ("loop", "open") else settings(schema, steps)
    made = by_operator(schema, steps) if d["what"] == "state" else bool(d.get("cut")) and pair_by_operator(schema, steps, d["cut"])
    return {**d, **({"settings": own} if own else {}), **({"operator": True} if made else {})}


def without(steps, calls):
    if not any(names(s) & calls for s in steps):
        return steps
    rest = [{**s, "s": without(s["s"], calls)} if "s" in s else s for s in steps if "s" in s or s["c"] not in calls]
    return [s for s in rest if "c" in s or s["s"]]


def times_called(steps, calls):
    return sum(s.get("n", 1) * (times_called(s["s"], calls) if "s" in s else s["c"] in calls) for s in steps)


def count(step):
    return step.get("n", 1) * (sum(map(count, step["s"])) if "s" in step else 1)


def finished(schema, steps):
    return steps + schema.finish if steps and schema.finish and names(steps[-1]) != {schema.finish[0]["c"]} else steps


def ended(step, pos):
    rounds, pos = divmod(pos, count(step) // step.get("n", 1))
    if rounds or "s" not in step:
        return {**step, "n": rounds + 1}
    inner = []
    for s in step["s"]:
        if pos < count(s):
            return {**step, "n": 1, "s": [*inner, ended(s, pos)]}
        inner.append(s)
        pos -= count(s)


def until(program, call):
    steps = program["steps"][: call["max_step"] + 1]
    return {**program, "steps": [*steps[:-1], ended(steps[-1], call["max_at"])]}


def copied(step):
    return {**step, "s": [copied(s) for s in step["s"]]} if "s" in step else {**step, "a": copy.deepcopy(step["a"])}


def copied_all(steps):
    return [copied(s) for s in steps]


def bound(step, level, pos, own=False):
    step = copied(step)
    for leaf in (x for x in nodes(step) if "c" in x):
        for name, v in leaf["a"].items():
            if isinstance(v, dict) and len(v.get("k", [])) > level:
                k = list(v["k"])
                b = v.get("b", 0) + k.pop(level) * pos
                leaf["a"][name] = {**v, "b": b, "k": [*k[:level], 0, *k[level:]] if own else k}
    return step


def flat(steps, level=0):
    out = []
    for s in steps:
        if "s" in s and s.get("n", 1) == 1:
            out += flat([bound(b, level, 0) for b in s["s"]], level)
        elif "s" in s:
            body = flat(s["s"], level + 1)
            alone = len(body) == 1 and "c" in body[0] and body[0].get("n", 1) == 1
            out.append({**s, **bound(body[0], level + 1, 0), "n": s["n"]} if alone else {**s, "s": body})
            if alone:
                del out[-1]["s"]
        else:
            out.append(s)
    return out


def split(step, pos):
    each = count(step) // step.get("n", 1)
    i, pos = pos // each, pos % each
    done = [{**step, "n": i}] if i else []
    if "c" in step:
        return done, {**bound(step, 0, i, True), "n": 1}
    for s in (bound(s, 0, i) for s in step["s"]):
        if pos < count(s):
            more, one = split(s, pos)
            return done + more, one
        done.append(s)
        pos -= count(s)


def deeper(step, level=0, wrap_empty=False):
    step = copied(step)
    for leaf in (x for x in nodes(step) if "c" in x):
        for name, v in leaf["a"].items():
            if isinstance(v, dict) and (len(v.get("k", ())) > level or wrap_empty and "b" in v):
                k = list(v.get("k", ()))
                leaf["a"][name] = {**v, "k": [*k[:level], 0, *k[level:]]}
    return step


def spread(v):
    if isinstance(v, dict):
        return dict(v)
    if not isinstance(v, list):
        return {"b": v}
    if len({q - p for p, q in zip(v, v[1:])}) > 1:
        return None
    return {"b": v[0] if v else 0, "n": len(v), "e": v[1] - v[0] if len(v) > 1 else 0}


def object_refs(schema, steps):
    for leaf in (x for s in steps for x in nodes(s) if "c" in x):
        for a in schema.calls[leaf["c"]]["args"]:
            if is_object(a) and (a["kind"] == "id" or a["name"] in leaf["a"]):
                v = spread(leaf["a"].get(a["name"], a["lo"]))
                if v:
                    yield leaf, a, v


def renamed(schema, steps, new):
    steps = copied_all(steps)
    for leaf, a, v in object_refs(schema, steps):
        upd = {**v, **new(a["of"], v)}
        if "b" in upd:
            upd["b"] = max(a.get("lo", 0), upd["b"])
        leaf["a"][a["name"]] = upd
    return steps


def later(schema, steps, rounds=None):
    moving = [(a["of"], v["r"]) for _, a, v in object_refs(schema, steps) if v.get("r", 0) > 0 and not v.get("m")]
    rounds = rounds or min([LATER_ROUNDS, *(schema.top[k] // (2 * r) for k, r in moving)])
    return renamed(schema, steps, lambda k, v: {"b": v.get("b", 0) + v["r"] * rounds} if v.get("r", 0) > 0 and not v.get("m") else {})


def objects(schema, steps):
    out = {}
    for leaf in (x for s in steps for x in nodes(s) if "c" in x):
        for name, of, _ in schema.objects[leaf["c"]]:
            v = leaf["a"].get(name)
            for x in v if isinstance(v, list) else () if v is None else (v,):
                out.setdefault((of, text(x) if isinstance(x, dict) else x), (of, x))
    return list(out.values())


def rename_objects(schema, steps, f):
    steps = copied_all(steps)
    for leaf in (x for s in steps for x in nodes(s) if "c" in x):
        for a in schema.calls[leaf["c"]]["args"]:
            v = leaf["a"].get(a["name"])
            if v is not None and is_object(a):
                leaf["a"][a["name"]] = [f(a["of"], x) for x in v] if isinstance(v, list) else f(a["of"], v)
    return steps


def counts(steps):
    out = set()
    for n in (n for s in steps for n in nodes(s)):
        out |= {n.get("n", 1), *(v["n"] for v in n.get("a", {}).values() if isinstance(v, dict) and "n" in v)}
    return sorted((n for n in out if n > 1), reverse=True)


def clock_int_args(schema):
    return {n: [a["name"] for a in c["args"] if a["kind"] == "int" and not a.get("options")] for n, c in schema.calls.items() if "clock" in c["trigger"]}


def wait_steps(schema):
    out = []
    for n, c in schema.calls.items():
        if "clock" in c["trigger"] and not any(is_object(a) for a in c["args"]):
            out.append({"c": n, "a": {a["name"]: ([bounds(a)[0]] if a["kind"] == "list" else 0 if a.get("options") else a["hi"]) for a in c["args"]}})
    return out


def arg_variants(schema, call):
    args = schema.calls[call]["args"]
    out = [{}]
    high = {a["name"]: a["hi"] for a in args if a["kind"] == "int" and not a.get("options") and a["hi"] > a["lo"]}
    if len(high) > 1:
        out.append(dict(high))
    for a in args:
        if not is_object(a) and not a.get("options") and a["hi"] > a["lo"]:
            out.append({a["name"]: [a["hi"]] if a["kind"] == "list" else a["hi"]})
    for a in args:
        if a.get("options") and high:
            for v in range(1, len(a["options"])):
                out.append({a["name"]: [v] if a["kind"] == "list" else v, **high})
    for a in args:
        if not is_object(a):
            for v in range(1, len(a["options"])) if a.get("options") else {*a.get("learned", ())} - {a["lo"], a["hi"]}:
                out.append({a["name"]: [v] if a["kind"] == "list" else v})
    return out


def maker_shapes(schema):
    out = []
    for b in schema.build:
        args = schema.calls[b]["args"][1:]
        base = {}
        for a in args:
            own = a["kind"] == "list" and is_object(a)
            lo = bounds(a)[0]
            fresh = max(10**6, a["hi"] + 1) if own else lo
            base[a["name"]] = {"b": fresh, "k": [int(own)], "n": 1, "e": 0} if a["kind"] == "list" else lo
        out.append((b, base))
        for a in args:
            n = a["name"]
            if a["kind"] == "list" and a.get("options"):
                out += [(b, {**base, n: {**base[n], "b": o, "n": m}}) for o in range(len(a["options"])) for m in sorted({1, a["max_len"]})]
            elif a["kind"] == "list":
                more = {"k": [a["max_len"]]} if is_object(a) else {"m": a["hi"] - a["lo"] + 1}
                out.append((b, {**base, n: {**base[n], "n": a["max_len"], "e": 1, **more}}))
            elif a.get("options"):
                out += [(b, {**base, n: o}) for o in range(1, len(a["options"]))]
            elif not is_object(a) and a["hi"] > a["lo"]:
                out.append((b, {**base, n: a["hi"]}))
    return out


def default_step(schema, call, change=(), filled=False):
    seen, args = collections.Counter(), {}
    kinds = {a["of"] for a in schema.calls[call]["args"] if a["kind"] == "id"}
    for a in schema.calls[call]["args"]:
        lo, hi = bounds(a)
        if a["kind"] == "id":
            args[a["name"]] = min(hi, lo + seen[a["of"]])
            seen[a["of"]] += 1
        elif a["kind"] == "list":
            args[a["name"]] = [lo] if filled and not (is_object(a) and a["of"] in kinds) else []
        else:
            args[a["name"]] = lo
    return {"c": call, "a": {**args, **dict(change)}, "n": 1}


def probes(schema, build=False):
    out = []
    for n, c in schema.calls.items():
        if c.get("auto") or (n in schema.build) != build:
            continue
        p = []
        for a in c["args"]:
            if a["kind"] == "list":
                lens = sorted({1, min(4, a["max_len"])}) if is_object(a) else (1,)
                p.append([{"b": bounds(a)[0], "n": k, "e": 1} for k in lens])
            elif a["kind"] == "id":
                p.append([bounds(a)[0]])
            elif a.get("options"):
                p.append(list(range(len(a["options"]))))
            else:
                p.append(sorted(set(bounds(a))))
        base = [v[0] for v in p]
        out += [{"c": n, "a": dict(zip([a["name"] for a in c["args"]], q))} for q in [base, *([*base[:i], v, *base[i + 1:]] for i, l in enumerate(p) for v in l[1:])]]
    return out
