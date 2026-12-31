from __future__ import annotations

import argparse
import collections
import itertools
import json
import math
import os
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))

import take
from engine import COST_FIELDS, DEFAULT_BUDGET, TRY_SLACK, Budget, Engine, caller, in_turns, ran_well
from project import place
from steps import bound, bounds, default_step, finished, flat, is_object, maker_shapes, names, nodes, text, wait_steps

WAKE_FIELDS = [*COST_FIELDS, "refused", "with"]
WAKE_TRY_CAP, WAKE_PER_ASK = 1e9, 16
LONGEST_FORM, WRITTEN_OUT_STEPS = 40, 24
STARTING_REPEATS, STARTING_FORMS = 4, 4
# with 4,000 only 7 of 12 processes were busy, because a single form takes up to 5,800
TRIES_PER_TURN = 16000
MATCHED_STEPS, MATCHED_FORMS, WAKING_GAIN, HELD_COST_SHARE = 2, 8, 10, 0.9


def unlike(forms):
    return list({text(f): f for f in forms}.values())


def one_by_one(form):
    return [{**z, "n": 1} for z in form for _ in range(z.get("n", 1))] if sum(z.get("n", 1) for z in form) <= WRITTEN_OUT_STEPS else form


def written(steps):
    return [l for s in steps for l in (written([bound(b, 0, 0) for b in s["s"]]) if "s" in s else [s])]


def put(steps, i, step):
    return [*steps[:i], step, *steps[i + 1:]]


def as_costly(rows, built):
    cost, ran = built
    least = HELD_COST_SHARE * (min(cost, rows[0][0]) if ran else rows[0][0])
    return [r for r in rows if r[0] >= least]


def booked(a, finish):
    return [part["with"] for name in finish for part in a.get("whole", {}).get(name, {}).values() if "with" in part]


def because_of(a, call, finish):
    calls, wholes = a.get("calls", {}), booked(a, finish)
    return max(calls.get(call, {}).get("max", 0), *((w.get(call, 0) for w in wholes) if wholes else (calls.get(name, {}).get("max", 0) for name in finish)), 0)


def run_tries(engine, budget, step_lists, fields, max_try_cap, group, each=1):
    if not step_lists or budget.exhausted():
        return [None] * len(step_lists)
    share = lambda: budget.remaining_ins() / max(1, each)
    left_ins = share()
    max_workers = max(1, getattr(engine, "jobs", 1) // max(1, each))
    group = min(group, max(1, len(step_lists)))
    workers = min(max_workers, max(1, math.ceil(len(step_lists) / group)))
    if left_ins < math.inf:
        slack = min(TRY_SLACK, left_ins / 4)
        try_cap = min(max_try_cap, max(slack, (left_ins - slack) / max(1, group * workers)))
        if group * try_cap + slack > left_ins:
            group = max(1, int((left_ins - slack) // max(1, try_cap)))
        if group * try_cap + slack > left_ins:
            group = 1
            try_cap = max(1, min(max_try_cap, left_ins - slack))
    else:
        slack, try_cap = TRY_SLACK, max_try_cap
    try_cap = int(max(1, try_cap))
    chunks = [step_lists[i:i + group] for i in range(0, len(step_lists), group)]
    fit = max(1, int(left_ins // max(1, group * try_cap + slack))) if left_ins < math.inf else len(chunks)
    step = fit if left_ins < math.inf and fit < min(max_workers, len(chunks)) else max(1, len(chunks))
    out = []

    def run_chunk(chunk):
        prev_cap = math.inf
        while not budget.exhausted():
            left = share()
            sl = min(TRY_SLACK, left / 4) if left < math.inf else TRY_SLACK
            if left < math.inf and (left <= sl or left < 1):
                break
            tc = int(min(try_cap, max(1, (left - sl) / max(1, len(chunk))))) if left < math.inf else try_cap
            tries = [{"steps": full, "digest": "none", "only": fields, "max_ins": tc} for full in chunk]
            cap = min(len(tries) * tc + int(sl), int(left)) if left < math.inf else len(tries) * tc + int(sl)
            a = engine.ask({"steps": [], "digest": "none", "only": fields, "tries": tries}, cap)
            if a is not None:
                got = a.get("tries")
                return (list(got) + [None] * len(chunk))[:len(chunk)] if isinstance(got, list) else [None] * len(chunk)
            rem = share()
            if rem == math.inf or rem <= 2 * sl or cap <= rem or cap >= prev_cap:
                break
            prev_cap = cap
        return [None] * len(chunk)

    for i in range(0, len(chunks), step):
        if budget.exhausted():
            out += [None] * sum(len(c) for c in chunks[i:])
            break
        for res in engine.map(run_chunk, chunks[i:i + step], each):
            out += res
    return out


class Waker:
    def __init__(self, engine, budget):
        self.e, self.s, self.budget = engine, engine.schema, budget
        self.finish_names, self.reached, self.unreached, self.booked, self.brought = {s["c"] for s in self.s.finish}, set(), set(), set(), {}
        self.calls = sorted(n for n, c in self.s.calls.items() if n not in self.s.outside and n not in self.s.build and n not in self.s.settings and not c.get("auto") and n not in self.finish_names)
        self.maker = {self.s.calls[b]["args"][0]["of"]: b for b in reversed(self.s.build)}
        self.base_maker = {b: args for b, args in reversed(maker_shapes(self.s))}
        self.single = [default_step(self.s, n, ch, True) for n in self.calls for ch in ({}, *({a["name"]: k} for a in self.s.calls[n]["args"] if a.get("options") and a["kind"] != "list" for k in range(1, len(a["options"]))))]
        self.waits = [{**z, "n": 1} for z in wait_steps(self.s)]
        self.highs = [default_step(self.s, n, {a["name"]: a["hi"]}, True) for n in self.calls for a in self.s.calls[n]["args"] if a["kind"] == "int" and not a.get("options") and a["hi"] > a["lo"]]
        self.prefixes = unlike([*self.waits, *self.single, *self.highs])

    def _build_obj(self, of, num, made, building=()):
        if (of, num) in made or of not in self.maker or of in building:
            return []
        made.add((of, num))
        b, pre, args = self.maker[of], [], {}
        shape = self.base_maker.get(b, {})
        for a in self.s.calls[b]["args"][1:]:
            lo, hi = bounds(a)
            v = shape.get(a["name"], lo)
            if is_object(a):
                if a["kind"] != "list":
                    v = min(hi, lo + 1) if a["of"] == of and lo == num and hi > lo else lo
                    pre += self._build_obj(a["of"], v, made, (*building, of))
                elif a["of"] in self.s.owned or a["of"] == of:
                    v = []
                else:
                    v = [lo]
            elif a["kind"] == "list":
                v = v if isinstance(v, list) and all(type(x) is int for x in v) else [lo]
            elif type(v) is not int or not (lo <= v <= hi):
                v = lo
            args[a["name"]] = v
        return [*pre, {"c": b, "a": {self.s.calls[b]["args"][0]["name"]: num, **args}, "n": 1}]

    def with_makers(self, form):
        if not self.maker:
            return form
        made, pre = set(), []
        for z in form:
            for leaf in nodes(z):
                if "c" not in leaf:
                    continue
                if leaf["c"] in self.s.build:
                    first = self.s.calls[leaf["c"]]["args"][0]
                    v = leaf["a"].get(first["name"])
                    if type(v) is int:
                        made.add((first["of"], v))
                    continue
                for name, of, _ in self.s.objects[leaf["c"]]:
                    v = leaf["a"].get(name)
                    vals = v if isinstance(v, list) else (v,) if type(v) is int else ()
                    for num in vals:
                        if type(num) is int:
                            pre += self._build_obj(of, num, made)
        return [*pre, *form]

    def _score(self, a, full, call):
        if not a or not a.get("ok") or a.get("stopped") or a.get("odd"):
            return 0, 0, False
        steps = a.get("steps") or ()
        inside = {n for fn in self.finish_names for part in a.get("whole", {}).get(fn, {}).values() for n in part.get("with", ())}
        self.booked |= inside & {n for z in full for n in names(z)}
        if len(steps) < len(full) or not ran_well(self.s, steps[:len(full)]) or call in self.booked and call not in inside:
            return 0, 0, False
        if a.get("calls", {}).get(call, {}).get("max", 0):
            self.reached.add(call)
        elif call in self.unreached:
            return 0, 0, False
        return because_of(a, call, self.finish_names), sum(x.get("ins", 0) for x in steps) if booked(a, self.finish_names) else math.inf, True

    def _kind(self, step):
        return text([step["c"], *(step["a"].get(a["name"], 0) for a in self.s.calls[step["c"]]["args"] if a["kind"] == "choice")])

    def judged(self, forms, calls=None, each=1):
        if not forms or self.budget.exhausted():
            return [(0, 0, False)] * len(forms)
        prepared = [(finished(self.s, self.with_makers(f)), calls if isinstance(calls, str) else calls[i] if calls is not None else f[-1]["c"]) for i, f in enumerate(forms)]
        answers = run_tries(self.e, self.budget, [full for full, _ in prepared], WAKE_FIELDS, WAKE_TRY_CAP, WAKE_PER_ASK, each)
        out = [self._score(t, full, target) for (full, target), t in zip(prepared, answers)]
        for f, t, (*_, ran) in zip(forms, answers, out):
            if ran and len(f) == 1 and f[0]["c"] in self.calls:
                self.brought[self._kind(f[0])] = booked(t, self.finish_names)
        return [(max(0, cost - self._brought_by_others(f, target)), total, ran) for f, (_, target), (cost, total, ran) in zip(forms, prepared, out)]

    def _brought_by_others(self, form, call):
        others = [z for z in form if z["c"] != call and z["c"] in self.calls]
        return sum(z.get("n", 1) * max((w.get(call, 0) for w in self.brought.get(self._kind(z), ())), default=0) for z in others)

    def eval_forms(self, forms, calls=None, each=1):
        return [(cost, ran) for cost, _, ran in self.judged(forms, calls, each)]

    def working(self, rows, least=0):
        most = lambda cost, total: least and cost >= WAKING_GAIN * least if total == math.inf else cost >= total - cost
        return [(cost, f) for cost, total, f in rows if cost and most(cost, total)]

    def numbers(self, step):
        return [a for a in self.s.calls[step["c"]]["args"] if a["kind"] == "int" and not a.get("options")]

    def options(self, step):
        return [{**step["a"], a["name"]: k} for a in self.s.calls[step["c"]]["args"] if a.get("options") and a["kind"] != "list" for k in range(len(a["options"])) if k != step["a"].get(a["name"], 0)]

    def raised_numbers(self, step):
        return [a["name"] for a in self.numbers(step) if type(step["a"].get(a["name"])) is int and step["a"].get(a["name"], a["lo"]) != a["lo"]]

    def matched(self, form, old, reach=1, moving=None, optional=False, highest=True):
        more = sum(z.get("n", 1) for z in form) - sum(z.get("n", 1) for z in old)
        out = []
        for i, z in enumerate(form):
            if z["c"] not in self.calls:
                continue
            other = self.options(z) if reach > 1 or optional else []
            for a in self.numbers(z):
                if moving is not None and (z["c"], a["name"]) not in moving:
                    continue
                v = z["a"].get(a["name"], a["lo"])
                if type(v) is not int:
                    continue
                step = more or 1
                ways = [(z["a"], v + k * step) for k in range(1, reach + 1)]
                if other and (more or reach == 1):
                    ways += [(o, v + step) for o in other]
                if highest and reach == 1 and a["hi"] > v and v == a["lo"]:
                    ways.append((z["a"], a["hi"]))
                for base_a, w in ways:
                    if a["lo"] <= w <= a["hi"] and (w != v or base_a is not z["a"]):
                        out.append(put(form, i, {**z, "a": {**base_a, a["name"]: w}}))
        return out

    def normalize_step(self, step):
        c = step.get("c")
        if c not in self.calls and c not in self.s.build:
            return None
        n = step.get("n", 1)
        if type(n) is not int or n < 1:
            return None
        base = default_step(self.s, c, filled=True)["a"]
        raw = step.get("a", {})
        if not isinstance(raw, dict):
            return None
        args = {a["name"]: a for a in self.s.calls[c]["args"]}
        for k, v in raw.items():
            if k not in args or isinstance(v, dict) and args[k]["kind"] != "id":
                return None
            a = args[k]
            if isinstance(v, dict):
                base[k] = v
                continue
            lo, hi = bounds(a)
            if a["kind"] == "list":
                if not isinstance(v, list) or not all(type(x) is int and (lo <= x <= hi or is_object(a)) for x in v):
                    return None
                base[k] = list(v)
            elif type(v) is int and (lo <= v <= hi or is_object(a)):
                base[k] = v
            else:
                return None
        return {"c": c, "a": base, "n": n}

    def normalize_form(self, raw_steps):
        steps = written(raw_steps)
        if not steps or len(steps) > LONGEST_FORM or any("c" not in s for s in steps):
            return None
        norm = [self.normalize_step(z) for z in steps]
        return norm if all(norm) else None

    def _seed_forms(self, programs, dormant):
        cand, dormant_set = {}, set(dormant)
        for steps in programs:
            part = []
            for s in [*steps, None]:
                if s is None or self.finish_names and names(s) & self.finish_names:
                    if part and (f := self.normalize_form(part)) and any(z["c"] in dormant_set for z in f):
                        cand[text(f)] = f
                    part = []
                else:
                    part.append(s)
        out = collections.defaultdict(list)
        for whole in (False, True):
            tries = list({text([c, g]): (c, g) for f in cand.values() for c in dormant if c not in out and (at := next((i for i, z in enumerate(f) if z["c"] == c), None)) is not None for g in [f if whole else [*f[:at], {**f[at], "n": 1}]]}.values())
            tries.sort(key=lambda t: sum(z.get("n", 1) for z in t[1]))
            for (c, f), (cost, ran) in zip(tries, self.eval_forms([f for _, f in tries], calls=[c for c, _ in tries])):
                if ran:
                    out[c].append((cost, f))
        return {c: [f for _, f in sorted(l, key=lambda t: (-t[0], self._raised_count(t[1]), len(t[1])))[:STARTING_FORMS]] for c, l in out.items()}

    def shorter(self, form, call, each=1):
        (base_cost, ran), = self.eval_forms([form], call, each)
        if not ran:
            return None
        least = HELD_COST_SHARE * base_cost
        while len(form) > 1 and not self.budget.exhausted():
            cands = []
            for i in reversed(range(len(form))):
                if form[i]["c"] == call and sum(z["c"] == call for z in form) == 1:
                    continue
                cands.append(form[:i] + form[i + 1:])
                n = form[i].get("n", 1)
                for m in sorted({n // 2, n - 1} - {0}) if n > 1 else ():
                    cands.append(put(form, i, {**form[i], "n": m}))
            if not cands:
                break
            got = [(f, cost) for f, (cost, ok) in zip(cands, self.eval_forms(cands, call, each)) if ok and cost >= least]
            if not got:
                break
            form = got[0][0]
        return form

    def _raised_count(self, form):
        return sum(len(self.raised_numbers(z)) for z in form if z["c"] in self.calls)

    def _starters(self, need, awake, covered_ok=()):
        out = collections.defaultdict(dict)
        left = set(need)
        if len(left) > MATCHED_FORMS:
            awake_single = [x for x in self.single if x["c"] in awake]
            awake_modes = [x for x in self.prefixes if x["c"] in awake and not self.s.objects[x["c"]]]
            awake_highs = [x for x in self.highs if x["c"] in awake]
            awake_rest = [x for x in self.prefixes if x["c"] in awake]
            cov_single = [x for x in self.single if x["c"] in covered_ok]
            cov_prefs = [x for x in self.prefixes if x["c"] in covered_ok]
            cap = min(128, max(MATCHED_FORMS * 4, len(awake) + len(covered_ok) + len(self.waits) + len(awake_highs)))
            prefs = unlike([*self.waits, *in_turns(awake_modes, lambda x: x["c"]), *in_turns(awake_single, lambda x: x["c"]), *in_turns(awake_highs, lambda x: x["c"]), *in_turns(awake_rest, lambda x: x["c"]), *in_turns(cov_prefs, lambda x: x["c"]), *in_turns(self.prefixes, lambda x: x["c"])])[:cap]
            suffix_pool = unlike([*in_turns(awake_single, lambda x: x["c"]), *in_turns(cov_single, lambda x: x["c"]), *in_turns(self.single, lambda x: x["c"])])[:cap]
        else:
            prefs, suffix_pool = self.prefixes, self.single
        for n in range(1, STARTING_REPEATS + 1):
            if not left or self.budget.exhausted():
                break
            tries = [[{**x, "n": n}, z] for z in self.single if z["c"] in left for x in prefs if x["c"] != z["c"]]
            for f, (cost, ran) in zip(tries, self.eval_forms(tries, calls=[f[-1]["c"] for f in tries])):
                c = f[-1]["c"]
                if ran and len(out[c]) < STARTING_FORMS:
                    out[c].setdefault(text(f[0]), (cost, f))
                    if len(out[c]) >= STARTING_FORMS:
                        left.discard(c)
        if left and not self.budget.exhausted():
            suffix_tries = [[z, y] for z in self.single if z["c"] in left for y in suffix_pool if y["c"] != z["c"]]
            for f, (cost, ran) in zip(suffix_tries, self.eval_forms(suffix_tries, calls=[f[0]["c"] for f in suffix_tries])):
                c = f[0]["c"]
                if ran and len(out[c]) < STARTING_FORMS:
                    out[c].setdefault(text(f), (cost, f))
                    if len(out[c]) >= STARTING_FORMS:
                        left.discard(c)
        return {c: [f for _, f in sorted(have.values(), key=lambda t: (-t[0], self._raised_count(t[1]), len(t[1])))] for c, have in out.items() if have}

    def _relevant_seeds(self, call, awake, covered_ok=()):
        c_kinds = {of for _, of, _ in self.s.objects[call]}
        shared = [x for x in self.prefixes if x["c"] != call and x["c"] in awake and c_kinds and any(of in c_kinds for _, of, _ in self.s.objects[x["c"]])]
        modes = [x for x in self.prefixes if x["c"] != call and x["c"] in awake and not self.s.objects[x["c"]]]
        rest = [x for x in self.prefixes if x["c"] != call and x["c"] in awake]
        cov = [x for x in self.prefixes if x["c"] != call and x["c"] in covered_ok]
        ranked = unlike([
            *self.waits,
            *in_turns(shared, lambda x: x["c"]),
            *in_turns(modes, lambda x: x["c"]),
            *in_turns(rest, lambda x: x["c"]),
            *in_turns(cov, lambda x: x["c"]),
            *in_turns([x for x in self.prefixes if x["c"] != call], lambda x: x["c"]),
        ])
        z = default_step(self.s, call, filled=True)
        return [[x, z] for x in ranked[:MATCHED_FORMS]]

    def _share(self, parts):
        ins, seconds = self.budget.remaining_ins(), self.budget.remaining_s()
        return self.budget.phase("", ins=ins / parts if ins < math.inf else None, seconds=seconds / parts if seconds < math.inf else None)

    def _order(self, forms):
        return sorted(forms, key=lambda t: (t[1], -t[0]))

    def _state(self, call, forms, given=(), each=1):
        ranks = {text(f): (i, f) for i, f in reversed([(i, one_by_one(f)) for i, f in forms])}
        forms = [f for _, f in ranks.values()]
        rows = self.judged(forms, call, each)
        got = [(cost, total, f) for f, (cost, total, ran) in zip(forms, rows) if ran]
        done = [f for _, f in self.working(sorted(got, key=lambda t: -t[0]))]
        return {"call": call, "least": min((cost for cost, *_ in got), default=0), "open": self._order((0 if ran else -1, i, f) for (i, f), (*_, ran) in zip(ranks.values(), rows)), "seen": {hash(text(f)) for f in forms}, "tries": 0, "best": list(given) or None, "found": done[:1]}

    def _expand(self, x, each=1):
        call, least, seen, fresh = x["call"], x["least"], x["seen"], not x["least"]
        (level, _, old), *left = x["open"]
        longer = [f for f in unlike([*old[:i], z, *old[j:]] for i in range(len(old)) for j in ((i, i + 1) if old[i]["c"] != call else (i,)) for z in self.prefixes if z["c"] != call) if hash(text(f)) not in seen]
        res = self.judged(longer, call, each)
        seen = seen | {hash(text(f)) for f in longer}
        got = [(cost, total, 1, f) for f, (cost, total, ran) in zip(longer, res) if ran]
        for kind in (0, 1):
            matched = [g for g in unlike(g for f, (*_, ran) in zip(longer, res) if ran == kind for g in self.matched(f, old, optional=level < 0, highest=level < 0)) if hash(text(g)) not in seen]
            seen |= {hash(text(f)) for f in matched}
            got += [(cost, total, kind, f) for f, (cost, total, ran) in zip(matched, self.judged(matched, call, each)) if ran]
        got.sort(key=lambda t: (-t[0], self._raised_count(t[3]), len(t[3])))
        least = least or min((cost for cost, *_ in got), default=0)
        found = next(iter(self.working([(cost, total, f) for cost, total, _, f in got], least)), None)
        x = {**x, "least": least, "open": left, "seen": seen, "tries": x["tries"] + len(seen) - len(x["seen"])}
        first = found or fresh and not x["best"] and got and (got[0][0], got[0][3])
        if first:
            cost, form = first
            late = [[*form[:i], *form[i + 1:-1], {**z, "a": a}, form[-1]] for i, z in enumerate(form[:-1]) if z["c"] in self.calls and self.raised_numbers(z) for a in [z["a"], *self.options(z)]]
            x = {**x, "found" if found else "best": [form, *(f for f, (v, ran) in zip(late, self.eval_forms(late, call, each)) if ran and v >= HELD_COST_SHARE * cost)]}
        if found:
            return x
        kinds = {}
        for t in got:
            sig = t[2], text(sorted([z["c"], *(z["a"].get(a["name"], 0) for a in self.s.calls[z["c"]]["args"] if a["kind"] == "choice")] for z in t[3]))
            kinds.setdefault(sig, t)
        new = [(level + 1, i, f) for i, (*_, f) in enumerate(in_turns(kinds.values(), lambda t: t[2])[:MATCHED_FORMS])] if level + 1 < MATCHED_STEPS else []
        return {**x, "open": self._order([*left, *new])}

    def _turn(self, x, each):
        end = x["tries"] + TRIES_PER_TURN
        while x["open"] and not x["found"] and x["tries"] < end and not self.budget.exhausted():
            x = self._expand(x, each)
        return x

    def run(self, programs=(), known=(), covered=(), awake=()):
        if not self.calls or self.budget.exhausted():
            return []
        known_awake = set(awake) & set(self.calls)
        known_covered = (set(covered) & set(self.calls)) - known_awake
        already = {w["call"] for w in known if isinstance(w, dict) and w.get("call") in self.calls} | known_awake | (set() if self.finish_names else known_covered)
        probes = [[z] for z in self.single if z["c"] not in already]
        if not probes:
            return []
        probed_awake = {f[0]["c"] for f, (_, ran) in zip(probes, self.eval_forms(probes)) if ran}
        awake_calls = known_awake | probed_awake
        dormant = [c for c in self.calls if c not in awake_calls and c not in already]
        if not dormant or self.budget.exhausted():
            return []
        self.unreached = set(dormant) if self.finish_names and self.reached & probed_awake else set()
        self.eval_forms([[z] for z in self.single if self.finish_names and z["c"] in already])
        with self._share(1 + len(dormant)):
            seeded = self._seed_forms(programs, dormant)
        starters = self._starters(dormant, awake_calls, known_covered)
        still_asleep = [c for c in dormant if c not in starters]
        rel_seeds = {c: self._relevant_seeds(c, awake_calls, known_covered) for c in still_asleep}
        woken_forms = collections.defaultdict(list, {c: list(fs) for c, fs in (*starters.items(), *seeded.items())})
        ends = {c: default_step(self.s, c, filled=True) for c in dormant}
        pairs = {c: [*rel_seeds.get(c, ()), *([default_step(self.s, n, filled=True), ends[c]] for n in self.calls if n != c)] for c in dormant}
        repeated = {c: [[{**x, "n": n}, ends[c]] for n in range(2, STARTING_REPEATS + 1) for x in in_turns(self.prefixes, lambda x: x["c"]) if x["c"] != c] for c in still_asleep}
        working = set()
        with self._share(1 + 1 / len(dormant)):
            states, solved = self.e.map(lambda c: self._state(c, [(i, f) for some in (starters.get(c, ()), pairs[c], repeated.get(c, ())) for i, f in enumerate(some)], seeded.get(c, ()), self.e.jobs), dormant), set()
            while states:
                for x in states:
                    if x["found"]:
                        solved.add(x["call"])
                        working.add(x["call"])
                        woken_forms[x["call"]] = [*x["found"], *(x["best"] or ())]
                        self.e.log(f"waking: {x['call']} works after {x['tries']:,} tries, spent {self.e.spent:.3g}")
                    elif x["best"] and not woken_forms[x["call"]]:
                        woken_forms[x["call"]] = x["best"]
                        solved.add(x["call"])
                states = [x for x in states if x["open"] and not x["found"]] if not self.budget.exhausted() else []
                states.sort(key=lambda x: x["tries"])
                some, states = states[:self.e.jobs], states[self.e.jobs:]
                if some:
                    with self._share(1 + len(states) / len(some)):
                        states += self.e.map(lambda x: self._turn(x, len(some)), some, self.e.jobs // len(some))
        unwoken = [c for c in still_asleep if not woken_forms[c]]
        if unwoken and not self.budget.exhausted():
            trailers = unlike([*in_turns([z for z in self.single if z["c"] in awake_calls], lambda z: z["c"]), *in_turns([z for z in self.single if z["c"] in known_covered], lambda z: z["c"])])[:MATCHED_FORMS] or in_turns(self.single, lambda z: z["c"])[:MATCHED_FORMS]
            triples = [(c, [*f, y]) for c in unwoken for f in rel_seeds.get(c, ())[:MATCHED_FORMS] for y in trailers if y["c"] != c]
            for (c, f), (cost, ran) in zip(triples, self.eval_forms([f for _, f in triples], calls=[c for c, _ in triples])):
                if ran and len(woken_forms[c]) < STARTING_FORMS:
                    woken_forms[c].append(f)
        results = []
        for c in sorted(dormant, key=lambda c: c not in working):
            if not woken_forms[c]:
                continue
            kept = []
            for f in unlike(woken_forms[c])[:STARTING_FORMS * 2]:
                short = f if self.budget.exhausted() else (self.shorter(f, c) or f)
                kept.append(self.with_makers(short))
            kept = unlike(kept)[:STARTING_FORMS]
            scores = self.eval_forms(kept, calls=c) if kept and not self.budget.exhausted() else [(0, True)] * len(kept)
            rows = sorted(
                ((cost, f) for f, (cost, ran) in zip(kept, scores) if ran or self.budget.exhausted()),
                key=lambda t: (-t[0], self._raised_count(t[1]), len(t[1])),
            )
            if rows and rows[0][0] > 0:
                rows = as_costly(rows, scores[0] if c in working else (0, False))
            for cost, f in rows[:STARTING_FORMS if c in solved else 1]:
                moving = sorted({(z["c"], name) for z in f if z["c"] in self.calls for name in self.raised_numbers(z)})
                results.append({"call": c, "cost": int(cost), "program": {"steps": f}, **({"moving": [list(m) for m in moving]} if moving else {})})
        return results


def wake(engine, budget, programs=(), known=(), covered=(), awake=()):
    return Waker(engine, budget).run(programs, known, covered, awake)


def main():
    ap = argparse.ArgumentParser(prog="wake")
    ap.add_argument("component", help="name of the adapter")
    ap.add_argument("results", nargs="*", help="results or memory (.jsonl) files to seed from")
    ap.add_argument("--adapter", help="folder of a worker that is built already")
    ap.add_argument("--from-cost", type=float, default=take.LEAST_SAVED_COST, help="minimum claim to treat a call as already covered")
    ap.add_argument("--budget", type=float, default=0.2 * DEFAULT_BUDGET, help="instructions to spend")
    ap.add_argument("--jobs", type=int, default=min(16, os.cpu_count() or 1), help="processes")
    ap.add_argument("--out", required=True, help="file for the results")
    a = ap.parse_args()
    e = Engine(Path(a.adapter) if a.adapter else place("out") / a.component, a.budget, a.jobs, record=False)
    try:
        finds, _ = take.read_memory_inputs(f for f in a.results if f.endswith(".jsonl"))
        files = [finds, *(json.loads(Path(f).read_text()) for f in a.results if not f.endswith(".jsonl"))]
        programs = [flat(r["program"]["steps"]) for f in files if isinstance(f, dict) for r in (*f.get("results", ()), *f.get("variants", ())) if (r.get("program") or {}).get("steps")]
        known = [r for f in files if isinstance(f, dict) for r in f.get("woken", ()) if (r.get("program") or {}).get("steps")]
        covered, awake = set(), set()
        for f in files:
            if not isinstance(f, dict):
                continue
            for r in f.get("results", ()):
                if r.get("claim", 0) >= a.from_cost and ":" in r.get("target", ""):
                    c = caller(r["target"].split(":", 1)[1])
                    covered.add(c)
                    steps = (r.get("program") or {}).get("steps")
                    if steps and sum(z.get("c") not in e.schema.build for z in flat(steps)) == 1:
                        awake.add(c)
        ctl = Budget(e, max_ins=a.budget, phases=("wake",))
        with ctl.phase("wake", ins=a.budget):
            woken = wake(e, ctl, programs, known=known, covered=covered, awake=awake)
        print(ctl.summary())
        Path(a.out).write_text(json.dumps({"component": e.schema.raw["component"], "seed": 0, "woken": woken}))
    finally:
        e.close()


if __name__ == "__main__":
    main()
