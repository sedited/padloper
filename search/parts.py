from __future__ import annotations

import collections
import functools
import heapq
import itertools
import math
import random

import wake
from engine import in_turns, ran_well
from steps import bounds, deeper, default_step, finished, names, text

PART_FIELDS = [*wake.WAKE_FIELDS, "sent"]
REPEAT_COUNTS, ROUGH_REPEATS, MIDDLE_REPEATS, RATE_REPEATS = (1, 2, 3, 4, 6, 8, 12, 16, 24, 32, 48, 64, 128, 256), 64, 1024, 3
PART_TRY_CAP, PARTS_PER_ASK = 3e9, 24
LOOKING_BUDGET, BEAM_WIDTH, FORMS_LOOKED_AT = 2e11, 4, 240
KINDS_FOLLOWED, LATEST_FORMS, LEAST_STEP_GAIN, MENDING_GAIN, EQUAL_VALUE_SHARE = 3, 3, 1.005, 1.1, 0.95
MIX_SEED_SHARE, MIX_FRONT_SHARE, MIX_ENDING_SHARE = 0.15, 0.15, 0.28
DROPPED_STEPS, PAIRWISE_FORM_LENGTH, NUMBER_REACH, RAISERS_PER_METER, MIXED_PARTS = 3, 14, 3, 3, 3
GROUP_REPEATS, GROUP_TRY_CAP, GROUP_TIME_SHARE = ((16, 64), (4, 16)), 1e9, 0.7
SETUPS_DRAWN, OBJECTS_DRAWN, STARTS_PER_CALL, MOST_STARTS, GROUPS_COMPARED, MOST_WAYS = 128, 3, 3, 64, 48, 32
# 46,000 tries took one process 34 seconds
MOST_PAIRS = 60_000
# 198,000 tries took 16 processes 17 seconds
MOST_TRIES = 250_000
FRONT_HEIGHTS, USUAL_FRONT_HEIGHT = (0.5, 0.75, 0.9, 0.97, 0.995), 0.97


def fewer(n):
    return sorted({m for k in range(n.bit_length()) for m in (2 ** k, 3 * 2 ** k) if m < n} | {n})


class Parts:
    def __init__(self, engine, budget, waker):
        self.e, self.s, self.budget, self.waker = engine, engine.schema, budget, waker
        self.front, self.times, self.joined, self.moving = [], REPEAT_COUNTS, set(), set()
        self.near = wake.unlike([*waker.single, *({**z, "a": {**z["a"], a["name"]: v}} for z in waker.single for a in waker.numbers(z) for v in (a["lo"] + 1, a["lo"] + 2) if v <= a["hi"])])

    def _cap(self):
        left = self.budget.remaining_ins()
        return min(int(PART_TRY_CAP), int(left)) if left < math.inf else int(PART_TRY_CAP)

    def work(self, a):
        if not a or not a.get("ok") or a.get("stopped") or a.get("odd"):
            return 0, 0
        steps = a.get("steps") or ()
        if not steps or not ran_well(self.s, steps):
            return 0, 0
        return sum(s.get("ins", 0) for s in steps), sum(s.get("sent", 0) for s in steps)

    def value(self, a, call=None):
        ins, sent = self.work(a)
        if not sent:
            return 0, 0
        cost = max((a.get("calls", {}).get(n, {}).get("max", 0) for n in (call, *self.waker.finish_names)), default=0) if call else ins
        return ins / sent, cost

    def values(self, forms, cost=PART_TRY_CAP, group=PARTS_PER_ASK, call=None, front=None, each=1, read=None, fields=PART_FIELDS):
        read = read or functools.partial(self.value, call=call)
        if not forms or self.budget.exhausted():
            return [(0, 0)] * len(forms)
        base = self.front if front is None else front
        step_lists = [finished(self.s, self.waker.with_makers([*base, *f])) for f in forms]
        return [read(t) for t in wake.run_tries(self.e, self.budget, step_lists, fields, cost, group, each)]

    def often(self, forms):
        if not forms or self.budget.exhausted():
            return [(0, 1, 1)] * len(forms)
        got = self.values([[{"n": n, "s": f}] for f in forms for n in self.times])
        rows = [[(v, n) for (v, _), n in zip(got[i * len(self.times):], self.times)] for i in range(len(forms))]
        return [(*max(row), next(n for v, n in row if v >= EQUAL_VALUE_SHARE * max(row)[0])) for row in rows]

    def turns(self, programs):
        out, fin = {}, self.waker.finish_names
        for steps in programs:
            some = []
            for s in [*steps, *self.s.finish]:
                if not (fin & names(s)):
                    some.append(s)
                    continue
                for raw in (some, [*some, *(x for x in s.get("s", ()) if not (fin & names(x)))]):
                    if f := self.waker.normalize_form(raw):
                        out[text(f)] = f
                some = []
        return list(out.values())

    def simpler(self, form, call):
        form = wake.one_by_one(form)
        (_, whole), = self.values([form], call=call)
        while whole and len(form) > 1 and not self.budget.exhausted():
            for k, other in [(k, False) for k in range(DROPPED_STEPS, 0, -1)] + [(k, True) for k in (2, 1) if len(form) <= PAIRWISE_FORM_LENGTH]:
                cut = wake.unlike([z for i, z in enumerate(form) if i not in some] for some in itertools.combinations(range(len(form) - 1), k))
                cut = wake.unlike(wake.put(f, i, z) for f in cut for i in range(len(f) - 1) for z in self.near) if other else cut
                got = [(v, ins, f) for f, (v, ins) in zip(cut, self.values(cut, call=call)) if ins and ins >= wake.HELD_COST_SHARE * whole]
                if got:
                    most = max(ins for _, ins, _ in got)
                    whole = most if most > 2 * whole else whole
                    form = max((x for x in got if x[1] >= wake.HELD_COST_SHARE * whole), key=lambda x: x[0])[2]
                    break
            else:
                break
        return form

    def changed(self, form):
        single = self.waker.single
        out = [[*form[:i], z, *form[i:]] for i in range(len(form) + 1) for z in single]
        out += [form[:i] + form[i + 1:] for i in range(len(form)) if len(form) > 1]
        out += [wake.put(form, i, z) for i in range(len(form)) for z in single]
        out += [wake.put(form, i, {**z, "n": n}) for i, z in enumerate(form) for cur in [z.get("n", 1)] for n in {cur * 2, cur + 1, cur - 1, cur // 2} - {0, cur}]
        for i, z in enumerate(form):
            for a in self.s.calls[z["c"]]["args"]:
                lo, hi = bounds(a)
                if a["kind"] == "id":
                    v = z["a"].get(a["name"], lo)
                    nv = {**v, "b": v.get("b", lo) + 1} if isinstance(v, dict) else (v + 1 if type(v) is int and v + 1 <= hi else None)
                    if nv is not None:
                        other = {**z, "n": 1, "a": {**z["a"], a["name"]: nv}}
                        out += [wake.put(form, i, {**other, "n": z.get("n", 1)}), [*form[:i], other, *form[i:]], [*form[:i + 1], other, *form[i + 1:]]]
                elif a["kind"] in ("int", "choice"):
                    v = z["a"].get(a["name"], lo)
                    if type(v) is int:
                        out += [wake.put(form, i, {**z, "a": {**z["a"], a["name"]: w}}) for w in (range(lo, hi + 1) if a.get("options") else {lo, lo + 1, v - 1, v + 1, v * 2}) if lo <= w <= hi and w != v]
        return wake.unlike(out + [[*form[:i], form[i + 1], form[i], *form[i + 2:]] for i in range(len(form) - 1)])

    def mended(self, form):
        return [wake.put(form, i, {**z, "a": {**z["a"], a["name"]: v + d}}) for i, z in enumerate(form) for a in self.waker.numbers(z) for v in [z["a"].get(a["name"], a["lo"])] if type(v) is int for d in range(-NUMBER_REACH, NUMBER_REACH + 1) if d and a["lo"] <= v + d <= a["hi"]]

    def step(self, front, seen, path):
        if self.budget.exhausted():
            return 0
        tries = list({text(f): (n, f, old) for _, n, old in front for f in self.changed(old) if text(f) not in seen}.values())
        if not tries:
            return 0
        one = self.values([[{"n": 1, "s": f}] for _, f, _ in tries])
        more = list({text(g): (n, g) for (n, f, old), a in zip(tries, one) if not a[0] and any(z["c"] in self.joined for z in f) for g in self.waker.matched(f, old, reach=NUMBER_REACH, moving=self.moving, optional=True) if text(g) not in seen}.values())
        one += self.values([[{"n": 1, "s": f}] for _, f in more])
        tries = [(n, f) for n, f, _ in tries] + more
        seen |= {text(f) for _, f in tries}
        many_q = [[{"n": n, "s": f}] for (n, f), a in zip(tries, one) if n > 1 and a[0]]
        more_it = iter(self.values(many_q)) if many_q else iter(())
        many = [next(more_it) if n > 1 and a[0] else a for (n, _), a in zip(tries, one)]
        got = [(max(a[0], b[0]), f) for (_, f), a, b in zip(tries, one, many)]
        if not self.budget.exhausted() and max((v for v, _ in got), default=0) < MENDING_GAIN * path[-1][0]:
            m_more = wake.unlike(g for (_, f), a in zip(tries, one) if not a[0] and not any(z["c"] in self.joined for z in f) for g in self.mended(f))
            got += [(v, f) for f, (v, _) in zip(m_more, self.values([[{"n": 1, "s": f}] for f in m_more]))]
        most = max((ins for _, ins in one), default=0)
        got = [f for v, f in sorted(got, key=lambda x: -x[0])[:max(BEAM_WIDTH ** 2, min(FORMS_LOOKED_AT, int(LOOKING_BUDGET / max(1, most * sum(self.times)))))] if v]
        new = {}
        for (v, n, fewer), f in sorted(zip(self.often(got), got), key=lambda x: -x[0][0]):
            if v:
                new.setdefault(round(v), (v, n, f, fewer))
        new = list(new.values())[:BEAM_WIDTH]
        gain = new[0][0] / path[-1][0] if new and path[-1][0] else 0
        if gain > LEAST_STEP_GAIN:
            path.append(new[0][:3])
            front[:] = sorted([*((v, fewer, f) for v, _, f, fewer in new), *front], key=lambda x: -x[0])[:BEAM_WIDTH]
        return gain

    def wide(self, value, n, form, most):
        out = [[{"n": n, "s": form}]]
        for ways in (lambda: [[{"n": k, "s": f}, *out[-1]] for f in self.changed(form) for k in REPEAT_COUNTS], lambda: [[{"n": 2 ** k, "s": [*[deeper(s, 0, wrap_empty=True) for s in out[-1]], z]}] for z in self.waker.single for k in range(13)]):
            if self.budget.exhausted():
                break
            tries = ways()
            got = [(ins, f) for f, (v, ins) in zip(tries, self.values(tries, most, 6)) if v >= EQUAL_VALUE_SHARE * value]
            if got:
                out.append(max(got, key=lambda x: x[0])[1])
        return out

    def shift(self, front, step, n=2 * RATE_REPEATS):
        cap = self._cap()
        if cap < 1 or self.budget.exhausted():
            return None
        seq = self.waker.with_makers([*front, {**step, "n": n}])
        full = finished(self.s, seq)
        a = self.e.ask({"steps": full, "digest": "none", "only": [*PART_FIELDS, "meters"]}, cap)
        if not a or not a.get("ok") or a.get("stopped") or a.get("odd"):
            return None
        steps = a.get("steps") or ()
        if len(steps) < len(full) or not ran_well(self.s, steps):
            return None
        idx = len(seq) - 1
        after, before = steps[idx].get("meters", {}), steps[idx - 1].get("meters", {}) if idx > 0 else {}
        return {m: (after.get(m, 0) - before.get(m, 0)) / n for m in self.s.maxima}

    def reach(self, step, most):
        n = max(1, int(most))
        while n > 1 and not self.budget.exhausted() and not self.shift([], step, n):
            n = n * 7 // 8
        return n

    def raised(self):
        if not self.s.maxima or self.budget.exhausted():
            return []
        moves, most, out = self.e.map(lambda z: self.shift([], z), self.near), self.s.maxima, []
        for m in most:
            if self.budget.exhausted():
                break
            up = sorted(((d[m] / sum(v for v in d.values() if v > 0), bool(self.waker.numbers(self.near[i])), i) for i, d in enumerate(moves) if d and d[m] > 0 and d[m] / most[m] >= max(v / most[k] for k, v in d.items())), reverse=True)
            up = in_turns(up, lambda t: self.near[t[-1]]["c"])[:RAISERS_PER_METER]
            for z, full in self.e.map(lambda t: (self.near[t[-1]], self.reach(self.near[t[-1]], most[m] / moves[t[-1]][m])), up):
                if self.budget.exhausted():
                    break
                half = [{**z, "n": max(1, full // 2)}]
                back = [(x, d) for x, d in zip(self.near, self.e.map(lambda x: self.shift(half, x), self.near)) if d]
                if any(d[m] < 0 for _, d in back):
                    out.append((m, z, full, back))
        return list({text([m, full, self.waker.numbers(z) and z["c"], [[x, d] for x, d in back]]): (m, z, full, back) for m, z, full, back in reversed(out)}.values())[::-1]

    def level(self, back, m):
        whole = [(z, round(d[m])) for z, d in back if d[m] == round(d[m]) and d[m]]
        ups, downs = [(z, v) for z, v in whole if v > 0], [(z, -v) for z, v in whole if v < 0]
        still = [[z] for z, d in back if not d[m]]
        still += [[a, {**b, "n": v // w}] for a, v in ups for b, w in downs if not v % w]
        return still + [[{**a, "n": w // v}, b] for a, v in ups for b, w in downs if w > v and not w % v]

    def fronts(self, z, full):
        out = []
        for n in sorted({max(1, int(full * f)) for f in FRONT_HEIGHTS}):
            out += [[{**z, "n": n}]] + [[{**z, "n": n, "a": {**z["a"], a["name"]: n - k}}] for a in self.waker.numbers(z) for k in range(-1, NUMBER_REACH + 2) if a["lo"] <= n - k <= a["hi"]]
        return out

    def behind(self):
        every = []
        for m, z, full, back in self.raised():
            if self.budget.exhausted():
                break
            fronts, parts = self.fronts(z, full), self.level(back, m)
            some = [f for f in fronts if f[0]["n"] == max(1, int(full * USUAL_FRONT_HEIGHT))]
            rough = [(v, front, p) for front in some for p, (v, _) in zip(parts, self.values([[{"n": ROUGH_REPEATS, "s": p}] for p in parts], front=front))]
            for front in some:
                if self.budget.exhausted():
                    break
                best = [p for v, f, p in sorted(rough, key=lambda x: -x[0]) if v and f is front][:BEAM_WIDTH ** 2]
                every += [(v, front, p, (z, full), [(int(-d[m]), x, m) for x, d in back if d[m] < 0 and d[m] == round(d[m])]) for p, (v, _) in zip(best, self.values([[{"n": MIDDLE_REPEATS, "s": p}] for p in best], front=front))]
        front = []
        for x in sorted(every, key=lambda x: -x[0]):
            if x[0] and len(front) < BEAM_WIDTH and round(x[0]) not in {round(y[0]) for y in front}:
                front.append(x)
        ways = [(f, x[2], x[4]) for x in front for f in self.fronts(*x[3])]
        return max(((v, *w) for w, (v, _) in zip(ways, self.values([[*f, {"n": MIDDLE_REPEATS, "s": p}] for f, p, _ in ways]))), key=lambda x: x[0], default=(0,))

    def grown(self, make, most, n=MIDDLE_REPEATS):
        step = n
        best = 0
        while step and not self.budget.exhausted():
            got = [(v, n + step * (k + 1)) for k, (v, _) in enumerate(self.values([make(n + step * k) for k in (1, 2, 3)], most, 1))]
            v, k = max(got)
            if v > best:
                best, n, step = v, k, step * 2
            else:
                step //= 4
        return make(n)

    def used(self, steps):
        cap = self._cap()
        if cap < 1 or self.budget.exhausted():
            return None
        a = self.e.ask({"steps": finished(self.s, self.waker.with_makers(steps)), "digest": "none", "only": [*PART_FIELDS, "room"]}, cap)
        if not a or not self.value(a)[0]:
            return None
        return {"ins": sum(s["ins"] for s in a["steps"]), "sent": sum(s["sent"] for s in a["steps"]), **{k: v[0] for k, v in a["steps"][-1].get("room", {}).items()}}

    def rate(self, make, n):
        a, b = self.used(make(n)), self.used(make(2 * n))
        return {k: (b[k] - a[k]) / n for k in b if k in a} if a and b else None

    def mixed(self, front, form, clear, most, found, seeds):
        if self.budget.exhausted():
            return
        base, high = [*front, {"n": MIDDLE_REPEATS, "s": form}], front[0]["n"]
        clear = [(k, x) for (k, x, m), d in zip(clear, self.e.map(lambda t: self.shift(base, t[1], 1), clear)) if d and d[m] == -k and k > 0]
        ends = [
            [{**x, "n": high // k}, *rest]
            for k, x in clear if high >= k
            for rest in ([[]] if not high % k else [[{**y, "n": high % k // w}] for w, y in clear if high % k >= w and not high % k % w])
        ]
        got = [(v, i) for i, (v, _) in enumerate(self.values([[*base, *end] for end in ends])) if v]
        give = self.rate(lambda n: [*front, {"n": n, "s": form}], MIDDLE_REPEATS)
        if not got or not give or self.budget.exhausted():
            return
        clear = ends[max(got)[1]]
        base += clear
        setups = wake.unlike([*f[:-1], default_step(self.s, f[-1]["c"], filled=True)] for f in in_turns(seeds, lambda f: f[-1]["c"])[:BEAM_WIDTH * 2] if f)
        tries = []
        for setup in setups:
            if self.budget.exhausted():
                break
            ready = [*base, *setup[:-1]]
            back = [(z, d) for z, d in zip(self.near, self.e.map(lambda z: self.shift(ready, z, 1), self.near)) if d]
            for m in sorted({m for _, d in back for m in d if d[m] < 0}):
                tries += [(setup[:-1], p) for p in self.level(back, m) if any(z["c"] == setup[-1]["c"] for z in p)]
        rates = self.e.map(lambda t: self.rate(lambda n: [*base, *t[0], {"n": n, "s": t[1]}], RATE_REPEATS), tries)
        best = []
        for (setup, p), take in zip(tries, rates):
            for k in take or ():
                if k not in ("ins", "sent") and give.get(k, 0) < 0 < take[k]:
                    share = -give[k] / take[k]
                    best.append(((give["ins"] + share * take["ins"]) / (give["sent"] + share * take["sent"]), share, setup, p))
        first = {}
        for x in sorted(best, key=lambda x: -x[0]):
            first.setdefault(text(x[3]), x)
        for v, share, setup, p in list(first.values())[:MIXED_PARTS]:
            if self.budget.exhausted():
                break
            found([p], [self.grown(lambda n: [*front, {"n": n, "s": form}, *clear, *setup, {"n": max(1, int(n * share)), "s": p}], most)])

    def climbed(self, live, climb_s=None):
        every = list(live)
        with self.budget.phase("", seconds=climb_s):
            while live and not self.budget.exhausted():
                now = max(live, key=lambda x: (x[0], x[3][-1][0]))
                self.front, self.times = now[4:]
                now[0] = self.step(*now[1:4])
                if now[0] <= LEAST_STEP_GAIN:
                    live.remove(now)
        self.front, self.times = [], REPEAT_COUNTS
        return [(path, front) for *_, path, front, _ in sorted(every, key=lambda x: -x[3][-1][0])[:KINDS_FOLLOWED]]

    def search(self, programs, most, found, woken=()):
        mix_s = self.budget.remaining_s()
        if self.budget.exhausted() or mix_s <= 0:
            return
        woken_items = [(w.get("call"), f) for w in woken if (steps := (w.get("program") or {}).get("steps")) for f in [self.waker.normalize_form(steps)] if f]
        woken_forms = [f for _, f in woken_items]
        call_of = {text(f): c for c, f in woken_items if c in self.waker.calls}
        raw_turns = in_turns(self.turns(programs), lambda f: f[-1]["c"])[:BEAM_WIDTH * 4]
        short_turns = []
        if raw_turns and not self.budget.exhausted():
            with self.budget.phase("", seconds=MIX_SEED_SHARE * mix_s if mix_s < math.inf else None):
                short_turns = [f for f in self.e.map(lambda p: None if self.budget.exhausted() else self.waker.shorter(p, p[-1]["c"]), raw_turns) if f]
        covered = {call_of.get(text(f), f[-1]["c"]) for f in (*woken_forms, *short_turns)}
        singles = [[z] for z in self.waker.single if z["c"] not in covered]
        seeds = wake.unlike([*woken_forms, *short_turns, *singles])
        deep, *way = (0,)
        if self.s.maxima and not self.budget.exhausted():
            with self.budget.phase("", seconds=MIX_FRONT_SHARE * mix_s if mix_s < math.inf else None):
                deep, *way = self.behind()
        self.joined = {w["call"] for w in woken if w.get("call") in self.waker.calls}
        self.moving = {tuple(m) for w in woken for m in w.get("moving", ())} | {(z["c"], name) for f in woken_forms for z in f if z["c"] in self.waker.calls for name in self.waker.raised_numbers(z)}
        beam_s = max(0.0, self.budget.remaining_s() - MIX_ENDING_SHARE * mix_s) if mix_s < math.inf else None
        live = []
        with self.budget.phase("", seconds=beam_s):
            kinds = collections.defaultdict(list)
            for (v, *_), f in sorted(zip(self.often(seeds), seeds), key=lambda x: -x[0][0]):
                c = call_of.get(text(f), f[-1]["c"])
                if v and len(kinds[c]) < (wake.STARTING_FORMS if c in self.joined else BEAM_WIDTH):
                    kinds[c].append(f)
            firsts = [(c, wake.unlike([*l, *(self.simpler(f, c) for f in l)])) for c, l in sorted(kinds.items(), key=lambda t: t[0] not in self.joined)[:2 * KINDS_FOLLOWED] for l in ([[f] for f in l] if c in self.joined else [l[:1]])]
            live = [[float("inf"), [(deep, MIDDLE_REPEATS, way[1])], set(), [(deep, MIDDLE_REPEATS, way[1])], way[0], (MIDDLE_REPEATS, 2 * MIDDLE_REPEATS)]] if deep else []
            for c, l in firsts:
                if self.budget.exhausted():
                    break
                front = sorted(((v, n, f) for (v, n, _), f in zip(self.often(l), l) if v), key=lambda x: -x[0])[:BEAM_WIDTH]
                if front:
                    live.append([float("inf"), front, set(), front[:1], [], REPEAT_COUNTS])
            top = self.climbed(live)
        for path, front in top:
            forms, form = [f for _, _, f in path], path[-1][2]
            if front:
                found(forms, [[*front, {"n": MIDDLE_REPEATS, "s": form}]])
            else:
                found(forms, [[{"n": n, "s": f}] for _, n, f in reversed(path[-LATEST_FORMS:])])
        for idx, (path, front) in enumerate(top):
            if self.budget.exhausted():
                break
            rem = self.budget.remaining_s()
            slice_s = rem / (len(top) - idx) if rem < math.inf else None
            forms, form = [f for _, _, f in path], path[-1][2]
            with self.budget.phase("", seconds=slice_s):
                if front:
                    with self.budget.phase("", seconds=slice_s / 2 if slice_s is not None else None):
                        self.mixed(front, form, way[2], most, found, seeds)
                    if not self.budget.exhausted():
                        found(forms, [self.grown(lambda n: [*front, {"n": n, "s": form}], most)])
                else:
                    found(forms, self.wide(*path[-1], most))

    def lasting(self, front, form, times=REPEAT_COUNTS):
        return max((v, n) for (v, _), n in zip(self.values([[*front, {"n": n, "s": form}] for n in times]), times))

    def ways(self, call):
        return {a["name"]: [*range(len(a["options"]))] if a.get("options") else sorted({a["lo"], a["hi"], *a.get("learned", ())}) for a in self.s.calls[call]["args"] if a["kind"] != "list" and (a.get("options") or a["kind"] == "int")}

    def every(self):
        out = []
        for c in (c for c in self.waker.calls if not self.s.calls[c].get("auto")):
            ways = self.ways(c)
            some = [dict(zip(ways, v)) for v in itertools.product(*ways.values())] if math.prod(map(len, ways.values())) <= MOST_WAYS else [{}, *({name: v} for name, l in ways.items() for v in l[1:])]
            out += [{"c": c, "a": a, "n": 1} for a in some]
        return out

    def growth(self, programs, repeats):
        def run(some, n):
            return self.values([[*front, {"n": n, "s": form}] for front, form in some], GROUP_TRY_CAP, read=self.work)
        out, open_ = [(0, 0)] * len(programs), range(len(programs))
        for low, high in repeats:
            many = dict(zip(open_, run([programs[i] for i in open_], high)))
            ran = [i for i in open_ if many[i][0]]
            for i, (ins, sent) in zip(ran, run([programs[i] for i in ran], low)):
                work, size = many[i][0] - ins, many[i][1] - sent
                out[i] = (work / (high - low), work / size if size >= high - low else 0) if ins else (0, 0)
            open_ = [i for i in open_ if not many[i][0]]
        return out

    def possible(self, front, forms):
        ran = lambda a: (bool(a and a.get("ok") and not any(s.get("skipped") for s in (a.get("steps") or ())[:-1]) and not any(s.get("refused") for s in a.get("steps") or ())),)
        return [f for f, (ok, *_) in zip(forms, self.values(forms, GROUP_TRY_CAP, front=front, read=ran)) if ok]

    def drawn(self, r, call):
        out = {}
        for a in self.s.calls[call]["args"]:
            if a.get("options") and a["kind"] != "list":
                out[a["name"]] = r.randrange(len(a["options"]))
            elif a["kind"] == "id":
                out[a["name"]] = min(a["hi"], a["lo"] + r.randrange(OBJECTS_DRAWN))
            elif a["kind"] == "int":
                out[a["name"]] = r.choice((a["lo"], a["hi"], a["lo"] + int(math.exp(r.uniform(0, math.log(a["hi"] - a["lo"] + 1)))) - 1, *a.get("learned", ())))
        return {"c": call, "a": out, "n": 1}

    def starts(self, r):
        calls, one = [c for c in self.waker.calls if not self.s.calls[c].get("auto")], self.every()
        setups = one if len(one) ** 2 <= MOST_PAIRS else r.sample(one, max(1, MOST_PAIRS // len(one)))
        wide = [c for c in calls if len(l := self.ways(c)) > 1 and math.prod(map(len, l.values())) > MOST_WAYS]
        if len(setups) < len(one) or wide:
            self.e.log(f"groups: {len(setups)} of {len(one)} calls with options were tried in front of all others" + (f"; not every combination of arguments was tried of {', '.join(wide)}" if wide else ""))

        return self.placed([[[z], *one] for z in setups] + ([[[self.drawn(r, r.choice(calls))], *(self.drawn(r, c) for c in calls)] for _ in range(SETUPS_DRAWN)] if calls else []), STARTS_PER_CALL)

    def placed(self, tries, each):
        def behind(t):
            setup, *some = t
            (own, size), *got = self.values([setup, *([*setup, x] for x in some)], GROUP_TRY_CAP, read=self.work)
            return [((ins - own) / max(1, sent - size), setup, x) for x, (ins, sent) in zip(some, got) if own and ins > own]
        out, often = [], collections.Counter()
        for _, setup, x in sorted((t for l in self.e.map(behind, tries) for t in l), key=lambda t: -t[0]):
            if often[x["c"]] < each and len(out) < MOST_STARTS:
                often[x["c"]] += 1
                out.append((setup, x))
        return out

    def further(self, r):
        known, one = {x["c"] for _, x in self.starts(r)}, self.every()
        calls, idle = sorted({z["c"] for z in one}), [z for z in one if z["c"] not in known]
        both, whole = len(one) ** 2, len(one) ** 2 <= MOST_PAIRS
        some = [[a, b] for a in one for b in one] if whole else [[self.drawn(r, a), self.drawn(r, b)] for a, b in itertools.islice(itertools.cycle(r.sample([(a, b) for a in calls for b in calls], len(calls) ** 2)), MOST_PAIRS)]
        r.shuffle(some)
        run = in_turns([s for s, (ins, _) in zip(some, self.values(some if idle else [], GROUP_TRY_CAP, read=self.work)) if ins], lambda s: (s[0]["c"], s[1]["c"]))
        tried = run[:MOST_TRIES // max(1, len(idle))]
        out = self.placed([[s, *idle] for s in tried], 1)
        self.e.log(f"groups: of {both:,} setups of two calls {'all' if whole else f'{len(some):,}, drawn evenly over all pairs of calls and the values of their options,'} were tried, {len(run):,} run by themselves, {'all' if len(tried) == len(run) else f'{len(tried):,}, every pair of calls in turn,'} of them were tried in front of the {len(calls) - len(known)} calls without a place behind a single one: {', '.join(x['c'] for _, x in out) or 'none'} got one")
        return out

    def left(self, a):
        work = self.work(a)
        return (*work, a["steps"][-1 - len(self.s.finish)].get("meters", {})) if work[0] else (0, 0, {})

    def moved(self, front, forms, n=1):
        (own, size, now), *then = [(*x, {})[:3] for x in self.values([[], *([{"n": n, "s": f}] for f in forms)], GROUP_TRY_CAP, front=front, read=self.left, fields=[*PART_FIELDS, "meters"])]
        return [own and ins and (max(0, ins - own), max(1, sent - size), {m: levels.get(m, 0) - now.get(m, 0) for m in self.s.maxima}) for ins, sent, levels in then]

    def laid(self, start):
        setup, x = start
        one, front, parts = [x, *(z for z in self.every() if z != x)], None, []
        for k in itertools.count():
            higher = [{"n": 2 ** k, "s": setup}] if len(setup) > 1 else [{**setup[0], "n": 2 ** k}]
            more = self.moved(higher, [[z] for z in one])
            if sum(map(bool, more)) <= sum(map(bool, parts)):
                break
            front, parts = higher, more
        if not parts or not parts[0]:
            return []
        seen = {}
        for z, part in zip(one, parts):
            if part and (any(part[2].values()) or not seen):
                seen.setdefault(text([z["c"] if seen else "", *part[1:]]), (z, *part))
        parts = list(seen.values())
        return [(front, m, parts) for m in self.s.maxima if any(moves[m] > 0 for *_, moves in parts) and any(moves[m] < 0 for *_, moves in parts)]

    def balances(self, parts, m, most, r):
        def sums():
            growers = [(i, p[3][m], p[2]) for i, p in enumerate(parts) if p[3][m] > 0]
            for times in (1, 2):
                for others in itertools.chain.from_iterable(itertools.combinations_with_replacement(range(1, len(parts)), k) for k in range(3)):
                    form = [0] * times + [*others]
                    level, work, size = sum(parts[i][3][m] for i in form), times * parts[0][1], sum(parts[i][2] for i in form)
                    ways = [(work / size, 0, 0, 1)] if not level else []
                    for g, up, more in growers if level < 0 else ():
                        both = math.gcd(up, level)
                        a, b = -level // both, up // both
                        if 1 + b * len(form) <= wake.LONGEST_FORM:
                            ways.append((b * work / (b * size + a * more), g, a, b))
                    if ways:
                        value, g, a, b = max(ways)
                        yield value, r.random(), g, a, b, form
        some = [([*([{**parts[g][0], "n": a}] if a else [])], b, r.sample(orders, len(orders))) for _, _, g, a, b, form in heapq.nlargest(most, sums()) for orders in [list(dict.fromkeys(itertools.permutations(form)))]]
        for turn in range(math.factorial(4) + len(some).bit_length()):
            for i, (first, b, orders) in enumerate(some[:BEAM_WIDTH ** 2 * 2 ** turn]):
                at = turn - max(0, (i // BEAM_WIDTH ** 2).bit_length())
                if at < len(orders):
                    yield [*first, *(parts[k][0] for k in orders[at] * b)]

    def balancing(self, found, seed=0):
        r = random.Random(seed)
        begun, starts = self.budget.clock(), self.starts(r)
        jobs = [job for l in self.e.map(self.laid, starts) for job in l]
        best, done, turns, first = {}, 0, max(1, len(jobs).bit_length()), len(jobs)
        for _ in range(turns if jobs else 0):
            each = max(1, MOST_PAIRS // turns // len(jobs))

            def look(job):
                front, m, parts = job
                forms = list(itertools.islice(self.balances(parts, m, done + each, random.Random(text([front, m]))), done, done + each))
                some = {}
                for v, i in sorted(((x[0] / x[1], i) for i, x in enumerate(self.moved(front, forms, GROUP_REPEATS[-1][0])) if x and not x[2][m]), key=lambda t: -t[0]):
                    some.setdefault(tuple(sorted(z["c"] for z in forms[i])), forms[i])
                some = list(some.values())[:BEAM_WIDTH ** 2]
                lower = [[{**front[0], "n": n}] for n in fewer(front[0]["n"])]
                works = iter(self.values([[*f, {"n": GROUP_REPEATS[-1][0], "s": form}] for form in some for f in lower]))
                some = [(good[0], form) for form in some for good in [[f for f, (v, _) in zip(lower, itertools.islice(works, len(lower))) if v]] if good]
                whole = self.values([[*f, {"n": n, "s": form}] for f, form in some for n in (ROUGH_REPEATS, MIDDLE_REPEATS)])
                return sorted(((max(v for v, _ in whole[2 * i:2 * i + 2]), f, form) for i, (f, form) in enumerate(some)), key=lambda t: -t[0])[:BEAM_WIDTH]
            got = self.e.map(look, jobs)
            done += each
            for (*_, parts), l in zip(jobs, got):
                for row in l[:1]:
                    best[parts[0][0]["c"]] = max(best.get(parts[0][0]["c"], row), row, key=lambda t: t[0])
            jobs = [job for _, job in sorted(((-l[0][0] if l else 0, i), job) for i, (l, job) in enumerate(zip(got, jobs)))][:(len(jobs) + 1) // 2]
        rows, times = sorted(best.values(), key=lambda t: -t[0])[:wake.STARTING_FORMS], (*REPEAT_COUNTS, MIDDLE_REPEATS)
        self.e.log(f"groups: behind {len(starts)} setups {first} times a level goes up with some calls and down with others; the calls that bring it back to where it was were put together in {self.budget.clock() - begun:.0f}s; best for each unit sent: " + (", ".join(f"{v:,.0f}" for v, *_ in rows) or "none"))
        if rows:
            counts = self.e.map(lambda t: self.lasting(*t[1:], times), rows)
            found([f for *_, f in rows], [[*front, {"n": n, "s": f}] for (_, n), (_, front, f) in zip(counts, rows)])

    def groups(self, most, until, found, seed=0, setups=1):
        total_s = self.budget.remaining_s()
        if self.budget.exhausted() or total_s <= 0:
            return
        start, one = self.budget.clock(), self.every()
        search_s = min(until, total_s) if total_s < math.inf else until
        r = random.Random(seed)
        group_s = GROUP_TIME_SHARE * search_s if search_s < math.inf else None
        starts, turns, rows, kinds = [], [], [], {}
        with self.budget.phase("", seconds=group_s):
            starts = self.starts(r) if setups == 1 else self.further(r)
            turns = [[(setup, [x]), *((setup, f) for f in r.sample(l, len(l)))] for setup, x in starts for l in [self.possible(setup, [[z, x] for z in one])]]

            def around(job):
                setup, form = job
                forms = [form, *([*form, z] for z in one)]
                got = [(v, setup, f) for (_, v), f in zip(self.growth([(setup, f) for f in forms], GROUP_REPEATS), forms) if v > 0]
                return not self.budget.exhausted(), sorted(got, key=lambda t: -t[0])[:BEAM_WIDTH]
            jobs = [t[k] for k in range(max(map(len, turns), default=0)) for t in turns if k < len(t)]
            rows += self.e.map(around, jobs)
        share = min(1, (self.budget.clock() - start) / group_s) if group_s else 1
        for v, setup, f in sorted((t for _, l in rows for t in l), key=lambda t: -t[0]):
            kinds.setdefault(tuple(z["c"] for z in f), (v, setup, f))
        self.e.log(f"groups: {len(one)} calls with options, {len(starts)} expensive ones behind a setup, {sum(whole for whole, _ in rows)} of {sum(map(len, turns))} pairs of them with a call in front were tried with every call behind in {self.budget.clock() - start:.0f}s; best for each unit sent: " + (", ".join(f"{v:,.0f}" for v, *_ in list(kinds.values())[:wake.STARTING_FORMS]) or "none"))
        best = list(kinds.values())[:GROUPS_COMPARED]
        climb_end = start + share * search_s
        initial, top = [], []
        with self.budget.phase("", seconds=max(0.0, climb_end - self.budget.clock()) if search_s < math.inf else None):
            whole = self.e.map(lambda t: self.lasting(t[1], t[2]), best) if best and not self.budget.exhausted() else []
            live = [[float("inf"), [(v, n, f)], set(), [(v, n, f)], setup, REPEAT_COUNTS] for (v, n), (_, setup, f) in sorted(zip(whole, best), key=lambda t: -t[0][0])[:wake.STARTING_FORMS] if v]
            initial = [(f, [*setup, {"n": n, "s": f}]) for _, [(_, n, f)], _, _, setup, _ in live]
            top = self.climbed(live)
        with self.budget.phase("", seconds=max(0.0, start + share * total_s - self.budget.clock())):
            for path, front in top:
                if self.budget.exhausted():
                    break
                found([f for *_, f in path], [self.grown(lambda n: [*front, {"n": n, "s": f}], most, m) for _, m, f in reversed(path[-LATEST_FORMS:])])
        if initial:
            found([f for f, _ in initial], [form for _, form in initial])
        self.front = []
