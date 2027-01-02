from __future__ import annotations

import argparse
import base64
import collections
import functools
import hashlib
import itertools
import json
import math
import os
import statistics
import time
from pathlib import Path

import heap
import loops
import pairs
from engine import ANSWER_FIELDS, INSTRUCTIONS_PER_SECOND, UNLIMITED_BUDGET, Budget, Engine, Schema, memory_left, named, unit
from project import place
from shapes import ladder
from steps import copied_all, finished, last_call, outside, renamed, text, times_called

# reading a message takes room for it once more, and a list that doubles for twice as much: a peak has to be more than that
MORE_THAN_SENT = 2
LEAST_PEAK = 1e6
SEEN_ROUNDS, ROUNDS_OF_MANY, MANY, LEAST_ROUNDS = 60, 10, 32, 8
# of the first looks by the full worker 16 tries of a state of 60 rounds are one request; the later ones see five times as much
LATER_ROUNDS, LATER_ROUNDS_OF_MANY = heap.ROUNDS, 75
TRIES_PER_ASK, TRY_CAP, FULL_FACTOR = 16, 5e8, 8
TRY_HEAP, LOOK_HEAP = 1e8, 1e9
WAYS_PER_LOT = 2 * TRIES_PER_ASK
# a state is paid for once for all tries that go with it to the full worker, and each of them still has this much heap
MOST_TRIES, LEAST_TRY_HEAP = 128, 2e7
LOOKS_PER_LEAD, SWEEP_SHARE, JOBS_PER_PROCESS = 3, 0.6, 4
# what gets no answer with less time than this for all looks together keeps waiting, with more it was tried
FAIR_TIME_S = 20
# above this share of the time of a part only one program of those that rise alike goes to the full worker at once, the others wait
FULL_SHARE = 1 / 3
# there are about ten groups of programs, and the last of them too gets a turn before the first one gets more
FIRST_TURN_SHARE = 0.06
# calls alone and pairs in their plainest form come before all that: a minute of ten, as much as the plan gives them
FIRST_PASS_SHARE = 0.1
# forms of a call that leave less than four times as much or as little as one that has a line are named in that line
APART = 4
FORMS_NAMED, NAMES_TOLD, TOLD = 12, 3, 20
# a pause of more than twice the longest one before it is an end, where only few rounds fit
PAUSE = 2.2
SEEN_FIELDS = [*ANSWER_FIELDS, "held", *heap.PEAK_FIELDS.values()]
OWN_PEAK = {"bytes": "own_peak", "step": "own_step", "at": "own_at", "ins": "own_ins"}
PEAK_FIELDS = ["calls", "steps", "sent", "skipped", "stopped", "setup", "spent", "peak", "top_own", *heap.PEAK_FIELDS.values(), *OWN_PEAK.values()]
FULL_FIELDS = [*dict.fromkeys([*heap.LOOK_FIELDS, *PEAK_FIELDS])]
LISTS = "stays", "outside", "free", "peaks"
MAKERS = "component", "outside", "returned"

Way = collections.namedtuple("Way", "names how state before tail labels size rounds life", defaults=(1, 0, 0))
Seen = collections.namedtuple("Seen", "way rounds rise sent ins")
Peak = collections.namedtuple("Peak", "way call bytes round sent")


def other(who):
    return "outside" if who == "component" else "component"


def only_at_the_end(d, rounds):
    return heap.verdict(d) == "open" and d["heap_jump_round"] >= rounds


def worded(d):
    return "grows so far" if heap.goes_on(d) and not heap.surely(d) else heap.verdict(d)


def judged(x, who, schema):
    d = heap.look({**x["loop"], "made": {**x["loop"]["made"], "component": x["loop"]["made"][who]}}, x["n"], schema)
    return {**d, "on": (heap.goes_on(d) or heap.undecided(d)) and not only_at_the_end(d, x["n"]), "word": worded(d)}


def growth(x, who, schema):
    d = judged(x, who, schema)
    return max(d["heap_own"], d["heap_open"]) if d["on"] else 0


# forms that fill the same table differ by less than half a percent, and a leak beside it has to show from 100 bytes on
def same_size(size):
    return round(size / heap.LEAST_GROWTH) if size < 2e4 else 200 + round(math.log(size / 2e4) / math.log(1.005))


def fingerprint(w, *more):
    return base64.urlsafe_b64encode(hashlib.blake2b(text([*more, w.before, w.tail]).encode(), digest_size=6).digest()).decode()


class Book:
    def __init__(self, entries=()):
        self.entries, self.numbers = [*entries], {text(x): n for n, x in enumerate(entries)}

    def put(self, x):
        n = self.numbers.setdefault(text(x), len(self.entries))
        if n == len(self.entries):
            self.entries.append(x)
        return n

    def put_step(self, z):
        return self.put({**z, "s": [*map(self.put_step, z["s"])]} if "s" in z else z)

    def step(self, n):
        z = self.entries[n]
        return {**z, "s": [*map(self.step, z["s"])]} if "s" in z else copied_all([z])[0]

    def write(self, w):
        return [w.size, w.state, w.life, self.put(w.names), [*map(self.put, w.how.split(", "))], [*map(self.put, w.labels)], [*map(self.put_step, w.before)], [*map(self.put_step, w.tail)]]

    def read(self, row):
        size, state, life, names, how, labels, before, tail = row
        return Way([*self.entries[names]], ", ".join(self.entries[n] for n in how), state, [*map(self.step, before)], [*map(self.step, tail)], [[*self.entries[n]] for n in labels], size, 0, life)

    def copied(self, row, old, moved):
        def move(n):
            if n not in moved:
                x = old.entries[n]
                moved[n] = self.put({**x, "s": [*map(move, x["s"])]} if isinstance(x, dict) and "s" in x else x)
            return moved[n]
        return [*row[:3], move(row[3]), *([*map(move, l)] for l in row[4:])]


def apart(a, b):
    return max(a, b) >= APART * min(a, b)


# a program is told by this if so many rounds of it cost more than a try of the first look may
DEAR = f"no answer: more than {TRY_CAP:,.0f} instructions for {LEAST_ROUNDS} rounds"


def another(line, size, calls):
    return apart(line["each"], size) and apart(line["heap"], size * calls)


def higher(values):
    low = values.index(min(values[:max(1, len(values) // 2)]))
    return [*itertools.accumulate(values[low:], max)]


def no_more(whole, calls, near=heap.LEAST_GROWTH):
    top = max(calls.values(), default=0)
    if top < heap.LEAST_GROWTH or not top - near < whole < sum(calls.values()) + near:
        return None
    return [k for k, v in calls.items() if v == top] if abs(whole - top) < near else [*calls]


def climb(values):
    return max(v - low for v, low in zip(values, itertools.accumulate(values, min))) / max(1, len(values) - 1)


def over_the_later_half(values):
    top = [*itertools.accumulate(values, max)]
    half = len(top) // 2
    return (top[-1] - top[half]) / max(1, len(top) - 1 - half)


def uneven(values):
    top = higher(values)
    steps = [b - a for a, b in itertools.pairwise(top)]
    return 0 if all(steps) else max(steps) / max(1, len(steps) // 2)


def by_jumps(values):
    top = higher(values)
    jumps = [r for r in range(1, len(top)) if top[r] > top[r - 1]]
    half = len(top) // 2
    begin = max((r for r in jumps if r <= half), default=0)
    if len(jumps) < 2 or jumps[-1] <= half or len(top) - 1 - jumps[-1] > PAUSE * max(b - a for a, b in itertools.pairwise([0, *jumps])):
        return 0, len(jumps)
    return (top[jumps[-1]] - top[begin]) / (jumps[-1] - begin), len(jumps)


# one step may be the only one or the first of many, and a store may have a pause between two; so few rounds show that something grows, but not that it ends
def in_few_rounds(values, filled):
    rate, jumps = by_jumps(values) if values else (0, 0)
    if rate < heap.LEAST_GROWTH and filled and jumps > 1:
        rate = climb(values)
    if rate >= heap.LEAST_GROWTH:
        return "grows", rate
    enough = len(values) >= LEAST_ROUNDS
    size = (over_the_later_half if enough else climb)(values) if jumps else 0
    return ("open", size) if size >= heap.LEAST_GROWTH else ("ends" if enough and not filled else "unknown", 0)


def label(form):
    return [form.call, min((change for _, _, change in form.keys), key=len)] if len(form.keys[0]) == 3 else [form.call, form.name]


def moving(schema, steps, free, by):
    return renamed(schema, steps, lambda kind, v: {"r": by[kind]} if kind in by and v.get("b", 0) >= free.get(kind, 0) else {})


def extents(schema, steps, free):
    used = pairs.ObjectNumbers(schema, steps).used
    return {kind: max(l) - free.get(kind, 0) + 1 for kind, l in used.items() if l and max(l) >= free.get(kind, 0)}


def apart_from(schema, form_steps, kinds):
    made = lambda z: schema.calls[z["c"]]["args"][0]["of"] if z["c"] in schema.build else None
    return [z for z in form_steps if made(z) in kinds], [z for z in form_steps if made(z) not in kinds]


class Ways:
    def __init__(self, schema, number, state):
        self.s, self.number, self.state = schema, number, state
        self.numbers = pairs.ObjectNumbers(schema, state)
        self.calls = swept(schema)

    @functools.cached_property
    def singles(self):
        return self.forms(self.numbers)

    def forms(self, numbers):
        out = collections.defaultdict(list)
        for f in (f for f in pairs.forms(self.s, numbers, collections.defaultdict(set)) if f.call in self.calls):
            out[f.call].append(f)
            if any(change == text({}) for *_, change in f.keys):
                for a in self.s.calls[f.call]["args"]:
                    if a["kind"] == "int" and not a.get("options") and a["hi"] > a["lo"] and f.args.get(a["name"]) == a["lo"]:
                        out[f.call] += [pairs.Form(f"{f.name} {a['name']}={v}", f.call, {**f.args, a["name"]: v}, f.make, f.own, (f.call, "", text({a["name"]: v}))) for v in ladder(a["lo"], a["hi"])[1:-1]]
        return {call: sorted({text(f.steps): f for f in l}.values(), key=lambda f: not f.simple) for call, l in out.items()}

    def behind(self, first):
        after = pairs.ObjectNumbers(self.s, first.steps)
        after.free = pairs.ObjectNumbers(self.s, [*self.state, *first.steps]).free
        for kind, used in self.numbers.used.items():
            after.used.setdefault(kind, used)
            after.ways.setdefault(kind, self.numbers.ways[kind])
        return after

    def way(self, names, how, before, tail, labels, size=1):
        return Way(names, how, self.number, before, finished(self.s, tail), labels, size)

    def alone(self, form, rank):
        free, kinds = self.numbers.free, [*extents(self.s, form.steps, self.numbers.free)]
        names, labels = [form.call], [label(form)]
        fixed = [set(), *({k} for k in kinds), *([set(kinds)] if len(kinds) > 1 else [])]
        for still in {"plain": fixed, "wide": fixed if form.simple else fixed[:1], "rest": [] if form.simple else fixed[1:]}[rank]:
            before, tail = apart_from(self.s, form.steps, still)
            by = {k: n for k, n in extents(self.s, tail, free).items() if k not in still}
            yield self.way(names, ", ".join([form.name, *(f"the same {k}" for k in sorted(still))]), before, moving(self.s, tail, free, by), labels)
        if rank == "rest":
            return
        by = extents(self.s, form.steps, free)
        many = [{"n": MANY, "s": loops.rounds_in_one(moving(self.s, form.steps, free, by), MANY)}]
        yield self.way(names, f"{form.name}, {MANY} in a round", [], many, labels, MANY)

    def together(self, first, second, after):
        free, names, labels = self.numbers.free, [first.call, second.call], [label(first), label(second)]
        name = f"{first.name}, then {second.name}"
        both = [*first.steps, *second.steps]
        by = extents(self.s, both, free)
        yield self.way(names, name, [], moving(self.s, both, free, by), labels)
        own = extents(self.s, second.steps, after.free)
        yield self.way(names, f"{first.name} once, then {second.name}", first.steps, moving(self.s, second.steps, after.free, own), labels)
        given = {k for k in by if k not in own}
        if given and len(by) > len(given):
            before, tail = apart_from(self.s, both, set(own))
            yield self.way(names, f"{name}, the same {' and '.join(sorted(own))}", before, moving(self.s, tail, free, {k: by[k] for k in given}), labels)
        inner = loops.rounds_in_one(moving(self.s, second.steps, after.free, own), MANY)
        wide = {k: max(by.get(k, 0), after.free.get(k, 0) - free.get(k, 0) + MANY * own.get(k, 0)) for k in by}
        yield self.way(names, f"{first.name}, then {MANY} times {second.name}", [], moving(self.s, [*first.steps, {"n": MANY, "s": inner}], free, wide), labels, MANY)


def swept(schema):
    return [n for n, c in schema.calls.items() if not (c.get("auto") or c.get("finish") or n in schema.build or n in schema.settings or n in schema.outside)]


def signature(schema):
    return text([[c["name"], [[a["name"], a["kind"], a.get("of")] for a in c["args"]]] for c in schema.raw["calls"]])


def owner(first, second, sharing):
    there = sorted(name for name, calls in sharing.items() if first in calls and second in calls)
    return there[(sorted(sharing[there[0]]).index(first) + sorted(sharing[there[0]]).index(second)) % len(there)]


class Sweep:
    def __init__(self, engine, name, states=(), sharing=None, known=None, seconds=600, log=functools.partial(print, flush=True)):
        self.e, self.s, self.name, self.log = engine, engine.schema, name, log
        self.looks = loops.Loops(engine, TRY_CAP, seconds, None, timed=False)
        self.looks.budget = self.budget = Budget(engine, None, deadline=self.looks.start + seconds, phases=("alone", "pairs", "look"))
        self.sharing = sharing or {name: swept(self.s)}
        known = json.loads(json.dumps(known or {}))
        self.states = {0: [], **{d["n"]: d["program"]["steps"] for d in sorted(states, key=lambda d: d.get("spent", 0))}}
        self.price = {0: 0, **{d["n"]: d.get("spent", 0) for d in states}}
        self.stamp = hashlib.blake2b(text(self.s.raw["calls"]).encode(), digest_size=8).hexdigest()
        marks = lambda v: {v[i:i + 8] for i in range(0, len(v), 8)}
        self.tried, self.in_two = {k: marks(v) for k, v in known.get("tried", {}).items()}, marks(known.get("in_two", ""))
        self.done, self.ran = {*known.get("done", ())} if known.get("stamp") == self.stamp else set(), {int(n): {*l} for n, l in known.get("ran", {}).items()}
        self.counts = collections.Counter(known.get("counts", {}))
        self.ends, self.singles, self.also = (known.get(k, {}) for k in ("ends", "singles", "also"))
        self.fate = {int(k): v for k, v in known.get("fate", {}).items()}
        self.lines = {k: known.get("lines", known).get(k, []) for k in LISTS}
        self.groups, self.left, self.standings, self.long = {}, [], {}, {*known.get("long", ())}
        self.high, self.heard = [], {*known.get("heard", ())}
        self.cases, self.looked = dict(known.get("cases", {})), collections.Counter(known.get("looked", {}))
        self.number, self.book = known.get("number", 0), Book(known.get("book", ()))
        for g in known.get("groups", ()):
            self.back(self.groups, g, g["id"])
        for g in known.get("high", ()):
            self.back(self.high, g)
        room = min(unit() or math.inf, memory_left())
        self.try_heap = int(min(TRY_HEAP, room / 2 / TRIES_PER_ASK / engine.jobs))
        self.state_heap, self.look_heap = int(room / 2 / engine.jobs), int(max(self.try_heap, min(LOOK_HEAP, room / 4 / engine.jobs)))
        self.looks.most_heap = self.look_heap
        self.tries_behind = int(min(MOST_TRIES, max(TRIES_PER_ASK, TRIES_PER_ASK * self.try_heap // LEAST_TRY_HEAP)))

    def back(self, into, g, at=None):
        here = [w for w in g["ways"] if self.state_of(w) in self.states]
        if here and here[0] is not g["ways"][0]:
            g["from"] = self.state_of(here[0])
        if here and here[1:] != g["ways"][1:]:
            self.final("behind a state that is gone", g, len(g["ways"]) - len(here), peak="call" in g)
            g["ways"] = here
        if not here:
            self.final("behind a state that is gone", g, len(g["ways"]), peak="call" in g)
            if at is not None:
                self.fate[at] = "gone"
        elif at is None:
            into.append(g)
        else:
            into[at] = g

    def place_of(self, g):
        if "from" not in g:
            w = self.form(g)
            g |= {"size": w.size, "from": w.state, "standing": self.standing(w) if w.state in self.states else []}
        return g

    @staticmethod
    def state_of(w):
        return w.state if isinstance(w, Way) else w[1]

    def labels_of(self, w):
        return w.labels if isinstance(w, Way) else [self.book.entries[n] for n in w[5]]

    def form(self, g):
        if not isinstance(g["ways"][0], Way):
            g["ways"][0] = self.book.read(g["ways"][0])
        return g["ways"][0]

    def kept(self, *lists):
        book, moved = Book(), {}
        row = lambda w: book.write(w) if isinstance(w, Way) else book.copied(w, self.book, moved)
        out = [[{**g, "ways": [*map(row, g["ways"])]} for g in sorted(l, key=self.rate, reverse=True)] for l in lists]
        return *out, book.entries

    def from_before(self, what, d):
        steps, cut = d["program"]["steps"], d["program"].get("loop", {"from": 0})["from"]
        way = Way(d["call"].split(", ") if what != "peaks" else [d["call"]], d["how"], 0, steps[:cut], steps[cut:], [[name, "before"] for name in d["call"].split(", ")], max(1, round(d["heap"] / d["each"])))
        if what == "peaks":
            self.counts["peaks"] += 1
            self.high.append(self.place_of({"call": d["call"], "bytes": d["heap"], "first": d["heap"], "confirmed": False, "round": 0, "sent": d["sent"], "ways": [way], "asked": 0}))
        else:
            self.counts.update({"programs": 1, "rising": 1})
            self.enter({"names": way.names, "sure": True, "few": d.get("word") == "large", "sent": d["sent"], "ins": d["ins"], "rise": d["heap"], "who": "outside" if what == "outside" else "component", "bytes": d["each"], "ways": [way]})

    @staticmethod
    def maker_known(g):
        return g.get("sure", True) or "maker" in g

    @staticmethod
    def all_by_one(g):
        return g.get("sure", True) or g.get("maker") == "asked at first"

    @staticmethod
    def title_of(g):
        return ", ".join(g["names"]) + (UNKNOWN_MAKER if not Sweep.maker_known(g) else " (outside)" if g.get("who") == "outside" else "")

    def final(self, state, g, n=1, size=None, peak=False, more=0):
        if not peak and n > 1 and self.maker_known(g) and not self.all_by_one(g):
            self.final(state, g, 1, size, more=more)
            return self.final(state, {k: v for k, v in g.items() if k != "maker"}, n - 1, more=more)
        kinds = self.ends.setdefault("peaks" if peak else "programs", {})
        name = g["call"] if peak else self.title_of(g)
        row = kinds.setdefault(state, {}).setdefault(name, [0, 0, 0])
        row[0] += n
        row[1] = max(row[1], round(g["bytes"] if size is None else size))
        row[2] = max(row[2], round(more))

    @functools.lru_cache(4)
    def ways(self, number):
        return Ways(self.s, number, self.states[number])

    def has_fields(self):
        found = {}
        for call in swept(self.s):
            for exe, field in (("worker", "held"), ("worker_full", "made")):
                if exe not in found and (self.e.folder / exe).exists():
                    a = self.e.ask({**loops.looped([], [{"c": call, "a": {}}], 1), "only": ["loop", "held", "made"], "max_heap": self.try_heap}, TRY_CAP, exe=exe)
                    if a and "loop" in a:
                        found[exe] = field in a["loop"]
            if len(found) == 2:
                break
        return not found or all(found.get(exe) for exe in ("worker", "worker_full"))

    def run(self, ways, exe="worker", only=SEEN_FIELDS, cap=TRY_CAP, most_heap=None):
        ways, todo, together = iter(ways), [], TRIES_PER_ASK
        while not self.budget.exhausted():
            todo += itertools.islice(ways, together - len(todo))
            if not todo:
                return
            state, number = self.states[todo[0].state], todo[0].state
            if state and exe != "worker" and together < self.tries_behind:
                together = self.tries_behind
                todo += itertools.islice(ways, together - len(todo))
            most = int(max(self.try_heap * min(1, TRIES_PER_ASK / len(todo)), (most_heap or 0) // len(todo)))
            tries = [{**loops.fair(w.before, w.tail, w.rounds or (SEEN_ROUNDS if w.size == 1 else ROUNDS_OF_MANY), life=w.life), "only": only, "max_ins": int(cap), "max_heap": most} for w in todo]
            a = self.e.ask({"steps": state, "digest": "none", "only": only, "max_heap": self.state_heap, "tries": tries}, 2 * self.price[number] + cap * len(todo), exe=exe, **({"state": named(state)} if state and exe == "worker" else {}))
            if a is None and self.budget.exhausted():
                return
            answers = ((a or {}).get("tries") or [None])[:len(todo)]
            yield from zip(todo, answers)
            todo = todo[len(answers):]

    def standing(self, w):
        key = w.state, ", ".join(w.names), w.how
        if key not in self.standings:
            own = {*outside(self.s, [*self.states[w.state], *w.before, *w.tail])}
            self.standings[key] = [sorted(own & self.s.settings), bool(own - self.s.settings)]
        return self.standings[key]

    @staticmethod
    def why(w, a):
        if not a:
            return "no answer"
        if not a.get("ok"):
            return "the process ended"
        if "loop" not in a:
            return "stopped before the rounds began"
        if a.get("heap_limit") and w.before and len(a["loop"]["ins"]) < 2:
            return "the memory was full before the second round"
        return None

    @staticmethod
    def odd(a):
        return bool(a and a.get("ok") and a.get("odd") and len(a.get("loop", {}).get("ins", ())) <= LEAST_ROUNDS)

    @staticmethod
    def skipped(w, a):
        rounds = ((a or {}).get("loop") or {}).get("skipped", ())
        return bool(rounds) and min(rounds[1:] or rounds) >= times_called(w.tail, {*w.names})

    def seen(self, w, a):
        l, at = a["loop"], len(w.before)
        n = max(0, len(l["ins"]) - bool(a.get("stopped")))
        sent = lambda: statistics.fmean(l["sent"][n // 2:n]) if n else max(l["sent"], default=sum(z.get("sent", 0) for z in a["steps"][at:]))
        before, high = sum(z.get("sent", 0) for z in a["steps"][:at]), []
        for call, p in heap.peaks(a["calls"], self.s, at).items():
            if p["bytes"] >= LEAST_PEAK:
                r = self.round_of(a, call, p["step"], p["at"], at)
                high.append(Peak(w, call, p["bytes"], r, before + sum(l["sent"][:r + 1])))
        held = l["held"][:n]
        if n >= LEAST_ROUNDS and not a.get("heap_limit"):
            return Seen(w, n, heap.confirmed(a, {**l, "held": held}, n, self.s, at).get("heap_rise", 0), sent(), sum(l["ins"][:n]) / n), high
        rise = climb(held) if n > 1 else 0
        if a.get("heap_limit"):
            rise = max(rise, self.try_heap / (n + 1))
        return Seen(w, 0 if rise >= heap.LEAST_GROWTH else -n, rise, sent(), max(l["ins"], default=0)), high

    @staticmethod
    def round_of(a, call, step, at, begin):
        rounds = len(a["loop"]["ins"])
        c = a["calls"][call]
        return max(0, min(rounds - 1, at * rounds // max(1, c["calls"] + c.get("skipped", 0)))) if step >= begin else 0

    def untried(self, u, first):
        seen = {*self.tried.get(self.front_of(u), ())}
        for w in self.ways_of(u, first):
            if (mark := fingerprint(w)) not in seen:
                seen.add(mark)
                yield mark, w

    def screened(self, u, first):
        out = {"items": {}, "high": {}, "spare": [], "counts": collections.Counter(), "ends": [], "ran": set(), "heard": set(), "tried": [], "whole": False, "clock": [0, 0]}
        ways, known = self.untried(u, first), set()
        while lot := [*itertools.islice(itertools.takewhile(lambda _: not self.budget.exhausted(), ways), max(WAYS_PER_LOT, self.tries_behind * bool(u[1])))]:
            if not self.first_look([w for _, w in lot], out, known):
                return out
            out["tried"] += [mark for mark, _ in lot]
        return {**out, "whole": not (first and u[0] == "alone") and not self.budget.exhausted()}

    def first_look(self, ways, out, known):
        begun, answers = time.time(), [*self.run(ways)]
        if len(answers) < len(ways):
            return False
        for wait in self.s.raw["waits"]:
            soon = {i: w._replace(life=wait) for i, (w, a) in enumerate(answers) if self.odd(a) or self.skipped(w, a)}
            found = [*self.run(soon.values())] if soon else []
            if len(found) < len(soon):
                return False
            for i, (w, a) in zip(soon, found):
                if not (self.odd(a) or self.skipped(w, a)):
                    answers[i] = w, a
        new = {"counts": collections.Counter(programs=len(ways)), "ends": [], "ran": set(), "heard": set()}
        rising, high, spare = [], [], []
        spare_time = out["clock"][1] > FULL_SHARE * sum(out["clock"])
        for w, a in answers:
            calls = (a or {}).get("calls", {})
            new["ran"] |= {n for n in w.names if calls.get(n, {}).get("calls", 0) > calls.get(n, {}).get("refused", 0)}
            why = self.why(w, a) or self.odd(a) and "a call that isn't made in the state it meets, also not after a wait"
            if why:
                new["ends"].append((f"no answer: {why}", w, 0))
                new["counts"]["rising"] += 1
                continue
            x, peaks = self.seen(w, a)
            for p in peaks:
                new["counts"]["peaks"] += 1
                if not p.sent or p.bytes < MORE_THAN_SENT * p.sent:
                    new["counts"]["peak: nothing sent" if not p.sent else "peak: below the bar"] += 1
                else:
                    high.append(p)
            if len(w.names) == 1 and not self.skipped(w, a) and len(a["loop"]["ins"]) - bool(a.get("stopped")) >= LEAST_ROUNDS:
                new["heard"] |= {*w.names}
            if x.rise < heap.LEAST_GROWTH:
                if x.rounds > 0:
                    new["counts"]["program: no growth"] += 1
                else:
                    new["counts"]["rising"] += 1
                    new["ends"].append((DEAR, x, x.ins))
                continue
            new["counts"]["rising"] += 1
            key = tuple(w.names), round(x.rise / w.size), round(x.sent / w.size)
            if spare_time and key in known:
                spare.append(x)
            else:
                known.add(key)
                rising.append(x)
        middle = time.time()
        full = self.weighed(rising, high)
        if full is None:
            return False
        out["clock"][0] += middle - begun
        out["clock"][1] += time.time() - middle
        out["counts"] += new["counts"]
        out["ends"] += new["ends"]
        out["ran"] |= new["ran"]
        out["heard"] |= new["heard"]
        out["spare"] += spare
        for kind, found in zip(("items", "high"), full):
            for key, g in found.items():
                if key in out[kind]:
                    out[kind][key]["ways"] += g["ways"]
                else:
                    out[kind][key] = g
        return True

    def weighed(self, rising, high):
        normal, items, peaks = [x for x in rising if x.rounds > 0], {}, {}
        by_way = collections.defaultdict(list)
        for p in high:
            by_way[text(p.way)].append(p)
        ways = {text(w): w for w in (*(x.way for x in normal), *(p.way for p in high))}
        full = {k: a for (k, w), (_, a) in zip(ways.items(), self.run(ways.values(), "worker_full", only=FULL_FIELDS, cap=FULL_FACTOR * TRY_CAP))}
        if len(full) < len(ways):
            return None
        for x in rising:
            a = full.get(text(x.way)) or {} if x.rounds > 0 else {}
            l = a.get("loop", {})
            n = max(0, len(l.get("ins", ())) - bool(a.get("stopped")))
            sure, known = "made" in l and n >= LEAST_ROUNDS, "made" in l and n > 1
            sizes = [round(climb(l["made"][k][:n]), 1) for k in MAKERS] if known else [round(x.rise, 1), 0, 0]
            parts = [(who, size) for who, size in zip(MAKERS[:2], sizes) if size >= heap.LEAST_GROWTH or not known and who == "component"] or [(None, sizes)]
            for who, size in parts:
                key = text([x.way.labels if len(x.way.names) == 1 else x.way.names, x.way.size, who, size, round(x.sent), sure, known, len(parts)])
                items.setdefault(key, {"names": x.way.names, "who": who, "bytes": max(x.rise, sizes[2]) if who is None else size / x.way.size, "marked": sizes[2], "sure": sure, **({"maker": "asked at first"} if known else {}), "sole": len(parts) == 1, "few": x.rounds <= 0 or bool(a.get("heap_limit")) and not sure, "sent": round(x.sent, 1), "ins": round(x.ins), "rise": round(x.rise, 1), "ways": []})["ways"].append(x.way)
        for k, l in by_way.items():
            a = full[k] or {}
            for p in l:
                c = peak_of(a, p.call)
                if c["heap"] and "loop" in a and a["loop"]["ins"]:
                    at = len(p.way.before)
                    r = self.round_of(a, p.call, c["step"], c["at"], at)
                    sent = sum(z.get("sent", 0) for z in a["steps"][:at]) + sum(a["loop"]["sent"][:r + 1])
                else:
                    c, r, sent = {"heap": p.bytes if "calls" not in a else 0, "confirmed": False}, p.round, p.sent
                key = text([p.call, c["heap"], sent, r])
                peaks.setdefault(key, {"call": p.call, "bytes": c["heap"], "first": p.bytes, "confirmed": c["confirmed"], "round": r, "sent": sent, "ways": []})["ways"].append(p.way)
        return items, peaks

    def units(self, others=False, first=False):
        calls, states = swept(self.s), [n for n in self.states if n]
        yield from (("alone", 0, c, "wide") for c in calls)
        yield None
        if first:
            yield from (("pairs own plain", 0, c, "plain") for c in calls if c in self.ran.get(0, ()))
            yield None
            return
        asleep = [c for c in calls if c not in self.ran.get(0, ())]
        yield from (("alone", n, c, "plain") for n in states for c in asleep)
        yield None
        fronts = [(0, c) for c in calls if c in self.ran.get(0, ())]
        behind = lambda: [(n, c) for c in calls for n in [next((n for n in states if c in self.ran.get(n, ())), None)] if n]
        parts = ("own", "others") if others else ("own",)
        for rank in ("plain", "second", "first"):
            for part in parts:
                for there in (fronts, behind()):
                    yield from ((f"pairs {part} {rank}", n, c, rank) for n, c in there)
                    yield None
                if rank == "plain" and part == "own":
                    yield from (("alone", n, c, "plain") for n in states for c in calls if c not in asleep)
                    yield None
        for rank in ("wide", "rest"):
            yield from (("alone", n, c, rank) for n in (0, *states) for c in (*asleep, *(c for c in calls if c not in asleep)) if c in self.ran.get(n, ()))
            yield None

    def ways_of(self, u, first=False):
        kind, number, call, rank = u
        ways = self.ways(number)
        mine, plain = ways.singles.get(call, []), lambda l: [f for f in l if f.simple] or l[:1]
        if kind == "alone":
            for f in plain(mine) if rank == "plain" or first else mine:
                yield from ways.alone(f, rank)
            return
        one = plain(mine)[:1]
        for front in one if rank != "first" else [f for f in mine if f not in one]:
            after = ways.behind(front)
            own = [l for second, l in ways.forms(after).items() if (owner(call, second, self.sharing) == self.name) == (kind.split()[1] == "own")]
            for second in (f for l in own for some in [plain(l)] for f in (some if rank != "second" else [f for f in l if f not in some])):
                yield from ways.together(front, second, after)

    def take(self, u, out):
        self.counts.update(out["counts"])
        self.ran.setdefault(u[1], set()).update(out["ran"])
        self.heard |= out["heard"]
        for state, x, size in out["ends"]:
            if state == DEAR and len(x.way.names) == 1 and x.way.names[0] not in self.heard | {g["names"][0] for g in self.groups.values() if g.get("dear")}:
                self.enter({"names": x.way.names, "sure": False, "few": True, "dear": True, "who": "component", "sent": x.sent, "ins": x.ins, "rise": 0, "bytes": 0, "ways": [x.way]})
            else:
                w = x.way if state == DEAR else x
                self.final(state, {"names": w.names, "bytes": 0})
        self.clock = [a + b for a, b in zip(getattr(self, "clock", (0, 0)), out["clock"])]
        self.take_items(out["items"].values())
        self.take_high(out["high"].values())
        for x in out["spare"]:
            self.new({"names": x.way.names, "who": "component", "bytes": x.rise / x.way.size, "rise": x.rise, "sent": x.sent, "ins": x.ins, "few": False, "ways": [x.way]}, state="to weigh")
        self.tried.setdefault(self.front_of(u), set()).update(out["tried"])
        if out["whole"]:
            self.done.add(self.mark(u))

    def take_items(self, items):
        for g in sorted(items, key=lambda g: len(g["names"])):
            if g["who"] is None:
                self.final("marked by the adapter as its own" if g["marked"] >= heap.LEAST_GROWTH else "less than the bar by who made it", g, len(g["ways"]))
            else:
                if not g.pop("sole"):
                    self.in_two |= {fingerprint(w, w.state) for w in g["ways"]}
                del g["marked"]
                self.enter(g)

    def enter(self, g):
        self.place_of(g)
        g |= self.beside_its_calls(g) if g["sure"] and len(g["names"]) > 1 else {}
        case = text([self.name_of(g), g["size"], g["sure"], self.maker_known(g), same_size(g["bytes"] * g["size"]), g.get("by"), self.form(g).labels if len(g["names"]) == 1 else None])
        g["case"] = hashlib.blake2b(case.encode(), digest_size=6).hexdigest()
        number, new = self.cases.get(g["case"]), g["ways"]
        if number in self.groups:
            self.groups[number]["ways"] += new
        elif self.fate.get(number) == "on" and self.maker_known(g):
            self.final(MERGED, g, len(new))
        else:
            self.new(g, state="behind" if "by" in g else "new")
            number = self.cases[g["case"]] = g["id"]
        if len(g["names"]) == 1:
            self.alone(g, new, number)

    def other_part(self, g, size):
        mark = fingerprint(self.form(g), g["from"])
        if size >= heap.LEAST_GROWTH and mark not in self.in_two:
            self.in_two.add(mark)
            self.enter({**{k: g[k] for k in ("names", "few", "sent", "ins", "rise")}, "sure": False, "maker": "asked at first", "who": other(g["who"]), "bytes": size / g["size"], "ways": [self.form(g)]})

    def new(self, g, rounds=0, state="new"):
        self.number += 1
        g |= {"id": self.number, "state": state, "rounds": rounds, "asked": 0, "list": "free" if g["sent"] <= 0 else {"component": "stays", "outside": "outside"}[g["who"]]}
        self.groups[g["id"]] = self.place_of(g)

    def alone(self, g, ways, number):
        for state in {w.state for w in ways}:
            rows, row = self.singles.setdefault(text([state, ways[0].labels[0]]), []), [g["size"], g["bytes"], number, g["who"]]
            if row not in rows:
                rows.append(row)

    def rows_of(self, w, who):
        return [[r for r in self.singles.get(text([w.state, x]), ()) if r[0] == size and r[3] == who] for x, size in zip(w.labels, (1, w.size))]

    def beside_its_calls(self, g):
        w = self.form(g)
        first, second = ([r for r in l if r[1] * r[0] >= heap.LEAST_GROWTH] for l in self.rows_of(w, g["who"]))
        whole, best = g["bytes"] * w.size, {}
        beyond = [whole]
        for a in (None, *first):
            for b in (None, *second):
                calls = {**({0: a[1]} if a else {}), **({1: b[1] * w.size} if b else {})}
                beyond += [max(0, whole - x) for x in (*calls.values(), sum(calls.values())) if whole - x > -heap.LEAST_GROWTH]
                by = no_more(whole, calls)
                more = max(0, whole - sum(calls[i] for i in by or ()))
                if by and (not best or (len(by), more) < (len(best["by"]), best["more"])):
                    best = {"more": more, "by": [(a, b)[i][2] for i in by], "told": [*dict.fromkeys(w.names[i] for i in by)], "less": max(0, sum(calls[i] for i in by) - whole)}
        return {"rank": min(beyond) / w.size, **best}

    def take_high(self, peaks):
        for g in peaks:
            if g["bytes"] < LEAST_PEAK or g["bytes"] < MORE_THAN_SENT * g["sent"]:
                self.final("mostly the adapter's or below the bar by who made it", {**g, "bytes": g["first"]}, len(g["ways"]), peak=True)
            else:
                self.high.append(self.place_of({**g, "asked": 0}))

    def parts(self, w):
        where = [*(("before", i) for i in range(len(w.before))), *(("tail", i) for i in range(len(w.tail)))]
        mine = [spot for spot in where if last_call(getattr(w, spot[0])[spot[1]])["c"] in w.names]
        first, second = mine[0], mine[-1]
        left = lambda drop: {k: [z for i, z in enumerate(getattr(w, k)) if (k, i) != drop] for k in ("before", "tail")}
        times = lambda steps: times_called(steps, {*w.names})
        alike = w.names[0] == w.names[1] and w.labels[0] == w.labels[1]
        out = []
        for i, drop in ((1, first),) if alike else ((0, second), (1, first)):
            rest = left(drop)
            if first != second and any(last_call(z)["c"] in w.names for z in rest["tail"]):
                out.append((i, w._replace(names=[w.names[i]], labels=[], **rest), times(w.tail) / times(rest["tail"]) if alike else 1))
        return out

    @staticmethod
    def title(w, i):
        if w.names[0] != w.names[1] or w.labels[0] == w.labels[1]:
            return w.names[i]
        try:
            change = json.loads(w.labels[i][1])
        except ValueError:
            change = {}
        return f"{w.names[i]} " + (" ".join(f"{k}={v}" for k, v in change.items()) if change else "in its plainest form")

    def from_the_begin(self, w):
        return w._replace(state=0, before=[*self.states[w.state], *w.before])

    def measured(self, ways, most_heap=None):
        out = []
        cap = max(1, self.looks.money() // len(ways))
        for w, a in self.run(ways, "worker_full", only=heap.LOOK_FIELDS, cap=cap, most_heap=most_heap):
            l = (a or {}).get("loop", {})
            if l and "made" not in l and w.state:
                l = next(((a or {}).get("loop", {}) for _, a in self.run([self.from_the_begin(w)], "worker_full", only=heap.LOOK_FIELDS, cap=self.looks.money(), most_heap=self.look_heap)), {})
            n = max(0, len(l.get("ins", ())) - bool((a or {}).get("stopped")))
            out.append({"n": n, "full": bool((a or {}).get("heap_limit")), **{k: l["made"][k][:n] for k in MAKERS}, "loop": l} if "made" in l else None)
        return out if len(out) == len(ways) else None

    def compared(self, w, who, whole, others, rate, slack=lambda v: 0):
        n = min([whole["n"], *(int(x["n"] / f) for (_, _, f), x in others)])
        if n < 2:
            return None
        mine, near = rate(whole[who][:n]), max(heap.LEAST_GROWTH, slack(whole[who][:n]))
        each = {i: rate(x[who][:max(2, round(n * f))]) * f for (i, _, f), x in others}
        calls = {i: v / f for (i, _, f), v in zip((o for o, _ in others), each.values())}
        if len(others) == 1 and others[0][0][2] > 1:
            calls[1 - others[0][0][0]] = each[others[0][0][0]] - calls[others[0][0][0]]
        by = no_more(mine, calls, near)
        return {"rounds": n, "alone": {self.title(w, i): round(v) for i, v in each.items()}, "beyond": round(mine - sum(calls.values())), "by": by, "told": [*dict.fromkeys(w.names[i] for i in by or ())], "more": max(0, mine - sum(calls[i] for i in by or ())), "less": max(0, sum(calls[i] for i in by or ()) - mine)}

    def rounds_for(self, g, wanted, others=1):
        fit = int(self.looks.money() / others / loops.Loops.price({"ins": max(1, g["ins"])}, 1))
        return wanted if fit >= wanted else fit if self.time_for_looks >= FAIR_TIME_S else 0

    def later(self, gs):
        ways, spans = [], []
        for g in gs:
            w = self.form(g)
            others = self.parts(w) if len(w.names) > 1 else []
            making = [z for z in w.tail if last_call(z)["c"] in self.s.build] if g["who"] == "outside" else []
            rounds = self.rounds_for(g, max(g["rounds"], LATER_ROUNDS if w.size == 1 else LATER_ROUNDS_OF_MANY), len(gs) * (1 + len(others)))
            if rounds < LEAST_ROUNDS:
                spans.append(rounds > 0)
                continue
            spans.append((len(ways), others, bool(making)))
            ways += [w._replace(rounds=rounds), *(x._replace(rounds=math.ceil(rounds * f)) for _, x, f in others), *([w._replace(tail=making, rounds=rounds)] if making else [])]
        found = self.measured(ways) if ways else []
        if found is None:
            return [None] * len(gs)
        out = []
        for g, span in zip(gs, spans):
            if isinstance(span, bool):
                out.append({"few": True} if span else None)
                continue
            i, others, making = span
            whole, rest = found[i], found[i + 1:i + 1 + len(others)]
            if whole is None or whole["n"] < LEAST_ROUNDS or whole["full"] or None in rest:
                out.append({"few": True} if whole and whole["full"] else None)
                continue
            r = self.in_a_whole_look(g, whole, others, rest)
            if making and (made := found[i + 1 + len(others)]):
                r["objects"] = round(over_the_later_half(made["outside"]))
            out.append(r)
        return out

    def in_a_whole_look(self, g, whole, others, rest):
        goes = {k: growth(whole, k, self.s) for k in MAKERS[:2]}
        who = other(g["who"]) if not self.maker_known(g) and not goes[g["who"]] and goes[other(g["who"])] else g["who"]
        r = {"rounds": whole["n"], "who": who, "on": judged(whole, who, self.s)["on"], "other": goes[other(who)]}
        return {**r, "pair": self.compared(self.form(g), who, whole, [*zip(others, rest)], over_the_later_half)} if r["on"] and others else r

    def few(self, g):
        w = self.form(g)
        wanted = max(g["rounds"], LATER_ROUNDS if w.size == 1 else LATER_ROUNDS_OF_MANY)
        rounds = self.rounds_for(g, wanted)
        if rounds < 2:
            return None
        others = self.parts(w) if len(w.names) > 1 else []
        found = [x and x[0] for x in [self.measured([y._replace(rounds=math.ceil(rounds * f))], self.look_heap) for y, f in [(w, 1), *((y, f) for _, y, f in others)]]]
        whole, *rest = found
        if None in found:
            return None
        if whole["n"] >= wanted and not whole["full"] and min([whole["n"], *(x["n"] for x in rest)]) >= LEAST_ROUNDS:
            return {**self.in_a_whole_look(g, whole, others, rest), "whole": True}
        n, filled = whole["n"], lambda k: whole["full"] and (whole["n"] < 2 or climb(whole[k]) >= climb(whole[other(k)]))
        said = {k: in_few_rounds(whole[k], filled(k)) for k in MAKERS[:2]}
        who = other(g["who"]) if not self.maker_known(g) and not said[g["who"]][1] and said[other(g["who"])][1] else g["who"]
        word, size = said[who]
        rate = size if word == "grows" else 0
        out = {"rounds": n, "who": who, "other": said[other(who)][1], "sent": round(statistics.fmean(whole["loop"]["sent"][:n] or whole["loop"]["sent"] or [0]), 1) or g["sent"]}
        if word == "ends":
            return {**out, "on": False}
        if word == "unknown" and not filled(who):
            return {**out, "size": size, "why": "too few rounds fit into the time to say whether it goes on"}
        out |= {"on": True, "beside": round(climb(whole["outside"])) if n > 1 else 0, "bytes": round(rate)}
        if others and rate:
            out["pair"] = self.compared(w, who, whole, [*zip(others, rest)], over_the_later_half, uneven)
        pair = out.get("pair") or {"rounds": 0, "by": None}
        if others and (pair["rounds"] <= 2 or pair["by"] and pair["rounds"] < LEAST_ROUNDS) and (rate or w.size > 1 or any(x["full"] and x["n"] <= 2 for x in rest)):
            return {**out, "size": size, "why": "too few rounds fit into the memory or the time to compare it with its calls alone"}
        if not rate and w.size > 1:
            return {**out, "size": size, "why": f"rounds of {w.size} calls of which hardly any fit into the memory or the time"}
        if not rate:
            out |= {"bytes": round(size or self.look_heap / (n + 1)), "large": True, "at_least": not size}
        return out

    def place(self, w):
        return {"how": w.how + f", {w.life:,} s between the rounds" * bool(w.life), "behind": w.state, "front": len(self.states[w.state]), "standing": self.standing(w)}

    def row(self, g, rounds=SEEN_ROUNDS):
        w = self.form(g)
        p = loops.looped([*self.states[w.state], *w.before], w.tail, rounds, life=w.life)
        rise = max(g["rise"], g["bytes"] * w.size)
        return {"call": ", ".join(w.names), "part": g["who"], **self.place(w), "program": {"steps": p["steps"], "loop": p["loop"]}, "pass_s": w.life, "sent": g["sent"], self.s.sent: round(g["sent"]), "ins": g["ins"], "heap_rise": rise, "heap_rise_rounds": rounds, "heap_rise_end": rise, "heap_rise_last": rounds}

    def look(self, g):
        if g["who"] == "outside":
            rounds = self.rounds_for(g, heap.LONG_ROUNDS)
            if not rounds:
                return None
            found = self.measured([self.form(g)._replace(rounds=rounds)], self.look_heap)
            if not found or not found[0] or found[0]["n"] < LEAST_ROUNDS:
                return None
            x = found[0]
            d = judged(x, "outside", self.s)
            if x["full"] and not d["on"] and x["n"] < LATER_ROUNDS:
                return {"few": True}
            return {**self.row(g), **d, "rounds": x["n"], "other": growth(x, "component", self.s), "heap": round(max(d["heap_own"], d.get("heap_open", 0)), 1)}
        row = self.row(g, SEEN_ROUNDS if g["size"] == 1 else ROUNDS_OF_MANY)
        found = self.looks.kept_by_the_component(row)
        if not found or not found.get("heap_rounds"):
            return None
        row |= found
        if heap.looks_on(row):
            more = self.looks.kept_for_long(row)
            if not more and self.time_for_looks < FAIR_TIME_S:
                return None
            row |= more or {}
        if "heap_own" not in row or heap.rounds_seen(row) < (LATER_ROUNDS if self.time_for_looks < FAIR_TIME_S else 1):
            return None
        if not (heap.goes_on(row) or heap.undecided(row)) and heap.rounds_seen(row) < (LATER_ROUNDS if g["size"] == 1 else LATER_ROUNDS_OF_MANY):
            return {"few": True}
        return {**row, "rounds": heap.rounds_seen(row), "on": (heap.goes_on(row) or heap.undecided(row)) and not only_at_the_end(row, heap.rounds_seen(row)), "other": row.get("heap_outside", 0), "heap": round(max(row["heap_own"], row.get("heap_open", 0)), 1), "word": worded(row)}

    def highest(self, g):
        w = self.form(g)
        rounds = lambda n: copied_all(w.tail) if n == 1 else [{"n": n, "s": loops.rounds_in_one(w.tail, n)}]
        at_first = renamed(self.s, rounds(g["round"] + 1), lambda kind, v: {"r": 0} if v.get("r") else {})
        again = renamed(self.s, w.tail, lambda kind, v: {"b": v.get("b", 0) + v["r"] * (g["round"] + 1), "r": 0} if v.get("r") else {})
        steps, limits = [*self.states[w.state], *w.before, *at_first], {"digest": "none", "only": PEAK_FIELDS, "max_heap": self.look_heap}
        cap = 2 * self.price[w.state] + FULL_FACTOR * TRY_CAP
        if w.life:
            p = loops.looped([*self.states[w.state], *w.before], w.tail, g["round"] + 1, life=w.life)
            a = self.e.ask({**limits, **p, "max_heap": self.state_heap}, cap, exe="worker_full") or {}
            c = peak_of(a, g["call"])
            sent = sum(z.get("sent", 0) for z in a.get("steps", ()))
            row = {"call": g["call"], **self.place(w), "program": {"steps": p["steps"], "loop": p["loop"]}, **c, "sent": sent, "rate": round(c["heap"] / max(1, sent), 1), "rounds": g["round"] + 1, "later": c["heap"], "top": a.get("calls", {}).get(g["call"], {}).get("top_peak", 0)}
            return {"row": row if row["heap"] >= LEAST_PEAK and row["heap"] >= MORE_THAN_SENT * sent > 0 else None} if c["heap"] else None
        a = self.e.ask({**limits, "steps": steps, "max_heap": self.state_heap, "tries": [{**limits, "steps": again, "max_ins": int(FULL_FACTOR * TRY_CAP)}]}, cap, exe="worker_full")
        if not a or not a.get("ok") or g["call"] not in a.get("calls", {}):
            return None
        c, later = peak_of(a, g["call"]), peak_of((a.get("tries") or [{}])[0], g["call"])
        sent = sum(z.get("sent", 0) for z in a["steps"][:c["step"] + 1])
        row = {"call": g["call"], **self.place(w), "program": {"steps": steps[:c["step"] + 1]}, **c, "sent": sent, "rate": round(c["heap"] / max(1, sent), 1), "rounds": g["round"] + 1, "later": later["heap"], "top": a["calls"][g["call"]].get("top_peak", 0)}
        return {"row": row} if row["heap"] >= LEAST_PEAK and row["heap"] >= MORE_THAN_SENT * sent > 0 else {"row": None}

    @staticmethod
    def rate(g):
        return g.get("rank", g["bytes"]) * (1 if "call" in g else g["size"]) / (g["sent"] if g["sent"] > 0 else 1)

    def line_near(self, what, g, size, rate=None):
        name, standing = g["call"] if "call" in g else ", ".join(g["names"]), g["standing"]
        near = [d for d in self.lines[what] if size and d["call"] == name and d["standing"] == standing and ("call" in g or d["part"] == g["who"]) and self.settled(what, d) and not another(d, size, 1 if what == "peaks" else g["size"]) and (rate is None or rate < APART * d["rate"])]
        return min(near, key=lambda d: abs(math.log(d["each"] / size)), default=None)

    @staticmethod
    def settled(what, d):
        return 2 * d["later"] >= d["heap"] if what == "peaks" else d["word"] in ("grows", "grows so far", "rises")

    def name_in(self, d, g, size, looked, n):
        d["alike" if looked == "alike" else "others"] = d.get("alike" if looked == "alike" else "others", 0) + n
        if looked != "alike" and len(d.setdefault("forms", [])) < FORMS_NAMED:
            d["forms"].append([self.form(g).how, round(size * (1 if "call" in g else g["size"])), bool(looked)])

    def ran_alone(self, g, rounds):
        if len(g["names"]) == 1 and rounds >= LEAST_ROUNDS:
            self.heard |= {*g["names"]}

    @staticmethod
    def name_of(g):
        return text([g["names"], g.get("who"), g["standing"]])

    def decide(self, g, state, fate, size=None, more=0, every=False):
        self.looked[self.name_of(g)] += 1
        n = len(g["ways"]) if every else 1
        self.final(state, g, n, size, more=more)
        self.fate[g["id"]] = fate
        del self.groups[g["id"]]
        rest, seen = g["ways"][n:], [*g.get("seen_labels", ()), self.labels_of(g["ways"][0])]
        if rest and fate == "on" and self.all_by_one(g):
            self.final(MERGED, g, len(rest), size)
        elif rest:
            rest.sort(key=lambda w: self.labels_of(w) in seen)
            self.new({**{k: g[k] for k in ("names", "sure", *["maker"] * self.all_by_one(g), "few", "sent", "ins", "rise", "who", "bytes", "rank", "size", "standing", "case") if k in g}, "ways": rest, "from": self.state_of(rest[0]), "seen_labels": seen}, max(LATER_ROUNDS, self.rounds_of(fate)))
            self.cases[g["case"]] = self.number
        elif fate != "on":
            self.cases.pop(g["case"], None)

    def told(self, g, d):
        self.ran_alone(g, d["rounds"])
        what, size, n = g["list"], d["heap"] / g["size"], len(g["ways"])
        d |= {"each": round(size, 1), "rate": round(d["heap"] / (d["sent"] if d["sent"] > 0 else 1), 1), **{k: g[k] for k in ("alone", "beyond", "objects") if k in g}}
        d.pop("on", None)
        near = next((x for x in self.lines[what] if x["call"] == d["call"] and x["standing"] == d["standing"] and self.settled(what, x) == self.settled(what, d) and x["part"] == d["part"] and not another(x, size, g["size"])), None)
        if near:
            if size > near["each"] + heap.LEAST_GROWTH:
                before = {**near}
                near.clear()
                near |= {**d, "others": before.get("others", 0) + before.get("alike", 0) + 1, "forms": [[before["how"], round(before["heap"]), True], *before.get("forms", [])][:FORMS_NAMED]}
            else:
                self.name_in(near, g, size, True, 1)
            state = "named in the line of its call, looked at"
        elif alone := self.undecided_alone(what, g, d):
            pair = ", ".join(g["names"])
            alone.setdefault("beside", {})[pair] = max(round(d["heap"]), alone.get("beside", {}).get(pair, 0))
            return self.decide(g, "not decided, like a call of it alone", "undecided", size)
        else:
            near, state = d, "told in a line of its own"
            self.lines[what].append(d)
        fate = "on" if self.settled(what, d) else f"undecided {self.until_decided(d)}"
        if fate == "on" and n > 1 and self.all_by_one(g):
            self.name_in(near, g, size, "alike", n - 1)
        self.decide(g, state, fate, size)

    @staticmethod
    def until_decided(d):
        return min(heap.MOST_ROUNDS, heap.wanted_rounds(d)[0]) if "heap_own" in d else heap.LONG_ROUNDS

    def undecided_alone(self, what, g, d):
        if len(g["names"]) < 2 or self.settled(what, d) or g.get("beyond", 0) >= heap.LEAST_GROWTH:
            return None
        return next((x for x in self.lines[what] if x["call"] in g["names"] and x["standing"] == d["standing"] and not self.settled(what, x) and x.get("word") != "large"), None)

    def ended(self, g, rounds, how="ends", fate="ended", size=None):
        self.ran_alone(g, rounds)
        self.decide(g, "without growth in a longer look" if g.get("dear") and how == "ends" else how, f"{fate} {rounds}", size, more=rounds)

    def jobs_now(self):
        most = JOBS_PER_PROCESS * self.e.jobs
        fresh, on, few, weigh = [], [], [], []
        name = lambda g: text([g["list"], g["who"], g["names"], g["standing"]])
        once = {name(g) for g in self.groups.values() if g["size"] == 1}
        for g in self.by_turns(g for g in self.groups.values() if g["state"] != "behind"):
            if g["state"] == "to weigh":
                weigh.append(g)
                continue
            near = self.line_near(g["list"], g, g["bytes"]) if self.all_by_one(g) and (g["state"] == "new" or not g.get("beyond")) else None
            if near and not (g["few"] and near.get("word") == "large"):
                self.name_in(near, g, g["bytes"], False, len(g["ways"]))
                self.decide(g, "named in the line of its call, not looked at", "not looked at", every=True)
                continue
            if g["size"] > 1 and name(g) in once:
                continue
            (few if g["few"] else on if g["state"] == "on" else fresh).append(g)
        lots, by_state = [], collections.defaultdict(list)
        for g in fresh:
            if g["rounds"] > LATER_ROUNDS:
                lots.append([g])
                continue
            l = by_state[g["from"]]
            l.append(g)
            if sum(len(x["names"]) + 1 for x in l) >= TRIES_PER_ASK:
                lots.append(by_state.pop(g["from"]))
        lots += by_state.values()
        high = []
        for g in sorted(self.high, key=self.rate, reverse=True):
            if near := self.line_near("peaks", g, g["bytes"], self.rate(g)):
                self.name_in(near, g, g["bytes"], False, len(g["ways"]))
                self.final("named in the line of its call, not looked at", g, len(g["ways"]), peak=True)
                self.high.remove(g)
            elif all([x["call"], x["standing"]] != [g["call"], g["standing"]] for x in high):
                high.append(g)
        first = lambda gs: [*{name(g): g for g in sorted(gs, key=self.rate)}.values()][::-1]
        turns = [("look", g) for g in first(on)], [("few", g) for g in first(few)], [("later", l) for l in lots], [("highest", g) for g in high], [("weigh", weigh[i:i + WAYS_PER_LOT * 2]) for i in range(0, len(weigh), WAYS_PER_LOT * 2)]
        return [x for l in itertools.zip_longest(*turns) for x in l if x][:most]

    def work(self, job):
        kind, g = job
        try:
            if kind == "weigh":
                return self.weighed([Seen(self.form(x), SEEN_ROUNDS, x["rise"], x["sent"], x["ins"]) for x in g], [])
            return getattr(self, kind)(g)
        except heap.UNREADABLE as x:
            return {"why": f"{type(x).__name__} {x}"}

    def nothing(self, g, why=None, late=False, size=None):
        if not why and (late or self.time_for_looks < FAIR_TIME_S):
            return
        g["asked"] += 1
        if why or g["asked"] >= LOOKS_PER_LEAD:
            self.ended(g, 0, f"no answer: {why or 'none in three longer looks'}", "none", size)

    def answered(self, job, r, late):
        kind, g = job
        why = r.get("why") if isinstance(r, dict) else None
        if kind == "later":
            for x, found in zip(g, r if isinstance(r, list) else [None] * len(g)):
                self.answer_later(x, found, why, late)
        elif kind == "look":
            if r is None or why:
                self.nothing(g, why, late)
            elif r.get("few"):
                g["few"] = True
            else:
                self.other_part(g, r.pop("other"))
                self.seen_long_enough(g, r) if r["on"] else self.ended(g, r["rounds"])
        elif kind == "few":
            self.answer_few(g, r, why, late)
        elif kind == "highest":
            self.answer_high(g, r, why, late)
        elif kind == "weigh":
            if isinstance(r, tuple):
                for x in g:
                    del self.groups[x["id"]]
                self.take_items(r[0].values())

    def seen_long_enough(self, g, d):
        until = self.until_decided(d)
        if len(g["names"]) > 1 and g.get("beyond", 0) >= heap.LEAST_GROWTH and not self.settled(g["list"], d) and not g.get("long") and until > d["rounds"]:
            return g.update(state="new", rounds=until, long=True)
        self.told(g, d)

    def answer_later(self, g, r, why, late):
        if r is None:
            return self.nothing(g, why, late)
        if r.get("few"):
            g["few"] = True
            return
        self.made_by(g, r["who"])
        g["list"] = "free" if g["sent"] <= 0 else {"component": "stays", "outside": "outside"}[g["who"]]
        g["seen"] = r["rounds"]
        self.other_part(g, r["other"])
        if not r["on"]:
            return self.ended(g, r["rounds"])
        if "objects" in r:
            g["objects"] = r["objects"]
        self.paired(g, r) or g.update(state="on")

    def paired(self, g, r):
        p = r.get("pair")
        if not p:
            return False
        if p["by"]:
            over = [[row[2] for row in l] for l in self.rows_of(self.form(g), g["who"])]
            by = [n for i in p["by"] for n in over[i]]
            fates = [self.fate.get(n, "") for n in by]
            until = lambda word: max([heap.LONG_ROUNDS, *map(self.rounds_of, fates)]) if any(f.startswith(word) for f in fates) else 0
            if g["rounds"] < until("ended"):
                g["rounds"] = until("ended")
            elif g["rounds"] < until("undecided") and self.first_of_its_name(g):
                g["rounds"] = until("undecided")
            else:
                g |= {"state": "behind", "by": [n for n, f in zip(by, fates) if f == ""], "told": p["told"], "more": p["more"], "less": p["less"]}
            return True
        g |= {"alone": p["alone"], "beyond": p["beyond"]}
        return False

    def made_by(self, g, who):
        for row in (row for row in self.singles.get(text([g["from"], self.form(g).labels[0]]), ()) if row[2] == g["id"]):
            row[3] = who
        g |= {"who": who, "maker": g.get("maker", "asked in its look")}

    def answer_few(self, g, r, why, late):
        if r is None or "who" not in r:
            return self.nothing(g, why, late)
        if r.get("whole"):
            g["few"] = False
            return self.answer_later(g, r, why, late)
        self.made_by(g, r["who"])
        g["sent"] = r["sent"]
        g["list"] = "free" if g["sent"] <= 0 else {"component": "stays", "outside": "outside"}[g["who"]]
        self.other_part(g, r["other"])
        if why:
            return self.nothing(g, why, late, r["size"] / g["size"] or None)
        if not r["on"]:
            return self.ended(g, r["rounds"])
        if p := r.get("pair"):
            if p["by"]:
                g |= {"state": "behind", "by": [], "told": p["told"], "more": p["more"], "less": p["less"], "measured": r["bytes"] / g["size"]}
                return None
            g |= {"alone": p["alone"], "beyond": p["beyond"]}
        row = {**self.row(g), "heap": r["bytes"], "rounds": r["rounds"], "sent": g["sent"], self.s.sent: round(g["sent"])}
        if r.get("large"):
            row |= {"word": "large", "at_least": r["at_least"], **({"maker": "unknown"} if not r["rounds"] and not g["sure"] else {})}
        else:
            row |= {"word": "grows so far", "heap_rise": r["bytes"], "heap_rise_end": r["bytes"], "heap_rise_rounds": r["rounds"], "heap_rise_last": r["rounds"], "heap_own": r["bytes"], "heap_steady": r["bytes"], "heap_outside": r["beside"], "heap_returned": 0, "heap_rounds": r["rounds"], "heap_done": 1}
        self.told(g, row)

    def answer_high(self, g, r, why, late):
        n = len(g["ways"])
        if r is None or why:
            g["asked"] += bool(why) or not late and self.time_for_looks >= FAIR_TIME_S
            if why or g["asked"] >= LOOKS_PER_LEAD:
                self.high.remove(g)
                self.final(f"no answer: {why or 'none in three tries'}", g, n, peak=True)
            return
        self.high.remove(g)
        d = r["row"]
        if not d:
            return self.final("below the bar when it ran again", g, n, peak=True)
        d["each"] = d["heap"]
        near = next((x for x in self.lines["peaks"] if x["call"] == d["call"] and x["standing"] == d["standing"] and self.settled("peaks", x) == self.settled("peaks", d) and not apart(x["heap"], d["heap"]) and d["rate"] < APART * x["rate"]), None)
        if near:
            self.name_in(near, g, d["heap"], True, 1)
        else:
            self.lines["peaks"].append(d)
        self.final("named in the line of its call, looked at" if near else "told in a line of its own", g, 1, peak=True)
        if n > 1:
            self.name_in(near or d, g, d["heap"], "alike", n - 1)
            self.final("merged, as many bytes by the same maker as a form that is told", g, n - 1, peak=True)

    @staticmethod
    def rounds_of(fate):
        return int(fate.split()[-1]) if fate.split()[-1:] and fate.split()[-1].isdigit() else 0

    def first_of_its_name(self, g):
        name = text([g["names"], g["standing"], g["who"]])
        new = name not in self.long
        self.long.add(name)
        return new

    def settle(self):
        for g in [g for g in self.groups.values() if g["state"] == "behind"]:
            fates = [self.fate.get(n, "") for n in g["by"]]
            until = max(LATER_ROUNDS, *map(self.rounds_of, ["", *fates]))
            if any(f.startswith(("ended", "none")) or f in ("gone", "not looked at") for f in fates) or any(f.startswith("undecided") for f in fates) and self.first_of_its_name(g):
                g.update(state="new", rounds=until)
            elif all(fates):
                for call in g["told"]:
                    pairs_of = self.also.setdefault(f"{'outside' if g['who'] == 'outside' else 'stays'} {call}", {})
                    known = pairs_of.get(", ".join(g["names"]), [0, 0])
                    pairs_of[", ".join(g["names"])] = [max(round(g["more"]), known[0]), max(round(g["less"]), known[1])]
                self.decide(g, "less than both its calls leave alone together" if g["less"] >= heap.LEAST_GROWTH else "explained by its calls alone", "explained", g.get("measured"), more=max(g["more"], g["less"]), every="seen" not in g)

    def confirm(self, seconds, turns=6):
        with self.budget.phase("look", seconds=seconds):
            self.looks.most_money, self.time_for_looks = self.looks.money(), self.budget.remaining_s()
            self.settle()
            for _ in range(turns):
                jobs = [] if self.budget.exhausted() else self.jobs_now()
                if not jobs:
                    return
                found = self.e.map(lambda job: (self.work(job), self.budget.exhausted()), jobs)
                for job, (r, late) in zip(jobs, found):
                    self.answered(job, r, late)
                self.settle()

    @staticmethod
    def front_of(u):
        return text([*u[1:3]])

    @staticmethod
    def mark(u):
        return text([u[0], u[1] if u[0] == "alone" else bool(u[1]), *u[2:]])

    def waits(self):
        return sum(len(g["ways"]) for g in self.groups.values()), sum(len(g["ways"]) for g in self.high)

    def search(self, others=False, first=False):
        if any(self.waits()):
            self.confirm(SWEEP_SHARE * self.budget.remaining_s())
        if first or not self.tried:
            with self.budget.phase("first", seconds=self.budget.remaining_s() * (1 if first else FIRST_PASS_SHARE)):
                self.passed(others, True, math.inf)
        for most in () if first else (FIRST_TURN_SHARE * self.budget.remaining_s(), math.inf):
            self.passed(others, False, most)
        while not self.budget.exhausted() and any(self.waits()):
            now = lambda: (self.number, self.waits(), sum(g["asked"] for g in (*self.groups.values(), *self.high)))
            before = now()
            self.confirm(self.budget.remaining_s())
            if before == now():
                break
        return self.result(others, first)

    def passed(self, others, first, most):
        self.left, group = [], []
        for u in self.units(others, first):
            if u is None:
                self.sweep(group, math.inf if group and group[0][0] == "pairs own plain" else most, first)
                group = []
            elif self.mark(u) not in self.done:
                group.append(u)

    def part_of_sweep(self, u, first):
        if self.budget.remaining_s() <= 2 * self.price[u[1]] / INSTRUCTIONS_PER_SECOND:
            return None
        return self.screened(u, first)

    def sweep(self, group, most, first):
        if not group or self.budget.exhausted():
            self.left += group
            return
        left = self.budget.remaining_s()
        with self.budget.phase(group[0][0].split()[0], seconds=min(most, SWEEP_SHARE * left)):
            by_state = collections.defaultdict(list)
            for u in group:
                by_state[u[1]].append(u)
            lots = [*by_state.values()] if len(by_state) >= self.e.jobs else [[u] for u in group]
            group, found = [u for lot in lots for u in lot], [out for l in self.e.map(lambda lot: [self.part_of_sweep(u, first) for u in lot], lots) for out in l]
        for u, out in zip(group, found):
            if out:
                self.take(u, out)
            if not out or not out["whole"]:
                self.left.append(u)
        self.confirm(min(most, SWEEP_SHARE * self.budget.remaining_s()))
        self.log(f"{group[0][0]}{' behind states' * bool(group[0][1])}: {sum(bool(x and x['whole']) for x in found)} of {len(group)} parts through, {self.counts['programs']:,} programs so far, {time.time() - self.looks.start:.0f} s")

    def by_turns(self, gs):
        seen = collections.Counter()
        out = []
        for g in sorted(gs, key=lambda g: (len(g.get("seen_labels", ())), -self.rate(g))):
            name = self.name_of(g)
            out.append((self.looked[name] + seen[name], g))
            seen[name] += 1
        return [g for _, g in sorted(out, key=lambda t: t[0])]

    def result(self, others, first):
        every, calls = set().union(*self.ran.values()), swept(self.s)
        through = {call for kind, _, call, rank in map(json.loads, self.done) if kind == "pairs own plain"}
        shared = [(a, b) for a in calls for b in calls if owner(a, b, self.sharing) == self.name]
        for k, l in self.lines.items():
            for d in l:
                d["also"] = self.also.get(f"{k} {d['call']}", {})
        used = {n for g in self.groups.values() for n in g.get("by", ())} | {r[2] for l in self.singles.values() for r in l} | {*self.cases.values()}
        groups, high, book = self.kept(self.groups.values(), self.high)
        return {"component": self.name, "sent": self.s.sent, "one": self.s.one, **{k: sorted(l, key=order) for k, l in self.lines.items()}, "done": sorted(self.done), "left": len(self.left), "ran": {n: sorted(l) for n, l in self.ran.items() if n in self.states},
                "ends": self.ends, "singles": self.singles, "also": self.also, "fate": {n: f for n, f in self.fate.items() if n in used}, "cases": self.cases, "looked": self.looked, "queue": len(self.groups), "number": self.number, "in_two": "".join(sorted(self.in_two)), "counts": {k: v for k, v in {**self.counts, "second part": len(self.in_two)}.items() if v}, "waiting": self.waits(),
                "groups": groups, "high": high, "book": book, "tried": {k: "".join(sorted(l)) for k, l in self.tried.items()}, "stamp": self.stamp, "heard": sorted(self.heard), "unpaired": [a for a in calls if a not in through], "long": sorted(self.long),
                "others": others, "first": first, "states": [n for n in self.states if n], "never": [c for c in calls if c not in every], "unheard": [c for c in calls if c not in self.heard], "left_out": sum(not self.s.calls[c].get("auto") for c in self.s.outside), "clock": [round(x, 1) for x in getattr(self, "clock", (0, 0))],
                "turns": {"calls": [len(self.heard & {*calls}), len(calls)], "pairs": [sum(a in through for a, _ in shared), len(shared)], "parts": [len(self.done), len(self.done) + len(self.left)]}, "seconds": round(time.time() - self.looks.start, 1)}


def peak_of(a, call):
    c, steps = a.get("calls", {}).get(call, {}), a.get("steps", ())
    whole = {"heap": c.get("top_peak", 0), **{k: c.get(f, 0) for k, f in heap.PEAK_FIELDS.items() if k != "bytes"}, "confirmed": "own_peak" in c}
    if "own_peak" not in c:
        return whole
    own = {k: c.get(f, 0) for k, f in OWN_PEAK.items() if k != "bytes"}
    at = lambda d: (d["step"], d["at"])
    alone = steps[own["step"]] if own["step"] < len(steps) else {}
    beside = alone["peak"] if at(own) != at(whole) and alone.get("calls") == 1 and "peak" in alone else c["top_peak"]
    return max({**whole, "heap": min(c.get("top_own", 0), c["top_peak"])}, {**whole, **own, "heap": min(c["own_peak"], beside)}, key=lambda d: d["heap"])


NOT_KEPT = "component", "seconds", "clock"
QUEUES = "groups", "high"
SAID_OFTEN = "names", "who", "state", "list", "standing", "told", "call"
MERGED = "merged, about as many bytes by the same maker as a form that is told"
UNKNOWN_MAKER = " (by whom isn't known)"
OF_THE_QUEUE = "singles", "tried", "in_two", "cases", "looked", "fate", "book"


def order(d):
    return d.get("word") != "large", not d.get("confirmed", True), 2 * d.get("later", math.inf) < d["heap"], "word" in d and d["word"] not in ("large", "grows", "grows so far", "rises"), -d["rate"]


def packed(groups, book):
    columns = [k for k, _ in collections.Counter(k for g in groups for k in g).most_common()]
    value = lambda g, k: book.put(g[k]) if k in SAID_OFTEN else int(g[k]) if isinstance(g[k], bool) else g[k]
    rows = [[value(g, k) if k in g else None for k in columns] for g in groups]
    return {"columns": columns, "rows": [row[:max(i for i, v in enumerate(row) if v is not None) + 1] for row in rows]}


def unpacked(table, entries):
    return [{k: json.loads(text(entries[v])) if k in SAID_OFTEN else v for k, v in zip(table["columns"], row) if v is not None} for row in table["rows"]]


def read(path, key, whole=True):
    if not path or not Path(path).exists():
        return {}, False
    with open(path) as file:
        first = json.loads(next(file))
        lines = [first, *map(json.loads, file if whole else itertools.islice(file, first["brief"]))]
    last = {k: v for d in lines if d["what"] in ("waiting", "sweep") for k, v in d.items()}
    last |= {k: unpacked(last[k], last["book"]) for k in QUEUES if k in last}
    rows = {k: [{x: v for x, v in d.items() if x not in ("what", "list", "key")} for d in lines if d["what"] == "heap" and d["list"] == k] for k in LISTS}
    return {**last, "lines": rows} if last else {}, last.get("key") == key


def write(path, key, found):
    lines = [{"what": "sweep", "key": key, "at": round(time.time()), **{k: v for k, v in found.items() if k not in (*NOT_KEPT, *LISTS, *QUEUES, *OF_THE_QUEUE)}}]
    lines += [{"what": "heap", "list": k, "key": key, **d} for k in LISTS for d in found.get(k, ())]
    lines[0]["brief"] = len(lines) - 1
    if "book" in found:
        book = Book(found["book"])
        lines.append({"what": "waiting", **{k: packed(found[k], book) for k in QUEUES}, **{k: found[k] for k in OF_THE_QUEUE}, "book": book.entries})
    Path(path).parent.mkdir(parents=True, exist_ok=True)
    loops.in_one_piece(Path(path), "".join(json.dumps(d, separators=(",", ":")) + "\n" for d in lines))


def due(known, same, states, others):
    if not known or not same:
        return True
    return "without" not in known and bool(known["left"] or known["first"] or any(known["waiting"]) or others and not known["others"] or {*states} - {*known["states"]})


def own_part_done(known, same):
    return bool(known) and same and ("without" in known or not (known["left"] or known["first"]))


def where(d):
    out = [d["how"] + f", behind the state {d['behind']}" * bool(d["behind"])]
    if "alone" in d:
        out.append("alone " + ", ".join(f"{name} leaves {v:,}" for name, v in d["alone"].items()) + f", so {d['beyond']:,} a round stay beyond that" * (0 < d["beyond"] < d["heap"]))
    if d.get("alike"):
        out.append(f"{d['alike'] + 1:,} forms leave as much, looked at 1")
    if d.get("others"):
        out.append(f"{d['others']:,} other forms leave about as much: " + ", ".join(f"{how} {size:,}{'' if looked else f' in the first {SEEN_ROUNDS} rounds (not looked at)'}" for how, size, looked in d["forms"]) + ", ..." * (d["others"] > len(d["forms"])))
    if d.get("also"):
        more, less = (max(x[i] for x in d["also"].values()) for i in (0, 1))
        out.append(f"also in {len(d['also']):,} pairs that leave at most {more:,} bytes a round more than their calls alone" + f", some of them less than both together, by {less:,} at most" * (less >= heap.LEAST_GROWTH))
    if d.get("beside"):
        out.append(f"{len(d['beside']):,} pairs with it aren't decided either, the largest {max(d['beside'], key=d['beside'].get)} with {max(d['beside'].values()):,}")
    return "; ".join(out)


def peak_told(d, sent, one):
    first = f", only the first time, later {d['later']:,}" * (2 * d["later"] < d["heap"])
    return f"  {d['call']:28} {d['heap']:>15,} bytes, {d['rate']:,.0f} for each {one}, in a program of {d['sent']:,} {sent}{f', {heap.NOT_ONLY_ITS_OWN}' * (not d['confirmed'])}{first}: {where(d)}"


def line_told(d, sent, one):
    made = "made by whom isn't known" if d.get("maker") == "unknown" else "made outside the measured calls" if d["part"] == "outside" else "that the component made"
    large = f"  {d['call']:28} leaves {'at least ' * d.get('at_least', False)}{d['heap']:,} bytes a round {made}, for {d[sent]:,} {sent}, so much that only {d['rounds']:,} {'round' if d['rounds'] == 1 else 'rounds'} fitted into the memory or the time, whether that goes on isn't decided"
    return f"  {d['rate']:>12,.1f} for each {one}:" * (d["sent"] > 0) + (large if d["word"] == "large" else heap.loop_told(d, sent)) + f": {where(d)}"


TOLD_AS = {"stays": ("what stays on the heap, by bytes for each one sent", line_told), "free": ("what stays on the heap of rounds that send nothing", line_told), "peaks": ("most heap at once in one call, by bytes for each one sent", peak_told), "outside": ("may be kept: made outside the measured calls, not ranked with the others", line_told)}


def told_apart(rows):
    once = [d for d in rows if d.get("word") == "open"]
    making = [d for d in rows if 2 * d.get("objects", 0) >= d["heap"] and d not in once]
    return [d for d in rows if d not in once and d not in making], once, making


def accounts(found):
    counts, out, waiting = found["counts"], [], found["waiting"]
    largest = lambda names: ", ".join(f"{name} {size:,}" for name, (_, size, _) in sorted(names.items(), key=lambda t: -t[1][1])[:NAMES_TOLD])

    def states(kind, n):
        known = found["ends"].get(kind, {})
        rows = [(sum(x[0] for x in names.values()), state, names) for state, names in known.items()]
        left = {"programs": ("groups",), "peaks": ("high",)}[kind]
        some = {}
        for g in (g for k in left for g in found.get(k, ())):
            name = g["call"] if kind == "peaks" else Sweep.title_of(g)
            some[name] = [0, max(round(g["bytes"]), some.get(name, [0, 0])[1]), 0]
        rows += [(n, "waiting for a longer look, first next time" + f", in {found.get('queue', 0):,} groups with the same calls and size" * (kind == "programs"), some)] * bool(n)
        return rows, sum(n for n, *_ in rows)
    for kind, total, plain, title in (("programs", counts.get("rising", 0) + counts.get("second part", 0), 0, "rise or have no answer"), ("peaks", counts.get("peaks", 0), counts.get("peak: below the bar", 0) + counts.get("peak: nothing sent", 0), f"peaks from {LEAST_PEAK / 1e6:.0f} MB")):
        rows, known = states(kind, waiting[kind == "peaks"])
        if kind == "programs":
            out.append(f"{counts.get('programs', 0):,} programs: {counts.get('program: no growth', 0):,} without growth, {counts.get('rising', 0):,} {title}" + f", {counts.get('second part', 0):,} of them in two parts, what the component makes and what is made outside, each with its own state" * bool(counts.get("second part")) + missing(counts.get("programs", 0) - counts.get("program: no growth", 0) - counts.get("rising", 0)))
        else:
            out.append(f"{total:,} {title}: {counts.get('peak: below the bar', 0):,} not more than {MORE_THAN_SENT} times what is sent, {counts.get('peak: nothing sent', 0):,} where nothing is sent")
        most = lambda state, names: f" within {max((x[2] for x in names.values()), default=0):,} rounds at most" * (state == "ends") + f", at most {max((x[2] for x in names.values()), default=0):,} bytes a round {'more' if state[0] == 'e' else 'less'}" * state.startswith(("explained", "less than both"))
        out += [f"  {n:>9,} {state}{most(state, names)}" + f" (the largest, in bytes: {largest(names)})" * bool(names) for n, state, names in sorted(rows, key=lambda t: -t[0])]
        out[-1] += missing(total - plain - known)
    return out


def missing(n):
    return f"; THE SUM DOESN'T COME OUT, {abs(n):,} {'ARE MISSING' if n > 0 else 'TOO MANY'}" * bool(n)


def in_short(known):
    counts, waiting = known["counts"], known["waiting"]
    ends = collections.Counter()
    for state, names in known["ends"].get("programs", {}).items():
        ends[next((k for k in ("told", "named", "explained", "ends", "no answer") if state.startswith(k)), "others")] += sum(x[0] for x in names.values())
    missing = counts.get("rising", 0) + counts.get("second part", 0) - waiting[0] - sum(ends.values())
    return ", ".join([f"{counts.get('programs', 0):,} programs, {counts.get('rising', 0):,} rise or have no answer: {ends['told']:,} told, {ends['named']:,} named, {ends['explained']:,} explained by their calls, {ends['ends']:,} end, {ends['no answer']:,} without an answer, {ends['others']:,} others, {waiting[0]:,} waiting",
                      *[f"{known['left']:,} parts without a turn"] * bool(known["left"]), *[f"never ran: {', '.join(known['never'])}"] * bool(known["never"]), *[f"never ran their rounds alone: {', '.join(known['unheard'])}"] * bool(known["unheard"])]) + "; THE SUM DOESN'T COME OUT" * (bool(missing) or any("DOESN'T COME OUT" in line for line in accounts(known)))


def report(found, sent, one):
    out = []
    for k, (title, tell) in TOLD_AS.items():
        rows, once, making = told_apart(found.get(k, ()))
        out += [title] * bool(rows or once or making) + [heap.told(lambda: [tell(d, sent, one)])[0] for d in rows[:TOLD]] + [f"  {len(rows) - TOLD:,} more: " + ", ".join(f"{d['call']} {d['heap']:,.0f}" for d in rows[TOLD:])] * (len(rows) > TOLD)
        out += ["  one jump and nothing since, so it is full or doubles later: " + ", ".join(f"{d['call']} {d['heap_jump']:,.0f} bytes ({d['rounds']:,} rounds)" for d in once)] * bool(once)
        out += ["  from making the objects alone stays at least half as much, so this says nothing about the component: " + ", ".join(f"{d['call']} {d['heap']:,.0f} bytes" for d in making)] * bool(making)
    return out + summary(found)


def summary(found):
    never = found["never"]
    out = [f"calls that never ran: {', '.join(never)}"] * bool(never)
    out += [f"calls of which no program alone ran {LEAST_ROUNDS} rounds: {', '.join(found['unheard'])}"] * bool(found["unheard"])
    out += [f"calls whose pairs, with them as the first of the two, had no turn yet or not all of them: {', '.join(found['unpaired'])}"] * bool(found["unpaired"])
    out += [f"{found['left_out']:,} calls that nobody outside can bring about are left out"] * bool(found["left_out"])
    out += ["had a turn, and alone ran its rounds if it is a call: " + ", ".join(f"{n:,} of {most:,} {what}" for what, (n, most) in found["turns"].items()) + f", {found['seconds']:,.0f} s" * ("seconds" in found) + f"; {found['left']:,} parts had no turn or not all of it, they come first next time" * bool(found["left"])]
    out += accounts(found)
    return out + [f"every program was seen for {SEEN_ROUNDS} rounds at first ({ROUNDS_OF_MANY} of those with {MANY} calls in one), by the whole heap: what begins later, or is given back elsewhere at the same rate, isn't seen, so no growth there says nothing about it; a pair is tried behind one state only, and arguments are changed one at a time"]


def main():
    ap = argparse.ArgumentParser(prog="heap_search")
    ap.add_argument("component", help="name of the adapter")
    ap.add_argument("memory", nargs="?", help="a memory of rounds.py (.jsonl), for its states; it is only read")
    ap.add_argument("--kept", help="file with what this search knew, goes on from it and writes it again")
    ap.add_argument("--adapter", help="folder of a worker that is built already")
    ap.add_argument("--seconds", type=float, default=600, help="the most time it may take")
    ap.add_argument("--jobs", type=int, default=os.cpu_count() or 1, help="processes")
    ap.add_argument("--share", nargs="+", default=[], help="NAME or NAME=FOLDER of components with the same calls that are swept too, in the folder beside if none is named: pairs of calls are shared out among them")
    ap.add_argument("--others", action="store_true", help="after the own part of the pairs those of the others too")
    ap.add_argument("--first", action="store_true", help="only calls alone and pairs in their plainest form, and no states")
    ap.add_argument("--out", help="file for the results")
    a = ap.parse_args()
    e = Engine(Path(a.adapter) if a.adapter else place("out") / a.component, UNLIMITED_BUDGET, a.jobs, record=False)
    key = (e.folder / "key").read_text() if (e.folder / "key").exists() else ""
    lines = [json.loads(line) for line in Path(a.memory).read_text().splitlines()] if a.memory and Path(a.memory).exists() else []
    known, same = read(a.kept, key)
    beside = {n: Schema(json.loads((Path(folder or e.folder.parent / n) / "schema.json").read_text())) for n, _, folder in (x.partition("=") for x in a.share) if n != a.component}
    sharing = {a.component: swept(e.schema), **{n: swept(s) for n, s in beside.items() if signature(s) == signature(e.schema)}}
    s = Sweep(e, a.component, [d for d in lines if d["what"] == "state"], sharing, known if same else None, a.seconds)
    for what, rows in known.get("lines", {}).items() if not same else ():
        for d in rows:
            s.from_before(what, d)
    try:
        found = s.search(a.others, a.first) if s.has_fields() else {"component": a.component, "without": "this worker doesn't say what its heap holds, so nothing is searched"}
    finally:
        e.close()
    if a.out:
        loops.in_one_piece(Path(a.out), json.dumps(found))
    if a.kept:
        write(a.kept, key, found)
    print(s.budget.summary(), e.told(), *([found["without"]] if "without" in found else report(found, e.schema.sent, e.schema.one)), sep="\n")


if __name__ == "__main__":
    main()
