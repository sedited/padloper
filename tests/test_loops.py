import contextlib
import heapq
import io
import json
import math
import random
import subprocess
import sys
import tempfile
import time
import unittest
import unittest.mock
from pathlib import Path
from types import SimpleNamespace
from unittest import mock

ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / "search"))

import engine
import loops
import measure
import parts
import steps
import wake
from engine import Journal, loop_seconds
from steps import count

OUTSIDE = {"sent": {"name": "bytes", "speed": 10**7}, "prices": [{"name": "visits", "assumed": True}, {"name": "tokens"}, {"name": "toll", "payer": "payer"}], "triggers": {"person": 0, "batch": 700}, "waits": [60, 3000, 86400]}
NAMES = "visits", "tokens", "toll"


def Schema(raw):
    return engine.Schema({**OUTSIDE, **raw})


def nested(l):
    return {**{k: v for k, v in l.items() if k not in NAMES}, "paid": {n: l[n] for n in NAMES}}

ID = {"kind": "id", "lo": 0}
RAW = {
    "component": "toy",
    "calls": [
        {"name": "Give", "trigger": ["person"], "args": [{"name": "t", "of": "unit", "hi": 999, **ID}, {"name": "p", "of": "person", "hi": 49, **ID}]},
        {"name": "Point", "trigger": ["person"], "args": [{"name": "t", "of": "unit", "hi": 999, **ID}, {"name": "p", "of": "person", "hi": 49, **ID}]},
        {"name": "Leave", "trigger": ["person"], "args": [{"name": "p", "of": "person", "hi": 49, **ID}]},
        {"name": "Look", "trigger": ["query"], "args": [{"name": "p", "of": "person", "hi": 49, **ID}]},
    ],
    "limits": {},
    "meters": [{"name": "size", "max": 100}],
}


LOOKED_AT = {**RAW, "calls": [{**c, "trigger": ["person"]} for c in RAW["calls"]]}


def value(v, idx, turn):
    if not isinstance(v, dict):
        return v
    x = sum(k * i for k, i in zip(v.get("k", []), idx)) + v.get("r", 0) * turn
    return v.get("b", 0) + (x % v["m"] if v.get("m") else x)


def expand(step, turn=0, idx=()):
    for i in range(step.get("n", 1)):
        if "s" in step:
            for s in step["s"]:
                yield from expand(s, turn, (*idx, i))
        else:
            yield step["c"], {k: value(v, (*idx, i), turn) for k, v in step["a"].items()}


class Clock:
    now = 1e6

    def time(self):
        self.now += 1e-6
        return self.now

    def sleep(self, seconds):
        self.now += seconds


class Toy:
    jobs, until, budget, own = 1, float("inf"), 1, 0

    def __init__(self):
        self.schema, self.journal = Schema(RAW), Journal()

    def call(self, held, name, a):
        self.left -= 1
        loops.time.sleep(1e-5)
        if self.left < 0 or loops.time.time() > self.until:
            raise OverflowError
        key, now = (a.get("t"), a["p"]), held.setdefault(None, 0)
        if name == "Give":
            held[key] = now
            return 10, 200
        if name == "Point":
            if any(h and h[0] == a["t"] for h in held):
                held.update({h: now for h in [key, *held] if h and h[0] == a["t"]})
            return 10, 40
        gone = {h for h in held if h and h[1] == a["p"]}
        for h in gone:
            del held[h]
        return 5000 * len(gone) + 1, 30

    def live(self, held, seconds):
        held[None] = held.get(None, 0) + seconds
        for h in [h for h, t in held.items() if h and t < held[None] - 60]:
            del held[h]

    def play(self, held, program):
        calls = {n: 0 for n in self.schema.calls}
        l = {"ins": [], "sent": [], "waited": [], "visits": [], "tokens": [], "toll": [], "meters": [], "shape": [], "pass": []}
        life = program.get("loop", {}).get("pass")
        first, rounds = program.get("loop", {}).get("from", len(program["steps"])), program.get("loop", {}).get("rounds", 0)
        setup, last, expensive, paid = 0, 0, {}, [0] * len(program["steps"])
        for i, s in enumerate(program["steps"][:first]):
            last = 0
            for at, (c, a) in enumerate(expand(s)):
                ins, sent = self.call(held, c, a)
                setup, last, paid[i] = setup + sent, last + ins, paid[i] + sent
                if ins > expensive.get(c, {"max": 0})["max"]:
                    expensive[c] = {"max": ins, "max_step": i, "max_at": at}
        work = [last] * len(paid)
        for turn in range(rounds):
            ins = sent = given = 0
            calls = dict.fromkeys(calls, 0)
            for at, s in enumerate(program["steps"][first:], first):
                for once in [{**s, "n": 1, "a" if "c" in s else "s": steps.bound(s, 0, i)["a"] if "c" in s else [steps.bound(b, 0, i, True) for b in s["s"]]} for i in range(s["n"])] if s.get("pass") else [s]:
                    for c, a in expand(once, turn):
                        i, b = self.call(held, c, a)
                        given += c == "Give"
                        ins, sent, calls[c], paid[at], work[at] = ins + i, sent + b, calls[c] + i, paid[at] + b, work[at] + i
                    if life is not None and s.get("pass"):
                        self.live(held, life)
            if life is not None:
                self.live(held, life)
            counts = {}
            for t, p in filter(None, held):
                counts[p] = counts.get(p, 0) + 1
            for k, v in (("ins", ins), ("sent", sent), ("waited", (life or 0) * 10 ** 6 * (1 + sum(s["n"] for s in program["steps"][first:] if s.get("pass")))), ("visits", 0), ("tokens", given), ("toll", 3 * given), ("meters", [len(held)]), ("pass", 0), ("shape", str(sorted(counts.values())))):
                l[k].append(v)
        l["calls"] = {n: v for n, v in calls.items() if v}
        return {"ok": True, "odd": 0, "spent": setup + sum(l["sent"]), "loop": nested(l), "calls": expensive, "steps": [{"sent": x, "ins": w} for x, w in zip(paid, work)]}

    def renew(self, exe):
        self.fresh = exe

    def ask(self, program, cap, limit=1, exe="worker"):
        loops.time.sleep(2e-3)
        if loops.time.time() > self.until:
            return None

        def play(held, program):
            self.left = 40000
            try:
                return self.play(held, program)
            except OverflowError:
                return {"ok": True, "odd": 0, "stopped": True, "loop": {"ins": [], "sent": [], "waited": [], "paid": {}}}
        held = {}
        a = play(held, program)
        if not a.get("stopped"):
            a.update(setup=a["spent"], tries=[play(dict(held), t) for t in program.get("tries", [])])
        if exe == "worker_full":
            assert self.fresh == exe
            a["rounds"] = [{**dict.fromkeys(measure.COST_KINDS, 2 * ins), "ins": ins} for ins in a["loop"]["ins"]]
        return a

    def map(self, f, items, each=1):
        return [f(i) for i in items]

    aside = map


class Pile(Toy):
    # Put and Copy leave a thing, Take is expensive for each thing that is there, Name for the number of things there if it says it.
    def __init__(self):
        super().__init__()
        self.schema = Schema({"component": "pile", "calls": [{"name": n, "trigger": ["person"], "args": a} for n, a in (
            ("Put", []), ("Copy", []), ("Take", []), ("Name", [{"name": "v", "kind": "int", "lo": 0, "hi": 1000}]), ("Idle", []))], "limits": {"most": 20}, "meters": []})

    def call(self, held, name, a):
        self.left -= 1
        loops.time.sleep(1e-5)
        if self.left < 0 or loops.time.time() > self.until:
            raise OverflowError
        things = sorted(h for h in held if h)
        if name == "Put" or name == "Copy" and things:
            held["thing", len(things)] = held.setdefault(None, 0)
        if name == "Take" and things:
            del held[things[-1]]
            return 5000, 1
        if name == "Name":
            for h in things:
                del held[h]
            if 0 < a["v"] == len(things) <= 20:
                return 3000 * a["v"] ** 2, 1
        return 1, 100 if name == "Put" else 1


class Desk(Toy):
    # Open is for the operator, Ask costs much only while something is open, Tune is a setting that Sort depends on, Count is a query that changes nothing
    def __init__(self, ordinary=False):
        super().__init__()
        number = [{"name": "v", "kind": "int", "lo": 0, "hi": 100}]
        calls = [("Ask", "person", number), ("Sort", "person", []), ("Chat", "person", []), *(() if ordinary else (("Open", "operator", number), ("Tune", "setting", number), ("Count", "query", [])))]
        self.schema = Schema({"component": "desk", "calls": [{"name": n, "trigger": [by], "args": a} for n, by, a in calls], "limits": {}, "meters": []})
        self.asked, self.tails = 0, []

    def ask(self, program, cap, limit=1, exe="worker"):
        self.asked += 1
        for p in (program, *program.get("tries", ())):
            if "loop" in p and p["loop"]["rounds"] > 1:
                self.tails.append(steps.outside(self.schema, p["steps"][p["loop"]["from"]:]))
        a = super().ask(program, cap, limit, exe)
        for s in (s for b in ((a, *a.get("tries", ())) if a else ()) for s in b.get("steps", ())):
            s.update(skipped=0)
        return a and {**a, "meters": {}, "tries": [{**t, "meters": {}} for t in a.get("tries", ())]}

    def call(self, held, name, a):
        self.left -= 1
        loops.time.sleep(1e-5)
        if self.left < 0 or loops.time.time() > self.until:
            raise OverflowError
        if name in ("Open", "Tune"):
            held[name, 0] = a["v"]
            return 1, 0
        if name == "Ask":
            return 50000 if ("Open", 0) in held else 300, 10
        if name == "Sort":
            return 1000 + 900 * held.get(("Tune", 0), 1), 10
        return 3000, 10

    def live(self, held, seconds):
        held[None] = held.get(None, 0) + seconds


class Formula:
    own = 0

    jobs = 1

    def __init__(self, ins, odd=lambda seed: 0):
        self.schema, self.ins, self.odd, self.journal = Schema(RAW), ins, odd, Journal()

    def answer(self, steps, loop, seed, start=0):
        if sum(map(count, steps)) > 200:
            return {"ok": True, "odd": 0, "stopped": True, "loop": {"ins": [], "sent": [], "waited": [], "paid": {}}}
        turns = [[self.ins([a["t"] for c, a in calls if c == "Give"] or [0], turn), 10 * len(calls), loop.get("pass", 0) * 10 ** 6, 0, 0, 0, [1], "a", 0]
                 for turn in range(start, start + loop["rounds"]) for calls in [[c for s in steps[loop["from"]:] for c in expand(s, turn - start)]]]
        l = dict(zip(("ins", "sent", "waited", *NAMES, "meters", "shape", "pass"), map(list, zip(*turns))))
        return {"ok": True, "digest": 0, "odd": self.odd(seed), "loop": {**nested(l), "calls": {"Give": 1}}, "steps": [{"sent": 0, "ins": 1}] * len(steps)}

    def ask(self, program, cap):
        if "tries" in program:
            loop = program.get("loop", {})
            start = loop["rounds"] if "pass" in loop else 0
            return {"ok": True, "spent": 0, "setup": 0, "loop": nested({k: [0] for k in (*loops.LOOP_TOTALS, *NAMES)}), "tries": [self.answer(t["steps"], t["loop"], 0, start) for t in program["tries"]]}
        return self.answer(program["steps"], program.get("loop", {"from": 0, "rounds": 1}), program.get("seed", 0))

    def map(self, f, items):
        return [f(i) for i in items]

    aside = map


class Cold(Formula):
    # the unit that a round begins with decides how often the cache misses
    def __init__(self, ins, misses, told=True):
        super().__init__(ins)
        self.misses, self.told = misses, told

    def map(self, f, items, each=1):
        return [f(i) for i in items]

    def answer(self, steps, loop, seed, start=0):
        a = super().answer(steps, loop, seed, start)
        l = a["loop"]
        used = [a["t"] for s in steps[loop.get("from", 0):] for c, a in expand(s) if c == "Give"] or [0]
        return {**a, "loop": {**l, "kins": [0] * len(l["ins"]), "l2": [self.misses(used)] * len(l["ins"])}} if self.told else a


def given_unit(t, n=1):
    return [{"c": "Give", "a": {"t": {"b": t, "k": [1]}, "p": 1}, "n": n}]


def fresh(engine, n=1, out=None):
    search = loops.Loops(engine, 4e9, 9, out)
    before, tail = [{"c": "Look", "a": {"p": 1}, "n": 1}], [{"c": "Give", "a": {"t": {"r": 1, "k": [1]}, "p": 1}, "n": n}]
    return search, loops.Loop(before, tail, ("person", "Give", 0, (0,)), (500, 2.9e9), {"setup": 0, "paid": [0] * 5, "loop": {"ins": [5000] * 5}})


def looped_once(x):
    return loops.looped(x.before, x.tail, 1)


class LoopsTest(unittest.TestCase):
    def setUp(self):
        own = mock.patch.object(loops, "time", Clock())
        own.start()
        self.addCleanup(own.stop)

    def test_about_keeps_the_calls_of_one_object(self):
        s = Schema(RAW)
        for step in ({"c": "Give", "a": {"t": 7, "p": {"b": 2, "k": [1]}}, "n": 5},
                     {"n": 4, "s": [{"c": "Give", "a": {"t": {"b": 3, "k": [0, 2]}, "p": {"k": [1, 0]}}, "n": 6}]},
                     {"n": 6, "s": [{"c": "Give", "a": {"t": {"k": [1, 0]}, "p": {"k": [0, 1]}}, "n": 4}]},
                     {"n": 2, "s": [{"n": 4, "s": [{"c": "Give", "a": {"t": {"k": [10, 0, 1]}, "p": {"k": [0, 1]}}, "n": 3}]}]}):
            want = [c for c in expand(step) if c[1]["p"] == 3]
            self.assertTrue(want)
            self.assertEqual(sorted(map(str, expand(loops.about(s, step, "person", 3)))), sorted(map(str, want)))
            self.assertIsNone(loops.about(s, step, "person", 40))

    def test_split_ends_with_the_call_at_a_place(self):
        give = lambda t, p, n: {"c": "Give", "a": {"t": t, "p": p}, "n": n}
        step = {"n": 3, "s": [give({"k": [100, 1]}, 1, 4), {"n": 2, "s": [give({"b": 50, "k": [100, 10, 1]}, {"k": [0, 1, 1]}, 3)]}]}
        want = list(expand(step))
        for at in range(len(want)):
            before, one = steps.split(step, at)
            self.assertEqual([c for s in before for c in expand(s)] + list(expand(one)), want[: at + 1])

    def test_flat_keeps_the_calls(self):
        give = lambda k: {"c": "Give", "a": {"t": {"b": 5, "k": k}, "p": {"k": [0, 1]}}, "n": 3}
        raw_steps = [{"n": 1, "s": [give([7, 1]), {"n": 2, "s": [give([9, 10, 1])]}]}, {"n": 4, "s": [{"n": 1, "s": [give([20, 9, 1])]}]}, {"n": 4, "s": [{**give([20, 9]), "n": 1}]}]
        out = steps.flat(raw_steps)
        self.assertEqual([c for s in out for c in expand(s)], [c for s in raw_steps for c in expand(s)])
        self.assertTrue(all(s.get("n", 1) > 1 for step in out for s in steps.nodes(step) if "s" in s))

    def test_multiplied_turns_one_object_into_several(self):
        s = Schema({**RAW, "calls": RAW["calls"] + [{"name": "Set", "trigger": ["person"], "args": [{"name": "many", "kind": "list", "of": "unit", "lo": 0, "hi": 999, "max_len": 5}]}]})
        got = loops.multiplied(s, {"c": "Give", "a": {"t": {"b": 7, "r": 1}, "p": {"b": 2, "k": [1]}}, "n": 2}, "unit", 7, 3)
        calls = [{(a["t"], a["p"]) for _, a in expand(got, turn)} for turn in (0, 1)]
        self.assertEqual(calls, [{(t, p) for t in names for p in (2, 3)} for names in ((7, 8, 9), (10, 11, 12))])
        same = {"c": "Leave", "a": {"p": 1}}
        self.assertEqual(loops.multiplied(s, same, "unit", 7, 3), same)
        for by, n in ((3, 3), (9, 5)):
            self.assertEqual(loops.multiplied(s, {"c": "Set", "a": {"many": [7]}}, "unit", 7, by)["a"]["many"], {"b": 7, "n": n, "e": 1})

    def test_later_moves_the_names_of_every_round(self):
        s = Schema(RAW)
        tail = [{"c": "Give", "a": {"t": {"b": 7, "r": 5}, "p": 1}, "n": 1}, {"c": "Leave", "a": {"p": {"b": 1, "r": 1, "m": 3}}, "n": 1}]
        got = steps.later(s, tail)
        self.assertEqual(got[0]["a"]["t"]["b"], 7 + 5 * (999 // 10))
        self.assertEqual(got[1], tail[1])

    def test_mended_makes_an_odd_outcome_possible(self):
        class Judge:
            jobs, journal = 1, Journal()
            schema = Schema({**RAW, "calls": RAW["calls"] + [{"name": "Make", "trigger": ["build"], "args": [
                {"name": "t", "of": "unit", "hi": 999, **ID}, {"name": "kinds", "kind": "list", "of": "int", "options": ["a", "b", "c"], "max_len": 9}]}]})

            def ask(self, program, cap):
                made = {a["t"]: a["kinds"] for s in program["steps"] for c, a in expand(s) if c == "Make"}
                return {"odd": int(any(made.get(a["t"]) != [2] for s in program["steps"] for c, a in expand(s) if c == "Give")), "steps": [{"ins": 9}] * len(program["steps"])}
        give = {"c": "Give", "a": {"t": {"b": 5, "k": [1]}, "p": 1}, "n": 4}
        leave = {"c": "Leave", "a": {"p": 1}, "n": 1}
        got, tail = loops.Loops(Judge(), 1, 9).mended([give], [leave])
        self.assertEqual([c for s in got for c in expand(s)][:4], [("Make", {"t": t, "kinds": [2]}) for t in (5, 6, 7, 8)])
        self.assertEqual((got[1:], tail), ([give], [leave]))
        make = lambda *kinds: {"c": "Make", "a": {"t": {"b": 5, "k": [1]}, "kinds": [*kinds]}, "n": 4}
        self.assertEqual(loops.Loops(Judge(), 1, 9).mended([make(1), give], [leave]), ([make(2), give], [leave]))

    def test_left_wants_paid_and_refilled(self):
        def answer(ins=[5] * 9, sent=2, odd=0):
            return {"odd": odd, "loop": {"ins": ins, "sent": [sent] * 9, "waited": [0] * 9}}
        self.assertEqual(engine.loop_left(answer(), 1), (5, 2, 0))
        self.assertIsNone(engine.loop_left(answer(sent=0), 1))
        self.assertIsNone(engine.loop_left(answer(odd=1), 1))
        self.assertEqual(engine.loop_left(answer([90, 90, 90, 90, 6, 6, 5, 6, 60]), 4), (5, 2, 0))
        self.assertIsNone(engine.loop_left(answer(list(range(90, 0, -10))), 1))

    def test_rates_count_waits_rare_calls_the_line_and_the_work(self):
        self.assertEqual(engine.loop_rates(3e9, 1e7, 2e6, 0, 1e7), (300, 3e9 / 4))
        self.assertEqual(engine.loop_rates(3e9, 1e7, 0, 700, 1e7), (300, 3e9 / 700))
        self.assertEqual(engine.loop_rates(5, 0, 0, 0, 1e7), (0, 0))

    def test_settled_wants_the_same_state_or_many_rounds(self):
        l = {"ins": [90] + [10, 30] * 15, "sent": [4] * 31, "waited": [10 ** 6] * 31, "paid": {"visits": [1] * 31, "tokens": [2] * 31, "toll": [7] * 31}, "shape": ["x"] + ["a", "b"] * 15, "meters": [[1]] * 31}
        self.assertEqual(engine.loop_settled(l), [20, 4, 1e6, 1, 2, 7])
        self.assertIsNone(engine.loop_settled({**l, "ins": list(range(31, 0, -1))}))
        for n, size in ((60, 1), (60, 7), (240, 80), (3840, 1000), (3840, 1280)):
            at = loops.looks(n)
            turns = {**{k: [1] * n for k in engine.LOOP_TOTALS}, "meters": [], "looks": at}
            self.assertLess(len(at), 6 * n ** 0.5)
            self.assertEqual(engine.loop_period({**turns, "shape": [0 if t < n // 5 else t % size for t in at]}), size)
            self.assertEqual(engine.loop_period({**turns, "shape": at}), 0)
            self.assertEqual(engine.loop_period({**turns, "ins": [1] * (n * 4 // 5), "shape": [t % 5 for t in at]}), 5)
        never = {**l, "shape": list(range(31))}
        self.assertIsNone(engine.loop_settled(never))
        long = {**{k: v[1:3] * engine.LONG_LOOP_ROUNDS for k, v in l.items() if k != "paid"}, "paid": {k: v[1:3] * engine.LONG_LOOP_ROUNDS for k, v in l["paid"].items()}, "shape": range(2 * engine.LONG_LOOP_ROUNDS)}
        self.assertEqual(engine.loop_settled(long), [20, 4, 1e6, 1, 2, 7])
        self.assertIsNone(engine.loop_settled({**long, "meters": [[9 * engine.LONG_LOOP_ROUNDS - i] for i in range(2 * engine.LONG_LOOP_ROUNDS)]}))

    def test_a_level_falls_when_its_highest_and_lowest_do(self):
        self.assertEqual(engine.loop_drifts([[7, 9], [6, 8], [8, 7], [5, 6]]), [(0, 5), (-2, 6)])

    def test_the_search_counts_a_setup_that_runs_out(self):
        search, _ = fresh(Formula(lambda used, turn: 1))
        a = lambda fill: {"odd": 0, "paid": [1000, 0, 0, 0], "loop": {"ins": [500] * 20, "sent": [5] * 20, "waited": [0] * 20, "meters": [[fill(i)] for i in range(20)]}}
        self.assertEqual(search.valued([], [], a(lambda i: 50))[0], 100)
        self.assertEqual(search.valued([], [], a(lambda i: 200 - 5 * i))[0], 500 * 41 / (5 * 41 + 1000))

    def test_time_counts_where_a_loop_needs_it(self):
        class Renewed(Toy):
            def call(self, held, name, a):
                ins, sent = super().call(held, name, a)
                if name == "Point":
                    self.right -= self.needy
                    ins = 5000 if self.right > 0 else 1
                return ins, sent

            def live(self, held, seconds):
                self.right = min(200, max(0, self.right) + seconds)

            def play(self, held, program):
                self.right = 200
                return super().play(held, program)
        tail = [{"c": "Point", "a": {"t": 3, "p": 5}, "n": 1}]
        for needy, pace, value in ((False, 0, 5000 / (40 / 1e7 + 5000 / 3e9)), (True, 1, 5000)):
            toy = Renewed()
            toy.needy = needy
            search = loops.Loops(toy, 4e4, 9)
            give = [{"c": "Give", "a": {"t": {"k": [1]}, "p": 1}, "n": 20}]
            row = search.proved(loops.Loop(give, tail, ("person", "Point", 1, (0,)), (9, 9), {"setup": 0, "paid": [4000, 0, 0, 0, 0], "loop": {"ins": [5000]}}))
            self.assertEqual([(r["pass_s"], r["wait_s"]) for r in row], [(pace, pace)] * 2)
            row = row[1]
            self.assertLess(abs(row["per_second"] / value - 1), 0.01)

    def test_a_loop_that_empties_starts_again_forever(self):
        class Drain(Toy):
            def live(self, held, seconds):
                self.lived += 1
        setup = [{"c": "Give", "a": {"t": {"k": [1]}, "p": {"k": [1]}}, "n": 200}]
        tail = [{"c": "Leave", "a": {"p": {"r": 1}}, "n": 1}]
        toy = Drain()
        toy.lived = 0
        for engine, good in ((toy, True), (Formula(lambda used, turn: 5000 if turn < 100 else 1), False)):
            search = loops.Loops(engine, 4e4, 9)
            good = [0, 1] if good else []
            self.assertEqual(search.keep(loops.Loop(setup, tail, ("person", "Leave", 0, (0,)), (9, 9), {"setup": 0, "paid": [40000, 0, 0, 0], "loop": {"ins": [5000]}})), good)
        search = loops.Loops(toy, 4e4, 9)
        search.keep(loops.Loop(setup, tail, ("person", "Leave", 0, (0,)), (9, 9), {"setup": 0, "paid": [40000, 0, 0, 0], "loop": {"ins": [5000]}}))
        row = search.done["payer", "Leave", 0].rows[0]
        n = row["inner"]["rounds"]
        self.assertTrue(200 <= n < 210)
        self.assertEqual((row["lasts"], row["bytes"], row["ins"], row["inner"]["bytes"]), (None, 40000 + 30 * n, 200 * 5010 + n, 30))

    def test_a_full_table_is_cleared_before_it_is_filled_again(self):
        class Table(Toy):
            def call(self, held, name, a):
                self.left -= 1
                if self.left < 0:
                    raise OverflowError
                table = {h: used for h, used in held.items() if h}
                if name == "Give" and len(table) < 100:
                    held.setdefault((a["t"], a["p"]), 0)
                if name == "Leave":
                    for h in [h for h in table if h[1] == a["p"]]:
                        del held[h]
                if name == "Point" and 0 in table.values():
                    held[min(h for h in table if not table[h])] = 1
                    return 5000, 40
                return 10, {"Give": 200}.get(name, 30)

            def live(self, held, seconds):
                self.fill.append([sum(not used for h, used in held.items() if h)])

            def play(self, held, program):
                self.fill = []
                a = super().play(held, program)
                a["loop"]["meters"] = self.fill or a["loop"]["meters"]
                return a
        give = {"c": "Give", "a": {"t": {"k": [1]}, "p": 1}, "n": 100}
        search = loops.Loops(Table(), 4e4, 9)
        x = loops.Loop([give], [{"c": "Point", "a": {"t": 1, "p": 2}, "n": 1}], ("person", "Point", 0, (0,)), (99, 9e9), {"setup": 0, "paid": [20000, 0, 0, 0], "loop": {"ins": [5000]}})
        self.assertEqual(search.keep(x), [0, 1])
        row = search.done["payer", "Point", 0].rows[0]
        inner, tail = row["inner"]["rounds"], row["program"]["steps"][1:]
        self.assertEqual((row["lasts"], row["bytes"], row["ins"]), (None, 20030 + 4000 + 30 * (inner - 100), 100 * 5000 + (inner - 100) * 10 + 1010))
        self.assertEqual([steps.last_call(s)["c"] for s in tail], ["Point", "Leave", "Give"])
        search = loops.Loops(Table(), 4e7, 9)
        search.judge(0, [give], [x.tail])
        (_, origin, what, args), = search.todo
        self.assertEqual(what, "wind")
        search.wind(origin, *search.journal.get(args))
        self.assertGreater(min(max(loops.turns(h.tail) for h in l) for k, l in search.pool.items() if k[0] == "payer"), 80)
        self.assertTrue(all(loops.turns(h.tail) == 1 for k, l in search.pool.items() if k[0] == "person" for h in l))

    def test_wound_rounds_are_the_rounds_of_the_loop(self):
        s = Schema(RAW)
        give = {"c": "Give", "a": {"t": {"b": 5, "k": [1], "r": 2}, "p": 1}, "n": 2}
        for tail in ([{"c": "Leave", "a": {"p": {"r": 3, "m": 7}}, "n": 1}], [give, {"n": 2, "s": [give, {"c": "Leave", "a": {"p": {"k": [1], "r": 1}}, "n": 1}]}]):
            event, refill = [{"c": "Look", "a": {"p": 4}, "n": 1}], [{"c": "Give", "a": {"t": 3, "p": 4}, "n": 1}]
            once = lambda turn: [c for x in tail for c in expand(x, turn)]
            for by, on in (({}, True), ({}, False), ({"unit": 1000}, False)):
                got = loops.wound(s, tail, 4, event, refill, by, on)
                self.assertEqual((loops.turns(got), loops.scaled(60, got)), (4, 15))
                for turn in range(3):
                    more = by.get("unit", 0)
                    want = [(c, {k: v + (k == "t") * more * turn for k, v in a.items()}) for i in range(4) for c, a in once(i + 4 * turn * on)]
                    self.assertEqual([c for x in got for c in expand(x, turn)], want + [("Look", {"p": 4}), ("Give", {"t": 3 + more * (turn + 1), "p": 4})])

    def test_a_step_counts_with_everything_in_it(self):
        a = {"calls": {"Give": {"max": 9, "max_step": 0}, "Leave": {"max": 2, "max_step": 1}}, "whole": {"Leave": {"Drop": {"max": 80, "max_step": 2}, "Leave": {"max": 3, "max_step": 1}}}}
        for target, step in (("Give", 0), ("Leave", 1), ("Leave+", 2), ("Leave+Drop", 2), ("Leave+Leave", 1), ("Leave+Gone", 2)):
            self.assertEqual(loops.sought(a, target)["max_step"], step)
        self.assertIsNone(loops.sought(a, "Point+"))

    def test_a_rare_call_in_the_middle(self):
        class Rarely(Toy):
            def __init__(self):
                super().__init__()
                self.schema = Schema({**RAW, "component": "events", "calls": RAW["calls"] + [{"name": "Event", "trigger": ["batch"], "args": []}]})

            def call(self, held, name, a):
                if name == "Event":
                    for h in [h for h in held if h and h[0] == self.lost]:
                        del held[h]
                    return 1, 80
                return super().call(held, name, a)
        setup = [{"c": "Give", "a": {"t": {"k": [1]}, "p": 1}, "n": 20}]
        tail = [{"c": "Point", "a": {"t": 3, "p": 5}, "n": 1}, {"c": "Leave", "a": {"p": 5}, "n": 1}]
        for lost, breaks in ((3, [("Event", 200)]), (4, [])):
            engine = Rarely()
            engine.lost = lost
            search = loops.Loops(engine, 4e4, 9)
            x = loops.Loop(setup, tail, ("person", "Leave", 0, (0,)), (9, 9), {"setup": 0, "paid": [4000, 0, 0, 0, 0], "loop": {"ins": [5000]}})
            self.assertEqual(search.keep(x), [0, 1])
            search.shake(("person", "Leave", 0))
            self.assertEqual([(b["after"], b["again_bytes"]) for b in search.done["person", "Leave", 0].rows[0]["breaks"]], breaks)
            for b in search.done["person", "Leave", 0].rows[0]["breaks"]:
                n, whole = b["average"]["inner"]["rounds"], b["average"]
                self.assertEqual((whole["ins"], whole["bytes"]), (5011 * n + 11, 70 * n + 280))
                self.assertAlmostEqual(loop_seconds(whole["ins"], whole["bytes"], 0, 1e7), 700, 3)

    def test_a_setup_that_names_use_up_does_not_pass(self):
        lasts = lambda names: Formula(lambda used, turn: 5000 if max(used) < names else 1)
        for names, good in ((900, True), (400, False)):
            search, x = fresh(lasts(names))
            self.assertEqual(bool(search.proved(x)), good)

    def test_a_setup_that_rounds_use_up_does_not_pass(self):
        for rounds, good in ((1000, True), (100, False)):
            search, x = fresh(Formula(lambda used, turn: 5000 if turn < rounds else 1))
            self.assertEqual(bool(search.proved(x)), good)

    def test_a_loop_may_settle_later(self):
        class Settles(Formula):
            def answer(self, steps, loop, seed, start=0):
                a = super().answer(steps, loop, seed, start)
                if "pass" in loop:
                    a["loop"]["ins"] = [max(500, 5000 - self.speed * (start + i)) for i in range(loop["rounds"])]
                    a["loop"].update(shape=a["loop"]["ins"], meters=[[x] for x in a["loop"]["ins"]])
                return a
        for speed, want in ((45, (50, None)), (0.3, None)):
            engine = Settles(lambda used, turn: 5000)
            engine.speed = speed
            search, x = fresh(engine)
            rows = search.proved(x)
            self.assertEqual(rows and (rows[0]["per_byte"], rows[0]["lasts"]), want)

    def test_a_result_holds_with_other_random_numbers(self):
        for odd, good in ((lambda seed: 0, True), (lambda seed: seed == 1, False), (lambda seed: seed == 2, False)):
            search, x = fresh(Formula(lambda used, turn: 5000, odd))
            self.assertEqual(bool(search.proved(x)), good)

    def test_a_round_without_a_paid_call_is_no_loop(self):
        search, x = fresh(Formula(lambda used, turn: 1000))
        answer = search.run(x.before, [x.tail])[0]
        empty = {**answer, "loop": {**answer["loop"], "calls": {}}}
        self.assertIsNotNone(search.like(x, x.before, x.tail, answer))
        self.assertIsNone(search.like(x, x.before, x.tail, empty))
        self.assertEqual(search.rated(x.before, x.tail, (0, 0), [empty]), [])

    def test_sizes_compare_per_byte(self):
        search, x = fresh(Formula(lambda used, turn: 100 * len(used) ** 2), 8)
        self.assertEqual(search.sizes(x)[0], [{"size": 8, "half": 0.5, "double": 2.0}])
        search, x = fresh(Formula(lambda used, turn: 100 * len(used)), 8)
        self.assertEqual(search.sizes(x)[0], [{"size": 8, "half": 1.0, "double": 1.0}])
        search, x = fresh(Formula(lambda used, turn: 100 if len(used) < 9 or turn < 2 else 1), 8)
        self.assertEqual(search.sizes(x)[0], [{"size": 8, "half": 2.0, "double": 0.01}])

    def grown(self, formula, n, most):
        formula.schema = Schema(LOOKED_AT)
        search, x = fresh(formula, n)
        x = search.like(x, x.before, x.tail, search.run(x.before, [x.tail])[0])
        search.most = most
        search.tell("add", x, None)
        search.grow(x)
        search.journal.read()
        return search, x, [(sum(map(count, y.tail)), y.values[0]) for y in search.pool[x.key]]

    def test_a_loop_grows_as_long_as_it_pays_also_from_a_step_that_ran_once(self):
        _, _, found = self.grown(Formula(lambda used, turn: 100 * min(len(used), 30) ** 2), 1, 1e9)
        self.assertGreaterEqual(found[0][0], 16)
        self.assertGreater(found[0][1], 15 * found[-1][1])
        _, _, found = self.grown(Formula(lambda used, turn: 1000 * len(used)), 1, 1e9)
        self.assertEqual(len(found), 1)

    def test_a_number_of_repeats_never_falls_to_none(self):
        s, one = Schema(RAW), [{"c": "Leave", "a": {"p": 1}, "n": 1}]
        for way in (("count", 1), ("step", 0)):
            self.assertEqual(loops.enlarged(s, one, way, 0.5), (one, way))
        self.assertEqual(loops.enlarged(s, one, ("step", 0), 8)[0], [{**one[0], "n": 8}])

    def test_a_program_of_very_many_steps_is_not_tried_step_by_step(self):
        search, x = fresh(Formula(lambda used, turn: 5000))
        search.most, tried = 1e9, []
        x = search.like(x, x.before, x.tail, search.run(x.before, [x.tail])[0])
        many = loops.Loop(x.before, x.tail * 150, x.key, x.values, {"setup": 0, "paid": [0] * 5, "loop": {"ins": [1]}})
        search.like = lambda *_: many
        search.tried = lambda y, ways, by: tried.append(len(ways)) or []
        search.grow(many)
        self.assertLessEqual(max(tried), loops.COUNTS_TRIED)

    def test_a_loop_that_rises_slowly_at_first_grows_too(self):
        _, _, found = self.grown(Formula(lambda used, turn: 100 * len(used) + (len(used) ** 3 if len(used) > 5 else 0)), 2, 1e9)
        self.assertGreater(found[0][1], 10 * found[-1][1])

    def test_a_larger_loop_that_cannot_be_confirmed_stays_open(self):
        search, x, found = self.grown(Formula(lambda used, turn: 100 * len(used) ** 2), 1, 1e4)
        self.assertGreater(len(found), 2)
        fits = next(y for y in search.pool[x.key] if y.each <= 1e4)
        self.assertGreater(fits.value, x.value)
        fits.rows = [{"per_byte": v, "per_second": v} for v in fits.values]
        search.done[search.listed(x.key)] = fits
        self.assertEqual([r["per_byte"] for r in search.unconfirmed() if r["list"] == "per_byte"], [found[0][1]])

    def test_a_larger_loop_that_falls_under_another_call_counts_there(self):
        class Other(Formula):
            def answer(self, steps, *rest):
                a = super().answer(steps, *rest)
                n = sum(map(count, steps))
                return {**a, "loop": {**a["loop"], "calls": {"Give": 1, "Look": 2 if n > 9 else 0}}}
        search, x = fresh(Other(lambda used, turn: 100 * len(used) ** 2), 8)
        self.assertEqual(search.sizes(x)[0], [{"size": 8, "half": 0.5, "double": 2.0}])
        search, x, _ = self.grown(Other(lambda used, turn: 100 * len(used) ** 2), 8, 1e9)
        self.assertGreater(max(l[0].values[0] for k, l in search.pool.items() if k[1] == "Look"), 1.9 * x.values[0])

    def test_loops_are_written_before_they_are_confirmed(self):
        with tempfile.TemporaryDirectory() as d:
            out = Path(d) / "out.json"
            formula = Formula(lambda used, turn: 5000)
            formula.schema = Schema(LOOKED_AT)
            search, x = fresh(formula, 1, out)
            search.judge((0,), x.before, [x.tail])
            row, _ = json.loads(out.read_text())
            self.assertEqual((row["who"], row["call"], row["per_byte"], row["rounds"]), ("person", "Give", 500, loops.LOOP_ROUNDS))
            self.assertEqual(row["program"]["steps"], x.before + x.tail)
            search.sums["written"] = 0
            search.keep(x)
            row, _ = json.loads(out.read_text())
            self.assertIn("share", row)

    def test_lean_removes_what_a_loop_does_not_need(self):
        toy = Toy()
        toy.schema = Schema(LOOKED_AT)
        search = loops.Loops(toy, 4e4, 9)
        look, leave = {"c": "Look", "a": {"p": 3}, "n": 1}, {"c": "Leave", "a": {"p": 1}, "n": 1}
        need = [{"c": "Give", "a": {"t": {"k": [1]}, "p": 1}, "n": 20}, {"c": "Give", "a": {"t": {"k": [1]}, "p": 2}, "n": 20}]
        refill = {"c": "Point", "a": {"t": {"k": [1]}, "p": 1}, "n": 20}
        search.judge((0,), [*need, look], [[leave, look, refill, look]])
        x, = search.ranked()["person", "Leave", 0]
        small = search.lean(x)
        self.assertNotIn("Look", json.dumps([small.before, small.tail]))
        self.assertGreaterEqual(small.value, loops.SAME_RATE_SHARE * x.value)

    def test_a_setup_that_adds_nothing_lasting_goes(self):
        class Fades(Formula):
            def answer(self, steps, loop, seed, start=0):
                a = super().answer(steps, loop, seed, start)
                extra = 4500 * bool(loop["from"])
                a["loop"]["ins"] = [500 + int(extra * 0.97 ** (start + i)) for i in range(loop["rounds"])]
                a["loop"].update(shape=a["loop"]["ins"], meters=[[x] for x in a["loop"]["ins"]])
                return a
        search, x = fresh(Fades(lambda used, turn: 1))
        x.values = 290, 2.9e9
        self.assertEqual(search.lean(x).before, x.before)
        x.rows = [{"per_byte": 50}]
        small = search.lean(x)
        self.assertEqual((small.before, small.tail), ([], x.tail))

    def test_brought_uses_calls_on_what_a_definition_names(self):
        class Maker:
            jobs, journal = 1, Journal()
            schema = Schema({**RAW, "calls": RAW["calls"] + [
                {"name": "Make", "trigger": ["build"], "args": [{"name": "t", "of": "unit", "hi": 999, **ID}, {"name": "from", "kind": "list", "of": "unit", "lo": 0, "hi": 999, "max_len": 9}]},
                {"name": "Judge", "trigger": ["person"], "args": [{"name": "t", "of": "unit", "hi": 999, **ID}, {"name": "how", "kind": "choice", "options": ["a", "b", "c"]}]}]})

            def ask(self, program, cap):
                return {"digest": min(1, program["steps"][0]["a"].get("how", 0))}
        search = loops.Loops(Maker(), 1, 9)
        make, give = {"c": "Make", "a": {"t": {"k": [1]}, "from": {"b": 50, "k": [3], "n": 3, "e": 1}}, "n": 2}, {"c": "Give", "a": {"t": {"k": [1]}, "p": 7}, "n": 2}
        got = [list(expand(setup[-1])) for setup, tail in search.brought(random.Random(1), [make, give], [give], search.calls)]
        self.assertEqual({c for calls in got for c, _ in calls}, {"Give", "Point", "Judge"})
        self.assertTrue(all([a["t"] for _, a in calls] == list(range(50, 56)) for calls in got))
        self.assertEqual({a["how"] for calls in got for c, a in calls if c == "Judge"}, {0, 1})
        self.assertEqual({a["p"] for calls in got for c, a in calls if c == "Give"}, {7})

    def test_renewed_uses_new_objects_every_round(self):
        search, x = fresh(Formula(lambda used, turn: 1), 4)
        tail = [{"c": "Give", "a": {"t": 3, "p": 1}, "n": 1}, {"c": "Leave", "a": {"p": 1}, "n": 1}]
        got = [[[c for s in t for c in expand(s, turn)] for turn in (0, 1)] for t in search.renewed(x.before, tail)]
        self.assertEqual({(a[0][0], a[0][1]["t"] != b[0][1]["t"]) for a, b in got if "t" in a[0][1]}, {("Give", False), ("Give", True)})
        self.assertIn("Leave", {a[0][0] for a, b in got})

    def test_seeds_refill_with_other_calls_and_undo(self):
        give, leave = {"c": "Give", "a": {"t": {"k": [1]}, "p": 1}, "n": 4}, {"c": "Leave", "a": {"p": 1}, "n": 1}
        tails = [t for _, group in loops.Loops(Toy(), 1, 9).seeds([give], leave, leave) for t in group]
        point = {**give, "c": "Point"}
        for tail in ([leave, give], [leave, point], [leave, give, leave], [give, leave]):
            self.assertIn([c for s in tail for c in expand(s)], [[c for s in t for c in expand(s)] for t in tails])

    def test_changes_leave_a_loop(self):
        engine = Formula(lambda used, turn: 1)
        engine.schema = Schema({**RAW, "calls": RAW["calls"] + [{"name": "Tick", "trigger": ["clock"], "args": []}, {"name": "Set", "trigger": ["person"], "args": [
            {"name": "many", "kind": "list", "of": "unit", "lo": 0, "hi": 999, "max_len": 5}, {"name": "sizes", "kind": "list", "of": "int", "lo": 0, "hi": 9, "max_len": 5},
            {"name": "kinds", "kind": "list", "of": "int", "options": ["a", "b"], "max_len": 5}, {"name": "x", "kind": "int", "lo": 2, "hi": 90}]}]})
        search, r = loops.Loops(engine, 1, 9), random.Random(1)
        start = [{"c": "Tick", "a": {}, "n": 1}], [{"c": "Tick", "a": {}, "n": 2}, {"n": 2, "s": [{"c": "Set", "a": {"many": [3, 5, 6], "sizes": [1]}, "n": 1}, {"c": "Give", "a": {"t": {"k": [1, 2]}, "p": 1}, "n": 3}]}]
        for _ in range(300):
            got = start
            for _ in range(6):
                old = json.dumps(got)
                new = search.change(r, *got)
                self.assertEqual(json.dumps(got), old)
                got = new or got
                self.assertTrue(got[1])
                self.assertTrue(all(n.get("n", 1) > 0 for s in got[0] + got[1] for n in steps.nodes(s)))

    def combed(self, tail):
        search = loops.Loops(Pile(), 4e9, 99)
        search.judge(0, [], [tail])
        first = max(l[0].value for k, l in search.pool.items() if not k[2])
        jobs, search.aside = [job for l in search.aside.values() for job in l], {}
        self.assertTrue(jobs)
        for _, origin, _, args in jobs:
            search.comb(origin, *search.journal.get(args))
        return first, max((l[0] for k, l in search.pool.items() if not k[2]), key=lambda x: x.value)

    def test_jobs_from_the_results_get_their_part_while_there_is_other_work(self):
        def ran(given, late):
            search, done = loops.Loops(Toy(), 1000, 1, given=given), []
            search.judge = lambda origin, *args: done.append(origin) or loops.time.sleep(0.01)
            for i in range(200):
                search.soon(1, "first", "judge", ())
                if late:
                    search.soon(loops.LAST_PRIORITY, "late", "judge", ())
            search.work(0)
            return done
        both = ran(0.5, True)
        self.assertEqual(both[0], "first")
        self.assertAlmostEqual(both.count("first") / len(both), 0.5, delta=0.1)
        self.assertEqual(set(ran(1, True)), {"first"})
        self.assertGreater(len(ran(0.5, False)), 0.9 * len(both))

    def test_a_program_is_tried_before_the_next_one_is_made_smaller(self):
        search, order = loops.Loops(Toy(), 1000, 1), []
        search.unfold = lambda origin, program, share: order.append((origin[0], share)) or search.soon(10 * share, origin, "judge", (program, []))
        search.judge = lambda origin, *args: order.append((origin[0], "tried"))
        search.e.map, search.until = lambda f, items, *rest: [f(i) for i in items], lambda share: None
        search.late = lambda share: not search.todo
        search.search([([], "a"), ([], "b")])
        least, most = loops.UNFOLD_CAP_SHARES
        self.assertEqual(order, [(0, least), (0, "tried"), (1, least), (1, "tried"), (0, most), (0, "tried"), (1, most), (1, "tried")])

    def test_a_loop_gives_way_only_to_one_that_makes_do_with_its_calls(self):
        search, x = fresh(Formula(lambda used, turn: 1))
        planned = []
        search.soon = lambda price, origin, what, args, kind=None: planned.append((args[0].value, kind[3:]))

        def tried(value, *calls, first=0):
            planned.clear()
            steps = [{"c": c, "a": {}, "n": 1} for c in calls]
            y = loops.Loop(steps[:first], steps[first:], x.key, (value, value), {"setup": 0, "paid": [0] * 5, "loop": {"ins": [1]}})
            search.pool.setdefault(y.key, []).append(y)
            search.combed(y)
            return {kind for v, kind in planned if v == value}
        self.assertEqual(tried(100, "Give"), {("Give",)})
        self.assertEqual(tried(60, "Point", "Leave"), {("Leave", "Point")})
        self.assertEqual(tried(99, "Give", "Leave"), set())
        self.assertEqual(tried(61, "Point", "Leave"), set())
        self.assertEqual(tried(110, "Give", "Leave"), set())
        self.assertEqual(tried(130, "Give", "Leave"), {("Give", "Leave")})
        self.assertEqual(tried(125, "Give"), {("Give",)})
        self.assertEqual(tried(50, "Look", "Point", first=1), {("Look", "Point")})

    def test_a_long_job_goes_on_later_where_it_stopped(self):
        def done(slice_):
            search, x = fresh(Formula(lambda used, turn: 1))
            search.id = x.id = b"1"
            left, seen, search.seconds = [(1, (None, 0, 1, 0, 1))], [], 1e9
            search.judge = lambda origin, before, tails, parent: seen.extend(json.dumps(t) for t in tails) or loops.time.sleep(2e-3)
            search.soon = lambda price, origin, what, args, kind=None: left.append((price, args[2:]))
            search.together = lambda steps: ([{"c": "Look", "a": {"p": i}, "n": 1}] for i in range(300))
            with unittest.mock.patch.object(loops, "COMB_SLICE_S", slice_):
                prices = [(left[-1][0], search.comb(0, x, 1, *left.pop()[1]))[0] for _ in range(99) if left]
            return seen, prices
        (whole, one), (parts, prices) = done(99), done(1e-3)
        self.assertEqual((parts, one), (whole, [1]))
        self.assertGreater(len(prices), 2)
        self.assertEqual(prices, [i + 1 for i in range(len(prices))])

    def test_a_slice_does_something_however_heavy_a_try_is(self):
        search, x = fresh(Formula(lambda used, turn: 1))
        left, seen, search.seconds = [(None, 0, 1, 0, 1)], [], 1e9
        search.judge = lambda origin, before, tails, parent: seen.append(len(tails))
        search.soon = lambda price, origin, what, args, kind=None: left.append(args[2:])
        search.together = lambda steps: ([{"c": "Look", "a": {"p": i}, "n": 1}] for i in range(300))
        with unittest.mock.patch.object(loops, "COMB_SLICE_S", -1):
            for _ in range(3):
                search.comb(0, x, 1, *left.pop())
        self.assertEqual(seen, [8 * loops.TAILS_PER_RUN] * 3)

    def test_a_call_shares_its_time_among_its_kinds_of_loops(self):
        search = loops.Loops(Toy(), 4e6, 9)
        one, other = ("person", "Give", 0), ("person", "Leave", 0)
        for kind in ((*one, "Give"), (*one, "Give", "Look"), (*other, "Leave")):
            for i in range(9):
                heapq.heappush(search.aside.setdefault(kind, []), (1, (0, i), "comb", b""))
        spent = {}
        for _ in range(12):
            search.combs[None] = 1e9
            how, kind = search.turn()
            search.paid_for(None, (*one, "Give"), 50)
            search.paid_for(how, kind, 1)
            spent[kind] = spent.get(kind, 0) + 1
        self.assertEqual(spent, {(*one, "Give"): 3, (*one, "Give", "Look"): 3, (*other, "Leave"): 6})

    def test_what_was_not_confirmed_in_time_stays_and_is_started_from(self):
        with tempfile.TemporaryDirectory() as folder:
            out = Path(folder) / "out.json"
            search, x = fresh(Formula(lambda used, turn: 1), out=out)
            for call, found, confirmed, failed in (("Give", 100, 95, False), ("Look", 100, 80, False), ("Leave", 100, None, False), ("Point", 100, None, True)):
                key = ("person", call, 0, (0,))
                y = loops.Loop(x.before, x.tail, key, (found, found), {"setup": 0, "paid": [0] * 5, "loop": {"ins": [1]}})
                search.pool[key] = [y]
                if confirmed:
                    search.done[key[:3]] = SimpleNamespace(rows=[{"per_byte": confirmed, "per_second": 1, "visits": 0, "list": "per_byte", "call": call, "share": {}, "program": looped_once(x)}] * 2, key=key)
                if failed:
                    search.fail(y.id)
            search.open, search.pool = search.unconfirmed(), {}
            search.write()
            rows = json.loads(out.read_text())
        self.assertEqual([(r["call"], r.get("unconfirmed", False)) for r in rows], [("Give", False), ("Look", False), ("Look", True), ("Leave", True)])
        plain = Schema({**RAW, "calls": [{**c, "trigger": ["person"]} for c in RAW["calls"]]})
        self.assertEqual(len(loops.remembered(plain, [], rows[2:], [])[1]), 1)

    def test_a_loop_fails_only_if_there_was_time_for_it(self):
        for seconds, failed in ((60, True), (1e-5, False)):
            search, x = fresh(Formula(lambda used, turn: 1))
            search.pool[x.key] = [x]
            search.e.until = loops.time.time() + seconds
            with mock.patch.object(search, "proved", lambda *_: None):
                search.tested(x)
            self.assertEqual((x.id in search.failed, bool(search.unconfirmed())), (failed, not failed))

    def test_every_call_gets_its_turn_of_the_systematic_changes(self):
        search = loops.Loops(Toy(), 4e9, 99)
        for price, kind in ((0.1, "a"), (0.2, "a"), (9, "b")):
            search.soon(price, 0, "comb", (), kind)
        self.assertEqual(search.turn(), (loops.EVERY_CALL_ALIKE, "a"))
        search.tell("paid_for", loops.EVERY_CALL_ALIKE, "a", 5)
        self.assertEqual(search.turn(), (None, "a"))
        search.tell("paid_for", None, "a", 5)
        self.assertEqual(search.turn(), (loops.EVERY_CALL_ALIKE, "b"))
        search.tell("take", "b")
        self.assertEqual(sorted(search.aside), ["a"])

    def test_a_copy_and_the_call_that_uses_it_come_together(self):
        step = lambda name, n=1, **a: {"c": name, "a": a, "n": n}
        first, best = self.combed([step("Put"), step("Take")])
        self.assertGreater(best.value, 1.8 * first)
        self.assertEqual([z["c"] for z in best.tail].count("Take"), 2)

    def test_a_count_and_the_number_that_names_it_move_together(self):
        step = lambda name, n=1, **a: {"c": name, "a": a, "n": n}
        first, best = self.combed([step("Put"), step("Name", v=1)])
        self.assertGreater(best.value, 10 * first)
        self.assertEqual([(z["n"], z["a"].get("v")) for z in best.tail], [(20, None), (1, 20)])

    def test_two_seeds_draw_differently(self):
        def drawn(*seed):
            search = loops.Loops(Toy(), 4e9, 99, None, *seed)
            before, tail = [{"c": "Look", "a": {"p": 1}, "n": 1}], [{"c": "Give", "a": {"t": {"r": 1, "k": [1]}, "p": 1}, "n": 4}]
            return [json.dumps([search.change(search.drawn(process), before, tail) for _ in range(9)]) for process in range(20)]
        self.assertEqual(drawn(), drawn(0))
        self.assertEqual(drawn(3), drawn(3))
        self.assertTrue(all(sum(a != b for a, b in zip(drawn(*one), drawn(*other))) > 10 for one, other in (((), (1,)), ((1,), (2,)))))
        self.assertEqual(loops.Loops(Toy(), 4e9, 99).drawn(7).random(), random.Random(7).random())

    def test_the_seed_is_in_every_row(self):
        with tempfile.TemporaryDirectory() as folder:
            search = loops.Loops(Pile(), 4e9, 99, Path(folder) / "out", 5)
            search.judge((0,), [], [[{"c": "Put", "a": {}, "n": 1}, {"c": "Take", "a": {}, "n": 1}]])
            search.write()
            rows = json.loads((Path(folder) / "out").read_text())
        self.assertTrue(rows and all(row["seed"] == 5 for row in rows))

    def test_climb_improves_a_loop(self):
        search, x = fresh(Formula(lambda used, turn: 100 * len(used) ** 2 if len(used) < 99 else 0), 8)
        search.judge(0, x.before, [x.tail])
        r = random.Random(1)
        for _ in range(60):
            search.climb(r, search.pool)
        self.assertGreater(max(l[0].value for l in search.pool.values()), 200)

    def test_an_assumed_price_does_not_decide_the_order(self):
        search, _ = fresh(Formula(lambda used, turn: 1))
        row = lambda who, call, value, visits: {"who": who, "call": call, "per_byte": value, "per_second": value, "visits": visits}
        rows = [row("person", "a", 5, 0), row("person", "b", 9, 1), row("person", "c", 7, 0), row("batch", "a", 4, 0), row("batch", "c", 8, 0)]
        search.done = {(r["who"], r["call"], i): SimpleNamespace(rows=[r, r]) for r in rows for i in (0, 1)}
        self.assertEqual(search.results(), [rows[4], rows[2], rows[0], rows[1], rows[1], rows[4], rows[2], rows[0]])

    def test_refused_rounds_stand_apart_and_behind(self):
        search, x = fresh(Formula(lambda used, turn: 1))
        answer = lambda refused: {"loop": {"calls": {"Give": 1}, "ins": [9] * 4, "sent": [1] * 4, "paid": {}, **refused}}
        whos = [engine.loop_key(search.s, x.tail, answer(refused))[0] for refused in ({}, {"refused": [0, 0, 0, 1]}, {"refused": [1, 0, 0, 0]})]
        self.assertEqual((whos[0], whos.pop()), ("person", "person"))
        self.assertNotEqual(*whos)
        self.assertEqual([len(loops.ran(answer({"refused": [0, 0, 0, 1]}), known)["ins"]) for known in (False, True)], [3, 4])
        row = lambda who, call, value: {"who": who, "call": call, "per_byte": value, "per_second": value, "visits": 0}
        rows = [row(whos[0], "a", 5), row(whos[1], "a", 9), row(whos[0], "b", 7), row(whos[1], "b", 6)]
        search.done = {(r["who"], r["call"], i): SimpleNamespace(rows=[r, r]) for r in rows for i in (0, 1)}
        self.assertEqual(search.results(), 2 * [rows[2], rows[0], rows[1]])

    def test_search_finds_the_cheaper_refill(self):
        give = {"n": 2, "s": [{"c": "Give", "a": {"t": {"k": [0, 1]}, "p": {"k": [1, 0]}}, "n": 20}]}
        search = loops.Loops(Toy(), 4e4, 4)
        out = search.search([([give, {"c": "Leave", "a": {"p": 0}, "n": 1}, {"c": "Leave", "a": {"p": 9}, "n": 3}], "Leave")], hand=[0])
        best = out[0]
        self.assertTrue(all(row["hand"] for row in out))
        given = sum(c == "Give" for s in best["program"]["steps"][:best["program"]["loop"]["from"]] for c, _ in expand(s))
        self.assertEqual([best[k] for k in ("tokens", "toll", "setup_tokens", "setup_toll")], [0, 0, given, 3 * given])
        self.assertEqual((best["who"], best["call"], best["period"]), ("person", "Leave", 1))
        self.assertGreater(best["per_byte"], 4 * 5000 / 200)
        tail = best["program"]["steps"][best["program"]["loop"]["from"]:]
        self.assertIn("Point", json.dumps(tail))
        self.assertNotIn("Give", json.dumps(tail))
        self.assertTrue(best["sizes"])
        self.assertEqual((best["measured"]["runs"], best["measured"]["misses"] / 2, len(best["seeds"])), (measure.MEASURED_RUNS, best["ins"], 2))

    def test_a_loop_of_an_inner_component_becomes_one_of_this(self):
        inner = Schema({**RAW, "component": "inner", "calls": [{"name": "Put", "trigger": ["person"], "args": RAW["calls"][0]["args"][::-1]}, {"name": "Mark", "trigger": ["person"], "args": RAW["calls"][0]["args"]},
                                         {"name": "Drop", "trigger": ["person"], "args": RAW["calls"][2]["args"]}]})
        program = loops.looped([{"c": "Put", "a": {"t": {"k": [1]}, "p": 1}, "n": 20}], [{"c": "Mark", "a": {"t": {"k": [1]}, "p": 0}, "n": 20}, {"c": "Drop", "a": {"p": 0}, "n": 1}], 30)
        best = loops.Loops(Toy(), 4e4, 6).search([], [program], [inner])[0]
        self.assertEqual((best["who"], best["call"]), ("person", "Leave"))
        self.assertNotIn("hand", best)
        self.assertGreater(best["per_byte"], 4 * 5000 / 200)

    def test_programs_that_no_search_found_are_by_hand(self):
        row = lambda name, cost=9: {"target": "call:Leave", "claim": cost, "program": {"steps": [name]}}
        loop = lambda name, value, **more: {"per_byte": value, "program": loops.looped([], [name], 3), **more}
        files = [{"seed": 1, "results": [row("a"), row("low", 1)]}, {"results": [row("a"), row("b")]}, [loop("c", 1, hand=True), loop("d", 2)], [loop("c", 3), loop("e", 0, hand=True)]]
        programs, known, hand = loops.given(files, Schema(RAW), 5)
        self.assertEqual(programs, [(["a"], "Leave"), (["b"], "Leave")])
        self.assertEqual([p["steps"] for p in known], [["c"], ["d"], ["e"]])
        self.assertEqual(hand, [1, 4])

    def test_saved_loops_come_first_and_are_marked(self):
        give, leave = {"c": "Give", "a": {"t": {"k": [1]}, "p": 1}, "n": 20}, {"c": "Leave", "a": {"p": 1}, "n": 1}
        loop, other = loops.looped([], [give, leave], 30), loops.looped([], [{"c": "Gone", "a": {}, "n": 1}], 30)
        saved = [{"program": loop, "costs": {"loop": 9}}, {"program": other, "costs": {"loop": 9}}, {"program": {"steps": [give]}, "costs": {"Give": 3}}]
        self.assertEqual(loops.remembered(Schema(RAW), saved, [{"program": loop, "share": {}}, {"program": other}], []), ([([give], "Give")], [loop]))
        self.assertEqual(loops.remembered(Schema(RAW), saved, [], [loop])[1], [])
        look = {"program": loops.looped([], [{"c": "Look", "a": {"p": 1}, "n": 1}, leave], 30), "costs": {"loop": 9}}
        self.assertEqual(loops.remembered(Schema(RAW), [look], [], []), ([], []))
        rows = loops.Loops(Toy(), 4e4, 4).search([], saved=([], [loop]))
        self.assertTrue(rows and all(row["saved"] for row in rows))

    def test_the_best_saved_and_the_best_new_loop_are_both_shown(self):
        search, x = fresh(Formula(lambda used, turn: 1))
        search.first = 7
        for origin, value in ((7, 12), (0, 5), (7, 9), (0, 6)):
            y = loops.Loop(x.before, x.tail, (*x.key[:3], (origin,)), (value, value), {"setup": 0, "paid": [0] * 5, "loop": {"ins": [1]}})
            y.rows = [{"list": name, "per_byte": value, "per_second": value, "visits": 0, "toll": 0, "origin": origin} for name in search.rates]
            search.keep(y)
        self.assertEqual([(row["list"], row["per_byte"], row["origin"]) for row in search.results()], [(name, value, origin) for name in search.rates for value, origin in ((12, 7), (6, 0))])

    def test_a_loop_found_again_is_shown_beside_the_saved_one(self):
        give, leave = {"c": "Give", "a": {"t": {"k": [1]}, "p": 1}, "n": 20}, {"c": "Leave", "a": {"p": 1}, "n": 1}
        loop = loops.looped([], [give, leave], 30)
        rows = loops.Loops(Toy(), 4e4, 8).search([], [loop], saved=([], [loop]))
        self.assertEqual({row.get("saved", False) for row in rows if row["list"] == "per_byte" and row["call"] == rows[0]["call"]}, {True, False})

    def test_sizes_that_are_better_are_kept(self):
        steps = [{"c": "Give", "a": {"t": {"k": [1]}, "p": 1}, "n": 8}], [{"c": "Point", "a": {"t": {"k": [1]}, "p": 0}, "n": 8}, {"c": "Leave", "a": {"p": 0}, "n": 1}]
        search = loops.Loops(Toy(), 4e4, 2)
        a, = search.run(steps[0], [steps[1]])
        x = loops.Loop(*steps, ("person", "Leave", 0, (0,)), search.valued(*steps, a), a)
        search.keep(x)
        first = search.done["person", "Leave", 0].rows[0]["per_byte"]
        search.polish(("person", "Leave", 0))
        self.assertGreater(search.done["person", "Leave", 0].rows[0]["per_byte"], 1.02 * first)

    def test_a_loop_that_pays_does_not_hide_a_free_one(self):
        search, x = fresh(Formula(lambda used, turn: 1))
        answer = lambda toll: {"loop": {"paid": {"toll": toll}, "calls": {"Give": 5}}}
        for toll, who in (([0] * 6, "person"), ([9, 9, 0, 0, 0, 0], "person"), ([0, 0, 0, 5, 0, 0], "payer"), ([0, 0, 0, 5, -5, 0], "person"), ([0, 0, 0, -5, 0, 0], "person")):
            self.assertEqual(engine.loop_key(search.s, x.tail, answer(toll)), (who, "Give"))
        self.assertEqual(engine.loop_payer(search.s, "batch", {"toll": 5}), "batch")

        def shown(*loops_):
            search.done = {}
            for value, toll, who in loops_:
                y = loops.Loop(x.before, x.tail, (who, *x.key[1:]), (value, value), {"setup": 0, "paid": [0] * 5, "loop": {"ins": [1]}})
                y.rows = [{"per_byte": value, "per_second": value, "visits": 0, "toll": toll, "value": (value, toll)} for _ in search.rates]
                search.keep(y)
            return [row["value"] for row in search.results()][: len(search.done) // 2]
        self.assertEqual(shown((9, 0, "person"), (20, 7, "payer"), (8, 0, "person"), (15, 7, "payer")), [(20, 7), (9, 0)])
        self.assertEqual(shown((9, 0, "person"), (5, 7, "payer"))[:1], [(9, 0)])
        self.assertEqual(len([row for row in search.results()]), 2)
        shown((20, 7, "person"), (9, 0, "person"))
        self.assertEqual({k: y.rows[0]["value"] for k, y in search.done.items() if not k[2]}, {("payer", "Give", 0): (20, 7), ("person", "Give", 0): (9, 0)})

    def test_what_no_call_shows_is_a_second_number(self):
        search, x = fresh(Formula(lambda used, turn: 1))
        row, l = {"ins": 16000, "bytes": 48, "wait_s": 0}, {"ins": [16000] * 6, "paid": {"notes": [9, 9, 9, 2, 2, 2]}}
        self.assertEqual(search.turned(x, row, l), {})
        with mock.patch.object(search.s, "prices", [{"name": "notes", "ins": 702000, "what": "a look at everyone"}]):
            got = search.turned(x, row, l)["turns"]
        ins = 16000 + 2 * 702000
        self.assertEqual({k: got[k] for k in ("notes", "what", "ins", "per_byte")}, {"notes": 2, "what": "a look at everyone", "ins": ins, "per_byte": ins / 48})
        self.assertAlmostEqual(got["per_second"], ins / (48 / 1e7 + ins / loops.INSTRUCTIONS_PER_SECOND))

    def test_a_better_earlier_result_stays(self):
        search, x = fresh(Formula(lambda used, turn: 1))
        for value, best in ((9, 9), (5, 9), (12, 12)):
            y = loops.Loop(x.before, x.tail, x.key, (value, value), {"setup": 0, "paid": [0] * 5, "loop": {"ins": [1]}})
            y.rows = [{"per_byte": value, "per_second": value, "visits": 0, "toll": 0}] * 2
            self.assertEqual(search.keep(y), [0, 1] if value == best else [])
            self.assertEqual(search.done["person", "Give", 0].rows[0]["per_byte"], best)

    def test_a_run_ends_in_time(self):
        for late in (False, True):
            e = engine.Engine.__new__(engine.Engine)
            e.workers, e.until = {}, time.time() + (0.2 if late else 4)
            e.start = lambda exe: subprocess.Popen(["sleep", "9"] if late else ["sh", "-c", "read x; echo '{\"ok\": true}'; sleep 9"], stdin=subprocess.PIPE, stdout=subprocess.PIPE, text=True)
            start = time.time()
            self.assertEqual(e._send("worker", {})["ok"], not late)
            self.assertLess(time.time() - start, 6)
            e.renew()

    def test_loops_with_and_without_a_setting_are_printed(self):
        row = {"list": "per_second", "who": "person", "call": "unit", "per_byte": 1198.0, "per_second": 2.4e9, "ins": 117407, "bytes": 98, "tokens": 0.0, "toll": 0.0, "visits": 0.0, "wait_s": 0.0, "period": 1, "rounds": 240, "lasts": None,
               "pass_s": 0, "pass_ins": 0, "seeds": [1, 1], "setup_bytes": 98, "setup_tokens": 1, "setup_toll": 8, "share": {"unit": 0.42}, "paces": [], "sizes": [], "breaks": []}
        with contextlib.redirect_stdout(io.StringIO()) as text:
            loops.print_loops([row, {**row, "call": "clear", "settings": ["cache"]}], Schema(RAW))
        lines = {n: next(x for x in text.getvalue().split("\n") if f" {n} " in x and "per byte" in x) for n in ("unit", "clear")}
        self.assertNotIn("setting", lines["unit"])
        self.assertIn("with the setting cache", lines["clear"])

    def test_parts_module_uses_budget_and_wake_without_starving_search(self):
        parts_path = ROOT / "search" / "parts.py"
        self.assertTrue(parts_path.exists())
        self.assertNotIn(".until =", parts_path.read_text())
        sc = Schema({"component": "vmbuild", "meters": [], "limits": {}, "prices": [], "calls": [
            {"name": "Make", "trigger": ["build"], "args": [{"name": "t", "kind": "id", "of": "thing", "lo": 5, "hi": 50}]},
            {"name": "Push", "trigger": ["person"], "args": [{"name": "t", "kind": "id", "of": "thing", "lo": 5, "hi": 50}, {"name": "k", "kind": "int", "lo": 5, "hi": 10}]},
            {"name": "Eval", "trigger": ["person"], "finish": True, "args": []},
        ]})

        def eval_steps(step_list, max_ins=None):
            built, pushed = set(), 0
            out_steps, calls, total, stopped = [], {}, 0, False
            def run_node(s, mult=1):
                nonlocal pushed, total, stopped
                if stopped:
                    return 0, 0, 0
                if "s" in s:
                    ins = sent = skip = 0
                    sub_n = s.get("n", 1) * mult
                    for inner in s["s"]:
                        i, b, sk = run_node(inner, sub_n)
                        ins += i; sent += b; skip += sk
                        if stopped:
                            break
                    return ins, sent, skip
                c, a, n = s["c"], s.get("a", {}), s.get("n", 1) * mult
                skip, cost = 0, 20
                t_val = a["t"].get("b", 5) if isinstance(a.get("t"), dict) else a.get("t")
                k_val = a["k"].get("b", 5) if isinstance(a.get("k"), dict) else a.get("k", 5)
                if c == "Make":
                    assert t_val >= 5
                    built.add(t_val)
                elif c == "Push":
                    if t_val in built:
                        pushed += n * max(1, k_val - 4)
                    else:
                        skip = n
                elif c == "Eval":
                    cost = 5000 * pushed if pushed else 50
                ran = n - skip
                ins = cost * ran
                total += ins
                if max_ins and total > max_ins:
                    stopped = True
                if ran and cost > calls.get(c, {"max": 0})["max"]:
                    calls[c] = {"max": cost, "max_step": 0, "max_at": 0}
                return ins, 5 * n, skip
            for s in step_list:
                ins, sent, skip = run_node(s)
                out_steps.append({"calls": s.get("n", 1), "skipped": skip, "ins": ins, "sent": sent})
                if stopped:
                    break
            return {"ok": True, "odd": 0, "stopped": stopped, "spent": max(10, total), "calls": calls, "steps": out_steps}

        caps_checked = []
        e = engine.Engine.__new__(engine.Engine)
        e.schema, e.folder, e.budget, e.jobs, e.setting, e.record_finds = sc, None, engine.UNLIMITED_BUDGET, 1, [], False
        e.sums = engine.Shared({"spent": 0, "held": 0, "runs": 0, "heap": 0, "full": 0, "lost": 0})
        e.lock = __import__("threading").RLock()
        e.journal = Journal()
        self.addCleanup(e.journal.file.close)
        e.best, e.seen, e.workers, e.slots, e.until, e.own, e.cheap, e.budget_ctl = {}, {}, {}, [], None, 0, 1e9, None
        e.log = lambda *_: None
        e.map = lambda f, items, each=1: [f(x) for x in items]

        def run_one(prog):
            max_ins = prog.get("max_ins")
            if "loop" not in prog:
                return eval_steps(prog["steps"], max_ins)
            first, rounds = prog["loop"]["from"], prog["loop"]["rounds"]
            before, body = prog["steps"][:first], prog["steps"][first:]
            base = eval_steps(before, max_ins) if before else {"spent": 0, "steps": [], "calls": {}, "stopped": False}
            ins_l, sent_l, waited_l, meters_l, pass_l, shape_l, calls = [], [], [], [], [], [], {}
            total_spent, stopped = base["spent"], base.get("stopped", False)
            for _ in range(rounds):
                if e.until is not None and loops.time.time() >= e.until:
                    stopped = True
                    break
                r = eval_steps([*before, *body], max_ins)
                if r.get("stopped"):
                    stopped = True
                    break
                ins = sum(s["ins"] for s in r["steps"]) - base["spent"]
                sent = sum(s["sent"] for s in r["steps"]) - sum(s["sent"] for s in base["steps"])
                total_spent += max(0, ins)
                ins_l.append(max(0, ins))
                sent_l.append(max(1, sent))
                waited_l.append(0)
                meters_l.append([])
                pass_l.append(0)
                shape_l.append("1")
                for k, v in r["calls"].items():
                    calls[k] = max(calls.get(k, 0), v["max"])
            return {"ok": True, "odd": 0, "stopped": stopped, "spent": max(10, total_spent), "setup": base["spent"], "loop": {"ins": ins_l, "sent": sent_l, "waited": waited_l, "paid": {}, "meters": meters_l, "pass": pass_l, "shape": shape_l, "calls": calls}, "calls": base["calls"], "steps": base["steps"]}

        def _send(exe, program):
            loops.time.sleep(2e-3)
            if e.until is not None and loops.time.time() >= e.until:
                return {"ok": False, "err": "timeout"}
            if "tries" in program:
                base = run_one(program) if "loop" in program else {"setup": 0, "loop": {"ins": [0], "sent": [0], "waited": [0], "paid": {}, "meters": [[]], "pass": [0], "shape": ["1"], "calls": {}}}
                tries = [run_one({**t, "steps": [*program["steps"], *t["steps"]], **({"loop": {**t["loop"], "from": len(program["steps"]) + t["loop"]["from"]}} if "loop" in t else {})}) if program["steps"] else run_one(t) for t in program["tries"]]
                return {"ok": True, "tries": tries, "spent": sum(t["spent"] for t in tries), "setup": base["setup"], "loop": base["loop"]}
            return run_one(program)

        orig_ask = e.ask
        def checked_ask(program, cap, *args, **kwargs):
            if "tries" in program and program["tries"] and "loop" not in program["tries"][0]:
                caps_checked.append((len(program["tries"]), program["tries"][0].get("max_ins", 0), cap))
            return orig_ask(program, cap, *args, **kwargs)
        e._send = _send
        e.ask = checked_ask

        l = loops.Loops(e, 1e8, 2.0, None, 1, timed=False)
        res = l.search([])
        self.assertTrue(caps_checked)
        for n_tries, per_try, cap in caps_checked:
            self.assertGreaterEqual(cap, n_tries * per_try)
        self.assertGreater(l.budget.slots["mix", "runs"], 0)
        self.assertGreater(l.budget.slots["search", "runs"], 0)
        self.assertEqual(l.budget.starved(), [])
        self.assertTrue(res)

    def test_batch_mix_metered_front_and_budget_cap(self):
        sc = Schema({"component": "meterfin", "meters": [{"name": "stack", "max": 20}], "limits": {}, "prices": [], "calls": [
            {"name": "Up", "trigger": ["person"], "args": []},
            {"name": "Down", "trigger": ["person"], "args": []},
            {"name": "Work", "trigger": ["person"], "args": []},
            {"name": "Eval", "trigger": ["person"], "finish": True, "args": []},
        ]})

        def eval_steps(step_list):
            height, out_steps, calls, total = 0, [], {}, 0
            def run_seq(xs):
                nonlocal height, total
                ins = sent = skip = 0
                for s in xs:
                    if "s" in s:
                        for _ in range(s.get("n", 1)):
                            i, b, sk = run_seq(s["s"])
                            ins += i; sent += b; skip += sk
                    else:
                        c, n = s["c"], s.get("n", 1)
                        for _ in range(n):
                            if c == "Up":
                                if height < 20:
                                    height += 1; cost = 10
                                else:
                                    skip += 1; cost = 0
                            elif c == "Down":
                                if height > 0:
                                    height -= 1; cost = 10
                                else:
                                    skip += 1; cost = 0
                            elif c == "Work":
                                cost = 10 + 100 * height
                            else:
                                cost = 20
                            ins += cost; sent += 2
                            if cost > calls.get(c, {"max": 0})["max"]:
                                calls[c] = {"max": cost, "max_step": 0, "max_at": 0}
                return ins, sent, skip
            for s in step_list:
                ins, sent, skip = run_seq([s])
                total += ins
                out_steps.append({"calls": s.get("n", 1), "skipped": skip, "ins": ins, "sent": sent, "meters": {"stack": height}})
            return {"ok": True, "odd": 0, "spent": max(10, total), "calls": calls, "steps": out_steps}

        e = engine.Engine.__new__(engine.Engine)
        e.schema, e.folder, e.budget, e.jobs, e.setting, e.record_finds = sc, None, 2e7, 1, [], False
        e.sums = engine.Shared({"spent": 0, "held": 0, "runs": 0, "heap": 0, "full": 0, "lost": 0})
        e.lock = __import__("threading").RLock()
        e.journal = Journal()
        self.addCleanup(e.journal.file.close)
        e.best, e.seen, e.workers, e.slots, e.until, e.own, e.cheap, e.budget_ctl = {}, {}, {}, [], None, 0, 1e9, None
        e.log = lambda *_: None
        e.map = lambda f, items, each=1: [f(x) for x in items]
        e._send = lambda exe, p: {"ok": True, "tries": [eval_steps(t["steps"]) for t in p["tries"]], "spent": sum(eval_steps(t["steps"])["spent"] for t in p["tries"])} if "tries" in p else eval_steps(p["steps"])
        ctl = engine.Budget(e, max_ins=5e6, phases=("mix",))
        waker = loops.wake.Waker(e, ctl)
        bm = parts.Parts(e, ctl, waker)
        with ctl.phase("mix", ins=5e6, seconds=1.0):
            r = bm.raised()
        self.assertTrue(r)
        self.assertEqual(r[0][0], "stack")
        self.assertEqual(r[0][1]["c"], "Up")
        self.assertLessEqual(e.spent, 5e6)

    def test_batch_mix_seed_budget_interleaving_and_guards(self):
        sc = Schema({"component": "fairmix", "meters": [{"name": "stack", "max": 20}], "limits": {}, "prices": [], "calls": [
            {"name": "A", "trigger": ["person"], "args": [{"name": "k", "kind": "int", "lo": 0, "hi": 30}]},
            {"name": "B", "trigger": ["person"], "args": []},
            {"name": "C", "trigger": ["person"], "args": []},
            {"name": "Eval", "trigger": ["person"], "finish": True, "args": []},
        ]})

        def eval_steps(step_list):
            loops.time.sleep(0.05)
            out_steps, calls, total = [], {}, 0
            for s in step_list:
                c = s.get("c") or s["s"][-1]["c"]
                cost = 300 if c == "C" else 100
                total += cost
                out_steps.append({"calls": 1, "skipped": 0, "ins": cost, "sent": 2, "meters": {"stack": 1}})
                calls[c] = {"max": cost, "max_step": 0, "max_at": 0}
            return {"ok": True, "odd": 0, "spent": max(10, total), "calls": calls, "steps": out_steps}

        e = engine.Engine.__new__(engine.Engine)
        e.schema, e.folder, e.budget, e.jobs, e.setting, e.record_finds = sc, None, engine.UNLIMITED_BUDGET, 1, [], False
        e.sums = engine.Shared({"spent": 0, "held": 0, "runs": 0, "heap": 0, "full": 0, "lost": 0})
        e.lock = __import__("threading").RLock()
        e.journal = Journal()
        self.addCleanup(e.journal.file.close)
        e.best, e.seen, e.workers, e.slots, e.until, e.own, e.cheap, e.budget_ctl = {}, {}, {}, [], None, 0, 1e9, None
        e.log = lambda *_: None
        e.map = lambda f, items, each=1: [f(x) for x in items]
        e._send = lambda exe, p: {"ok": False, "err": "timeout"} if e.until is not None and loops.time.time() >= e.until else ({"ok": True, "tries": [eval_steps(t["steps"]) for t in p["tries"]], "spent": 100} if "tries" in p else eval_steps(p["steps"]))

        ctl = engine.Budget(e, deadline=loops.time.time() + 1.0, clock=lambda: loops.time.time(), phases=("mix",))
        waker = loops.wake.Waker(e, ctl)
        bm = parts.Parts(e, ctl, waker)
        progs = [[{"c": "A", "a": {"k": i}, "n": 1}, {"c": "A", "a": {"k": i + 1}, "n": 1}] for i in range(20)] + [[{"c": "B", "a": {}, "n": 1}, {"c": "B", "a": {}, "n": 1}]]
        seen_seeds = []
        orig_often = bm.often
        def spy_often(forms):
            seen_seeds.append([f[-1]["c"] for f in forms])
            return orig_often(forms)
        bm.often = spy_often
        with ctl.phase("mix", seconds=1.0):
            bm.search(progs, 1e7, lambda path, forms: None)
        self.assertTrue(seen_seeds)
        self.assertIn("A", seen_seeds[0])
        self.assertIn("B", seen_seeds[0])
        self.assertIn("C", seen_seeds[0])
        waker.finish_names = set()
        self.assertEqual(bm.value({"ok": True, "odd": 0, "steps": [{"calls": 1, "skipped": 0, "ins": 50, "sent": 5}], "calls": {"A": {"max": 50}}}, call="A"), (10.0, 50))
        bm.shift = lambda base, x, n=1: {"stack": -5}
        asked_ends = []
        bm.values = lambda forms, *a, **kw: asked_ends.extend(forms) or [(0, 0)] * len(forms)
        bm.mixed([{"c": "A", "a": {"k": 0}, "n": 2}], [{"c": "C", "a": {}, "n": 1}], [(5, {"c": "B", "a": {}, "n": 1}, "stack")], 1e7, lambda *_: None, [])
        self.assertEqual(asked_ends, [])

    def test_mix_judges_emitted_forms_even_when_wide_exhausts_inner_deadline(self):
        sc = Schema({"component": "mixhandoff", "meters": [], "limits": {}, "prices": [], "calls": [
            {"name": "Work", "trigger": ["person"], "args": []},
            {"name": "Eval", "trigger": ["person"], "finish": True, "args": []},
        ]})

        def run_one(prog):
            steps_out = [{"calls": 1, "skipped": 0, "ins": 500, "sent": 2} for _ in prog["steps"]]
            if "loop" not in prog:
                return {"ok": True, "odd": 0, "spent": 500, "calls": {"Eval": {"max": 500, "max_step": 0, "max_at": 0}}, "steps": steps_out}
            n = prog["loop"]["rounds"]
            return {"ok": True, "odd": 0, "spent": 500 * n, "setup": 0, "loop": {"ins": [500] * n, "sent": [2] * n, "waited": [0] * n, "paid": {}, "meters": [[]] * n, "pass": [0] * n, "shape": ["1"] * n, "calls": {"Eval": 500}}, "calls": {}, "steps": []}

        e = engine.Engine.__new__(engine.Engine)
        e.schema, e.folder, e.budget, e.jobs, e.setting, e.record_finds = sc, None, engine.UNLIMITED_BUDGET, 1, [], False
        e.sums = engine.Shared({"spent": 0, "held": 0, "runs": 0, "heap": 0, "full": 0, "lost": 0})
        e.lock = __import__("threading").RLock()
        e.journal = Journal()
        self.addCleanup(e.journal.file.close)
        e.best, e.seen, e.workers, e.slots, e.until, e.own, e.cheap, e.budget_ctl = {}, {}, {}, [], None, 0, 1e9, None
        e.log = lambda *_: None
        e.map = lambda f, items, each=1: [f(x) for x in items]
        e._send = lambda exe, p: {"ok": False, "err": "timeout"} if e.until is not None and loops.time.time() >= e.until else ({"ok": True, "setup": 0, "tries": [run_one(t) for t in p["tries"]], "spent": 500} if "tries" in p else run_one(p))

        l = loops.Loops(e, 1e8, 0.2, None, 0, timed=False)
        l.first = 1
        self.addCleanup(l.journal.file.close)
        waker = loops.wake.Waker(e, l.budget)
        def exhaust_wide(self_bm, value, n, form, most):
            loops.time.sleep(max(0.0, (e.until - loops.time.time()) + 0.01) if e.until else 0.01)
            return [[{"n": n, "s": form}]]
        with mock.patch.object(parts.Parts, "wide", exhaust_wide):
            l.mix([], waker)
        l.journal.read()
        self.assertTrue(l.pool)
        self.assertGreater(l._left(loops.SEARCH_END), 0)
        said, form = [], [{"c": "Work", "a": {}, "n": 1}]
        e.log = said.append
        with l.budget.phase("mix", seconds=0):
            l.judge_all([form, form, [*form, *form]], waker)
        self.assertEqual(said, ["2 of 2 groups were not judged to the end, their time was over"])

    def test_an_open_loop_that_could_not_be_judged_stays_open(self):
        steps_ = lambda p: [{"c": "Give", "a": {"t": {"r": 1, "k": [1]}, "p": p}, "n": 1}]
        lines = [{"what": "open", "n": i, "from": "loops 1", "list": "per_byte", "who": "person", "call": "Give", "cost": 50 * i, "per_byte": 50 * i, "per_second": 1, "program": loops.looped([], steps_(i), 30)} for i in (1, 2, 3)]
        with tempfile.TemporaryDirectory() as d:
            memory = Path(d) / "toy.jsonl"
            memory.write_text("".join(json.dumps(x) + "\n" for x in lines))
            _, known = loops.take.read_memory_inputs([str(memory)])

        def work(l, _):
            for i, short in ((0, 0), (1, 1)):
                l.judge = lambda *a, short=short, **k: setattr(l.e, "not_run", getattr(l.e, "not_run", 0) + short)
                l.saved((1, 0), [], known[i]["program"]["steps"])
        l = loops.Loops(Toy(), 4e9, 5, None, timed=False)
        with mock.patch.object(loops.Loops, "work", work):
            l.search([], saved=([], [x["program"] for x in known]), waiting=known, woken=[{"call": "Give"}])
        rows = loops.take.lines_of_loops(l.open, "loops 2")
        self.assertEqual([(r["what"], r["cost"], r["program"]["steps"]) for r in rows], [("open", 100, steps_(2)), ("open", 150, steps_(3))])

    def test_what_waits_and_beats_the_confirmed_is_confirmed_first(self):
        one = lambda p: loops.looped([], [{"c": "Give", "a": {"t": {"r": 1, "k": [1]}, "p": p}, "n": 1}], 30)
        line = lambda what, cost, p, rate="per_byte": {"what": what, "list": rate, "call": "Give", "cost": cost, "program": one(p)}
        known = [line("loop", 100, 1), line("open", 101, 2), line("open", 300, 3), line("open", 200, 4), line("open", 9e9, 5, "per_second"), line("open", 999, 6)]
        self.assertEqual(loops.ahead_of_all(known, [one(p) for p in range(1, 6)]), [one(3), one(5)])

    def test_a_job_that_only_confirms_does_nothing_else(self):
        program = loops.looped([], [{"c": "Give", "a": {"t": {"r": 1, "k": [1]}, "p": 1}, "n": 1}], 30)
        row = {"list": "per_byte", "call": "Give", "per_byte": 7, "program": program}
        x = loops.Loop([], program["steps"], ("person", "Give", 0, (0,)), (0, 0), {"setup": 0, "paid": [0] * 5, "loop": {"ins": [1]}})
        for held in (True, False):
            l = loops.Loops(Toy(), 4e9, 5, None, timed=False)
            l.work = l.mix = lambda *a, **k: self.fail("more than confirming")
            l.e.log = lambda line: None
            l.keep = lambda x: kept.append(x) or [0] * held
            kept = []
            with mock.patch.object(loops.Loops, "run", lambda *a, **k: [{"ok": held}]), mock.patch.object(loops.Loops, "rated", lambda *a: [x] * held):
                l.search([], saved=([], [program]), waiting=[row], ahead=[program], only=True)
            self.assertEqual((kept, l.open), ([x] * held, []))
        l = loops.Loops(Toy(), 4e9, 5, None, timed=False)
        l.e.log = lambda line: None

        def one_pace(*a, life, **k):
            l.e.not_run = getattr(l.e, "not_run", 0) + (life == loops.PASS_S[1])
            return [{"ok": True} if life == loops.PASS_S[0] else None]
        with mock.patch.object(l, "run", one_pace), mock.patch.object(l, "rated", lambda *a: []):
            l.search([], saved=([], [program]), waiting=[row], ahead=[program], only=True)
        self.assertEqual([d["per_byte"] for d in l.open], [7])

    def turn_of_one(self, proved, lacks=False, cost=300, at_the_end=(98, 98)):
        program = loops.looped([], [{"c": "Give", "a": {"t": {"r": 1, "k": [1]}, "p": 1}, "n": 1}], 30)
        known = [{"what": "open", "list": "per_byte", "call": "Give", "cost": cost, "per_byte": cost, "program": program}]
        x = loops.Loop([], program["steps"], ("person", "Give", 0, (0,)), (cost, cost), {"setup": 0, "paid": [0] * 5, "loop": {"ins": [1]}})
        l = loops.Loops(Toy(), 4e9, 600, None, timed=False)
        l.e.log = lambda line: None

        x.at_the_end = at_the_end

        def run(*a, **k):
            l.e.not_run = getattr(l.e, "not_run", 0) + lacks
            return [None if lacks else {"ok": True}]
        with mock.patch.object(l, "run", run), mock.patch.object(l, "rated", lambda *a: [] if lacks else [x]), mock.patch.object(l, "proved", lambda *a: proved(l)):
            l.search([], saved=([], [program]), waiting=known, ahead=[program], only=True)
        return [(d["cost"], d["tried_s"], d["ended_s"]) for d in loops.take.lines_of_loops(l.open, "loops 1")], l.done

    def test_a_loop_that_was_measured_to_the_end_is_closed_also_if_it_came_out_cheaper(self):
        rows = [{"per_byte": 98, "per_second": 98, "visits": 0, "list": name, "call": "Give", "who": "person", "share": {}, "lasts": None, "program": {}} for name in ("per_byte", "per_second")]
        is_open, done = self.turn_of_one(lambda l: rows)
        self.assertEqual((is_open, [x.rows[0]["per_byte"] for x in done.values()]), ([], [98, 98]))
        with mock.patch.object(loops.Loops, "place", lambda *a: []):
            self.assertEqual(self.turn_of_one(lambda l: rows), ([], {}))
        is_open, done = self.turn_of_one(lambda l: rows, at_the_end=None)
        self.assertEqual((is_open, [x.rows[0]["per_byte"] for x in done.values()]), ([(300, 600, 0)], [98, 98]))
        self.assertEqual(self.turn_of_one(lambda l: rows, at_the_end=(290, 290))[0], [(300, 600, 1)])

    def test_large_first_rounds_hide_no_estimate_as_long_as_only_the_short_proof_had_time(self):
        class Large(Formula):
            turns_cheap, drains = math.inf, False

            def answer(self, steps, loop, seed, start=0):
                a, l = super().answer(steps, loop, seed, start), loop.get("rounds", 0)
                large = lambda i: loop.get("from") and i < 2
                a["loop"]["sent"] = [10 ** 7 if large(start + i) else 10 for i in range(l)]
                a["loop"]["ins"] = [10 ** 8 if large(start + i) else 5000 + (start + i) * 7919 % 9973 % 97 if start + i < self.turns_cheap else 20 for i in range(l)]
                a["loop"].update(shape=[*range(start, start + l)], meters=[[9000 - start - i if self.drains else 1] for i in range(l)])
                return a
        for cheap, drains, money, want in ((math.inf, False, 0, None), (math.inf, False, 1e12, False), (1000, False, 0, None), (1000, False, 1e12, True), (math.inf, True, 1e12, True)):
            with self.subTest(cheap=cheap, drains=drains, money=money):
                search, x = fresh(engine := Large(lambda used, turn: 5000))
                engine.turns_cheap, engine.drains = cheap, drains
                with mock.patch.object(search, "money", lambda: money):
                    search.tell("add", x, None)
                    search.tested(x)
                    self.assertLess(x.rows[0]["per_byte"], 15)
                    self.assertEqual((len(x.rows[0]["paces"]) and max(p["rounds"] for p in x.rows[0]["paces"]) >= 3840, x.at_the_end is not None), (bool(money), bool(money)))
                    self.assertEqual((search.answers(x)[0], search.lacked_time), (want, want is None))
                self.assertEqual([r["per_byte"] for r in search.unconfirmed() if r["list"] == "per_byte"], [500] * (want is not True))

    def test_a_loop_with_rounds_in_a_round_runs_on_before_it_is_closed(self):
        row = lambda value: {"per_byte": value, "per_second": value}
        for until, stopped, want in ((60, False, True), (math.inf, False, False), (60, True, None)):
            search, x = fresh(Formula(lambda used, turn: 5000 if turn < until else 50))
            x = loops.Loop(x.before, [{"n": 32, "s": x.tail, "pass": True}], x.key, (500, 1), {"setup": 0, "paid": [0] * 5, "loop": {"ins": [1]}})
            x.rows, x.at_the_end, asked = [row(98), row(98)], (500, 500), []

            def ask(p, cap, ask=search.e.ask):
                asked.append(p["loop"]["rounds"])
                l = {"ins": [5000 if i < until else 50 for i in range(120)], "sent": [10] * 120, "waited": [0] * 120, "refused": [0] * 120, "paid": {}}
                return {"ok": True, "odd": 0, "loop": l, **({"stopped": True} if stopped else {})}
            search.e.ask = ask
            self.assertEqual((search.answers(x), {*asked}), ([want, True], {120}))

    def test_a_loop_behind_one_that_was_measured_far_cheaper_is_handed_on(self):
        with tempfile.TemporaryDirectory() as d:
            search = loops.Loops(Toy(), 4e9, 600, Path(d) / "out.json", timed=False)
            dear, next_one = (loops.Loop([], [{"c": "Give", "a": {"t": {"r": 1, "k": [1]}, "p": p}, "n": 1}], ("person", "Give", 0, (0,)), (cost, 1), {"setup": 0, "paid": [0] * 5, "loop": {"ins": [1]}}) for p, cost in ((1, 3754), (2, 2000)))
            for x in (dear, next_one):
                x.at_the_end = 98, 98
                search.tell("add", x, None)
            self.assertEqual([r["per_byte"] for r in search.unconfirmed()], [3754])
            rows = [{"per_byte": 98, "per_second": 98, "visits": 0, "list": name, "call": "Give", "who": "person", "share": {}, "lasts": None, "program": {}} for name in ("per_byte", "per_second")]
            with mock.patch.object(search, "proved", lambda *_: rows):
                search.tested(dear)
            self.assertEqual([r["per_byte"] for r in search.unconfirmed()], [2000])
            self.assertEqual((search.done["person", "Give", 0].rows[0]["per_byte"], search.standing()["person", "Give", 0]), (98, 2000))
            with mock.patch.object(search, "proved", lambda *_: rows), mock.patch.object(search, "place", lambda *_: []):
                search.done.clear()
                search.write()
                self.assertEqual([r["per_byte"] for r in json.loads((Path(d) / "out.json").read_text()) if r.get("unconfirmed")], [2000])
                search.tested(next_one)
            self.assertEqual((search.unconfirmed(), search.standing()), ([], {}))

    def test_an_open_loop_says_whether_its_turn_ran_out_or_ended_early(self):
        self.assertEqual(self.turn_of_one(None, lacks=True)[0], [(300, 600, 1)])

        def slow(l):
            loops.time.sleep(600)
        self.assertEqual(self.turn_of_one(slow)[0], [(300, 600, 0)])
        with mock.patch.object(loops.Loops, "money", lambda self: 0):
            self.assertEqual(self.turn_of_one(lambda l: None)[0], [(300, 600, 0)])
        self.assertEqual(self.turn_of_one(lambda l: None)[0], [])

    def test_loops_that_are_never_confirmed_get_longer_turns_and_then_none(self):
        one = lambda p: loops.looped([], [{"c": "Give", "a": {"t": {"r": 1, "k": [1]}, "p": p}, "n": 1}], 30)
        line = lambda call, cost, p: {"what": "open", "list": "per_byte", "call": call, "cost": cost, "per_byte": cost, "program": one(p)}
        known, turns, jobs = [line("Give", 300, 1), line("Give", 200, 2), line("Look", 100, 3), line("Point", 100, 4)], [], 0

        def job(seconds, only):
            l = loops.Loops(Toy(), 4e9, seconds, None, timed=False)
            l.e.log, l.work, l.mix = lambda line: None, lambda *a: None, lambda *a, **k: None

            def confirmed(steps, at):
                turns.append((steps[0]["a"]["p"], round(l.budget.remaining_s())))
                if steps[0]["a"]["p"] == 4 and turns[-1][1] > 400:
                    l.tell("judged", json.dumps(steps))
                return False
            l.confirmed = confirmed
            l.search([], saved=([], [d["program"] for d in known]), waiting=known, ahead=loops.ahead_of_all(known, [d["program"] for d in known]), only=only)
            return loops.take.lines_of_loops(l.open, "loops 1")
        while any(loops.take.worth_a_turn(d, 600) for d in known) and jobs < 30:
            known, jobs = job(600, True), jobs + 1
        self.assertLess(jobs, 30)
        self.assertEqual(sorted((d["program"]["steps"][0]["a"]["p"], d["tried_s"]) for d in known), [(1, 600), (2, 600), (3, 600)])
        self.assertEqual(len(turns), len(set(turns)))
        turns.clear()
        self.assertEqual([d["tried_s"] for d in job(1800, False)], [600] * 3)
        self.assertEqual(turns, [])
        job(1800, True)
        self.assertEqual([seconds for _, seconds in turns], [900, 900])

    def judged(self, engine, *tails):
        search = loops.Loops(engine, 4e9, 99, timed=False)
        search.work = lambda process: None
        for i, tail in enumerate(tails):
            search.judge((i, 0), [], [tail])
        return search, search.search_on()

    def test_a_confirmed_loop_says_its_estimated_time_beside_its_instructions(self):
        search, rows = self.judged(Cold(lambda used, turn: 1000 if used[0] == 500 else 5000, lambda used: 50 if used[0] == 500 else 1), given_unit(1), given_unit(500))
        self.assertEqual([(r["list"], r["per_byte"], r["kins"], r["l2"], r["l2_middle"], r["time_per_byte"]) for r in rows], [("per_byte", 500, 0, 1, 1, 540), ("per_second", 500, 0, 1, 1, 540)])
        self.assertAlmostEqual(rows[1]["time_per_second"], 5400 / (10 / 1e7 + 5400 / 13.3e9))
        with contextlib.redirect_stdout(io.StringIO()) as text:
            loops.print_loops([{**r, "sizes": [], "breaks": []} for r in rows], search.s)
        self.assertIn("estimated time 540 per byte", text.getvalue())
        with tempfile.TemporaryDirectory() as folder:
            memory = loops.take.Memory(folder, "toy")
            memory.add(loops.take.lines_of_loops([{**r, "component": "toy"} for r in rows], "loops 1"))
            self.assertEqual([(d["cost"], d["ins"], d["l2"], d["time_per_byte"]) for d in memory.lines()][:1], [(500, 5000, 1, 540)])
            with mock.patch("engine.MISS_INSTRUCTIONS", 800):
                self.assertEqual([(d["cost"], d["time_per_byte"]) for d in loops.take.Memory(folder, "toy").lines()][:1], [(500, 580)])

    def test_kernel_and_misses_are_asked_for_only_where_a_loop_is_confirmed(self):
        e = engine.Engine.__new__(engine.Engine)
        e.jobs, e.journal, e.best = 1, Journal(), {}
        e.schema, e.budget, e.sums, e.lock, e.record_finds, e.until, e.own = Schema(RAW), 1e9, engine.Shared({k: 0 for k in ("spent", "held", "runs", "heap", "full", "lost")}), contextlib.nullcontext(), False, None, 0
        sent = []
        e._send = lambda exe, program: sent.append(program["only"]) or {"ok": True, "spent": 0, "tries": []}
        search = loops.Loops(e, 1e3, 99)
        give = given_unit(1)
        for before in ([], [{"c": "Look", "a": {"p": 1}, "n": 1}]):
            search.run(before, [give])
        e.ask(loops.fair([], give, 5), 1e3)
        e.ask({"steps": give}, 1e3)
        self.assertEqual([{"kins", "l2"} <= {*only} for only in sent], [False, False, True, False])
        self.assertEqual(["max_l2" in only for only in sent], [True, False, False, True])

    def test_the_columns_of_time_change_no_run(self):
        class Warm(Toy):
            asked, factor = 0, None

            def play(self, held, program):
                self.asked += 1
                a = super().play(held, program)
                if self.factor is not None:
                    l = a["loop"]
                    l["kins"], l["l2"] = [[v * self.factor // 400 for v in l["ins"]] for _ in range(2)]
                return a

        def whole(factor):
            toy = Warm()
            toy.factor = factor
            give = {"n": 2, "s": [{"c": "Give", "a": {"t": {"k": [0, 1]}, "p": {"k": [1, 0]}}, "n": 20}]}
            number = iter(range(10 ** 9))
            with mock.patch.object(loops, "time", Clock()), mock.patch.object(loops.os, "urandom", lambda n: next(number).to_bytes(n, "big")):
                search = loops.Loops(toy, 4e4, 4, timed=False)
                rows = search.search([([give, {"c": "Leave", "a": {"p": 0}, "n": 1}], "Leave")])
            return toy.asked, [{k: v for k, v in r.items() if k != "paces" and not k.startswith(("time_", "kins", "l2", "sent", "idle_s", "apart_s"))} for r in rows]
        without = whole(None)
        self.assertGreater(without[0], 300)
        self.assertTrue(without[1])
        for factor in (0, 1, 3):
            self.assertEqual(whole(factor), without)

    def searched(self, e, programs, seconds=6, **how):
        number = iter(range(10 ** 9))
        with mock.patch.object(loops.os, "urandom", lambda n: next(number).to_bytes(n, "big")):
            search = loops.Loops(e, 4e6, seconds, timed=False)
            return search, search.search(programs, **how)

    def test_a_call_of_the_operator_stands_in_front_of_a_loop_and_never_in_it(self):
        one = lambda c, **a: {"c": c, "a": a, "n": 1}
        for front, target, own in ((one("Open", v=3), "Ask", ["Open"]), (one("Tune", v=100), "Sort", ["Tune"])):
            desk = Desk()
            search, rows = self.searched(desk, [([front, one("Count"), one(target)], target), ([one("Chat")], "Chat"), ([one(target)], target)])
            self.assertTrue(desk.tails)
            self.assertEqual([t for t in desk.tails if t], [])
            first = [r for r in rows if r["list"] == "per_byte"]
            apart = [r for r in first if "settings" in r]
            self.assertEqual([(r["call"], r["settings"], r["setup_settings"]) for r in apart], [(target, own, 1)])
            self.assertEqual(first[-1], apart[0])
            at = apart[0]["program"]["loop"]["from"]
            self.assertEqual([z["c"] for z in apart[0]["program"]["steps"][:at]], own)
            self.assertIn(target, {r["call"] for r in first if "settings" not in r})
            self.assertLess({r["call"]: r["per_byte"] for r in first if "settings" not in r}[target], apart[0]["per_byte"] / 10)
            with contextlib.redirect_stdout(io.StringIO()) as text:
                loops.print_loops(rows, desk.schema)
            usual, _, behind = text.getvalue().partition("most work per byte, after calls that nobody outside can bring about")
            self.assertIn("with the setting Tune" if target == "Sort" else "after 1 Open, which nobody outside can bring about", behind)
            self.assertIn("1 calls by nobody outside setup", behind)
            self.assertNotIn(own[0], usual)

    def test_no_size_makes_more_of_such_calls(self):
        class Stack(Desk):
            def call(self, held, name, a):
                cost = super().call(held, name, a)
                if name == "Open":
                    held["Opens", 0] = held.get(("Opens", 0), 0) + 1
                return (10000 * held.get(("Opens", 0), 0) + 300, 10) if name == "Ask" else cost
        one = lambda c, n=1, **a: {"c": c, "a": a, "n": n}
        _, rows = self.searched(Stack(), [([one("Open", 4, v=3), one("Ask", v=0)], "Ask")], 20)
        apart = [r for r in rows if "settings" in r]
        self.assertTrue(apart)
        self.assertEqual({(r["setup_settings"], r["per_byte"]) for r in apart if r["call"] == "Ask"}, {(4, 4030)})

    def test_such_a_call_goes_if_only_the_share_of_each_call_changes(self):
        class Turned(Desk):
            def call(self, held, name, a):
                cost, tuned = super().call(held, name, a), ("Tune", 0) in held
                return ({"Sort": 4000 + 2000 * tuned, "Chat": 6000 - 2000 * tuned}[name], 10) if name in ("Sort", "Chat") else cost
        one = lambda c, **a: {"c": c, "a": a, "n": 1}
        search = loops.Loops(Turned(), 4e6, 99, timed=False)
        search.judge((0, 0), [one("Tune", v=100)], [[one("Sort"), one("Chat")]])
        self.assertFalse([k for k in search.pool if engine.OUTSIDE in k])
        search.keep(search.ranked()["person", "Chat", 0][0])
        self.assertEqual({(k[1], k[2]): y.before for k, y in search.done.items()}, {("Chat", 0): [], ("Chat", 1): []})
        self.assertEqual(search.unconfirmed(), [])

    def test_a_start_keeps_such_a_call_if_it_matters_by_more_than_a_tenth(self):
        class Tuned(Desk):
            def call(self, held, name, a):
                cost = super().call(held, name, a)
                return (self.tuned if held.get(("Tune", 0), 0) >= 50 else 10000, 10) if name == "Sort" else cost
        one = lambda c, n=1, **a: {"c": c, "a": a, "n": n}
        for tuned, kept in ((15000, True), (10800, False), (200000, True)):
            desk = Tuned()
            desk.tuned = tuned
            search = loops.Loops(desk, 4e6, 99, timed=False)
            program = [one("Chat", 8), one("Open", 4, v=3), one("Tune", v=100), one("Chat", 4), one("Sort")], "Sort"
            for share in loops.UNFOLD_CAP_SHARES:
                x = search.lighter(program, share, True)
                self.assertEqual([(z["c"], z["a"]["v"] >= 50, z["n"]) for z in x[0]] if x else None, [("Tune", True, 1)] if kept else None)
                self.assertEqual([z["c"] for z in search.lighter(program, share)[0]], [])
            _, rows = self.searched(desk, [([one("Chat", 8), one("Tune", v=100), one("Sort")], "Sort")], 20)
            self.assertEqual({(r["call"], tuple(r["settings"]), r["setup_settings"], r["per_byte"]) for r in rows if "settings" in r and (r["list"], r["call"]) == ("per_byte", "Sort")}, {("Sort", ("Tune",), 1, tuned / 10)} if kept else set())

    def test_no_open_loop_has_such_a_call_that_it_does_not_need(self):
        one = lambda c, **a: {"c": c, "a": a, "n": 1}
        desk = Desk()
        search = loops.Loops(desk, 4e6, 99, timed=False)
        search.judge((0, 0), [], [[one("Chat")]])
        before = desk.asked
        search.judge((0, 1), [one("Open", v=3)], [[one("Chat")]])
        self.assertEqual(desk.asked - before, 5)
        search.judge((0, 2), [one("Open", v=3)], [[one("Ask", v=0)]])
        self.assertEqual({(k[1], k[2], *k[4:]) for k in search.pool}, {("Chat", 0), ("Chat", 1), ("Ask", 0, engine.OUTSIDE), ("Ask", 1, engine.OUTSIDE)})
        self.assertEqual(sum(map(len, search.pool.values())), 4)
        _, rows = self.searched(desk, [([one("Open", v=3), one("Chat")], "Chat"), ([one("Open", v=3), one("Ask", v=0)], "Ask")], 2)
        apart = [r for r in search.unconfirmed() if "settings" in r]
        self.assertEqual({r["call"] for r in apart}, {"Ask"})
        loop = lambda call, cost: {"what": "open", "list": "per_byte", "who": "person", "call": call, "cost": cost, "per_byte": cost, "per_second": 1, "settings": ["Open"], "program": loops.looped([one("Open", v=3)], [one(call)], 30)}
        for only in (True, False):
            desk = Desk()
            desk.log = lambda line: None
            known = [loop("Chat", 300), loop("Sort", 190)]
            search = loops.Loops(desk, 4e6, 20, timed=False)
            rows = search.search([], saved=([], [d["program"] for d in known]), waiting=known, ahead=[d["program"] for d in known], only=only)
            self.assertFalse([r for r in [*rows, *search.open] if "settings" in r and r["call"] in ("Chat", "Sort")])
            self.assertTrue({"Chat", "Sort"} <= {r["call"] for r in rows})

    def test_making_a_start_smaller_never_comes_back_to_the_same_program(self):
        class Below(Desk):
            def __init__(self):
                super().__init__()
                raw = json.loads(json.dumps(self.schema.raw))
                next(c for c in raw["calls"] if c["name"] == "Open")["args"][0]["lo"] = -1000
                self.schema, self.programs = Schema(raw), []

            def ask(self, program, cap, limit=1, exe="worker"):
                self.programs.append(json.dumps(program["steps"]))
                return super().ask(program, cap, limit, exe)
        one = lambda c, n=1, **a: {"c": c, "a": a, "n": n}
        for v in (700, -900, -1000):
            desk = Below()
            x = loops.Loops(desk, 4e6, 99, timed=False).lighter(([one("Chat", 8), one("Open", 2, v=v), one("Ask", v=90)], "Ask"), 0.6, True)
            self.assertEqual(([(z["c"], z["n"], z["a"]) for z in x[0]], x[1]["a"]), ([("Open", 1, {"v": -1000})], {"v": 0}))
            self.assertLess(len(desk.programs), 2 * len({*desk.programs}))
        search = loops.Loops(Below(), 4e6, 99, timed=False)
        values = lambda v: {b[0]["a"]["v"] for b, _ in search.less([one("Open", v=v)], [one("Ask", v=0)]) if b}
        self.assertEqual([values(v) - {v} for v in (9, 1, 0, -1, -999, -1000)], [{-1000, 4}, {-1000, 0}, {-1000}, {-1000}, {-1000}, set()])

    def test_a_call_that_is_not_needed_ends_a_start_before_it_is_made_smaller(self):
        one = lambda c, n=1, **a: {"c": c, "a": a, "n": n}
        desk = Desk()
        search = loops.Loops(desk, 4e6, 99, timed=False)
        self.assertIsNone(search.lighter(([one("Chat", 8), one("Open", 2, v=3), one("Chat", 9), one("Sort")], "Sort"), 0.1, True))
        self.assertEqual(desk.asked, 3)
        before = desk.asked
        self.assertIsNone(search.lighter(([one("Chat", 8), one("Sort"), one("Open", 2, v=3)], "Sort"), 0.1, True))
        self.assertEqual(desk.asked - before, 1)

        class Less(Desk):
            def call(self, held, name, a):
                cost = super().call(held, name, a)
                held["Chats", 0] = held.get(("Chats", 0), 0) + (name == "Chat")
                return (20000 if ("Open", 0) in held or not held["Chats", 0] else 300, 10) if name == "Ask" else cost
        desk = Less()
        self.assertIsNone(loops.Loops(desk, 4e6, 99, timed=False).lighter(([one("Chat"), one("Open", v=3), one("Ask", 1, v=90)], "Ask"), 0.1, True))
        self.assertEqual(desk.asked, 4)

    def test_a_loop_that_cannot_run_without_such_a_call_needs_it(self):
        class Odd(Desk):
            def ask(self, program, cap, limit=1, exe="worker"):
                a = super().ask(program, cap, limit, exe)
                for p, b in zip((program, *program.get("tries", ())), (a, *a.get("tries", ()))) if a else ():
                    whole = [*(program["steps"] if p is not program else ()), *p["steps"]]
                    if "Ask" in str(whole) and "Open" not in str(whole):
                        b.update(stopped=True, odd=1)
                return a
        one = lambda c, **a: {"c": c, "a": a, "n": 1}
        desk = Odd()
        desk.log = lambda line: None
        known = {"what": "open", "list": "per_byte", "who": "person", "call": "Ask", "cost": 5000, "per_byte": 5000, "per_second": 1, "settings": ["Open"], "program": loops.looped([one("Open", v=3)], [one("Ask", v=0)], 30)}
        search, rows = self.searched(desk, [], 20, saved=([], [known["program"]]), waiting=[known], ahead=[known["program"]])
        self.assertIn(("Ask", 5000, 1), {(r["call"], r["per_byte"], r["setup_settings"]) for r in rows if "settings" in r})
        self.assertFalse([r for r in search.open if r["call"] == "Ask"])

    def test_two_such_calls_that_matter_only_together_both_stay(self):
        class Two(Desk):
            def call(self, held, name, a):
                cost = super().call(held, name, a)
                return (round(10000 * self.gain ** ((("Open", 0) in held) + (("Tune", 0) in held))), 10) if name == "Ask" else cost
        one = lambda c, **a: {"c": c, "a": a, "n": 1}
        for gain, kept in ((1.08, ["Open", "Tune"]), (1.04, None)):
            desk = Two()
            desk.gain = gain
            program = [one("Open", v=3), one("Count"), one("Tune", v=100), one("Ask", v=0)], "Ask"
            x = loops.Loops(desk, 4e6, 99, timed=False).lighter(program, 0.1, True)
            self.assertEqual([z["c"] for z in x[0]] if x else None, kept)
            _, rows = self.searched(desk, [program], 20)
            self.assertEqual({(tuple(r["settings"]), r["per_byte"]) for r in rows if "settings" in r and (r["list"], r["call"]) == ("per_byte", "Ask")}, {(tuple(kept), 1166.4)} if kept else set())

    def test_a_loop_behind_such_a_call_is_told_only_if_no_ordinary_one_is_as_good(self):
        search = loops.Loops(Desk(), 4e6, 99, timed=False)
        row = lambda call, value, **more: {"who": "person", "call": call, "per_byte": value, "per_second": value, "visits": 0, **more}
        rows = [row("Ask", 100), row("Ask", 105, settings=["Open"]), row("Sort", 100), row("Sort", 120, settings=["Open"]), row("Chat", 9, settings=["Open"])]
        search.done = {("person", r["call"], i, *[engine.OUTSIDE] * ("settings" in r)): SimpleNamespace(rows=[r, r]) for r in rows for i in (0, 1)}
        self.assertEqual(search.results(), 2 * [rows[0], rows[2], rows[3], rows[4]])
        one = lambda c, **a: {"c": c, "a": a, "n": 1}
        search = loops.Loops(Desk(), 4e6, 99, timed=False)
        for origin, (call, value, front) in enumerate((("Ask", 100, ()), ("Ask", 105, [engine.OUTSIDE]), ("Sort", 100, ()), ("Sort", 120, [engine.OUTSIDE]))):
            x = loops.Loop([one("Open", v=3)] * bool(front), [one(call)], ("person", call, 0, (origin, 0), *front), (value, value), {"setup": 0, "paid": [0] * 5, "loop": {"ins": [1]}})
            search.pool[x.key] = [x]
        self.assertEqual([(r["call"], r["per_byte"]) for r in search.unconfirmed()], [("Sort", 120), ("Ask", 100), ("Sort", 100)])
        ordinary, behind = (next(l[0] for k, l in search.pool.items() if k[1] == "Ask" and (engine.OUTSIDE in k) == apart) for apart in (False, True))
        ordinary.values, behind.values = (500, 500), (400, 400)
        with tempfile.TemporaryDirectory() as folder:
            search.out = Path(folder) / "out"
            for failed, want in ((set(), [500]), ({ordinary.id}, [400])):
                search.failed, search.sums["written"] = failed, 0
                self.assertEqual([r["per_byte"] for r in search.unconfirmed() if r["call"] == "Ask"], want)
                search.write()
                self.assertEqual([r["per_byte"] for r in json.loads(search.out.read_text()) if r["call"] == "Ask" and "settings" in r], [v for v in want if v == 400])

    def closed(self, kinds, failing=(), jobs=None):
        search, seen = loops.Loops(Desk(), 4e6, 99, timed=False), {"grow": [], "prove": [], "polish": [], "shake": []}
        one = lambda c, n=1, **a: {"c": c, "a": a, "n": n}
        for origin, (call, value, behind) in enumerate(kinds):
            x = loops.Loop([one("Open", v=3)] * behind, [one(call, origin + 1)], ("person", call, 0, (origin, 0), *[engine.OUTSIDE] * behind), (value, value), {"setup": 0, "paid": [0] * 5, "loop": {"ins": [1]}})
            x.checked = True
            search.pool[x.key] = [x]
        told = lambda x: (x.key[1], x.value, loops.reached(x.key))
        search.work, search.grow = lambda process: None, lambda x: seen["grow"].append(told(x))

        def proved(x, least):
            seen["prove"].append(told(x))
            return None if x.value in failing else [{"per_byte": x.value, "per_second": x.value, "lasts": None, "visits": 0}] * 2
        search.proved = proved
        search.polish = lambda key: seen["polish"].append((key[1], loops.reached(key)))
        search.shake = lambda key: seen["shake"].append((key[1], loops.reached(key)))
        search.tell("plan", 1, (0, 0), "none", (0, 0))
        search.todo = []
        search.search_on()
        return search, {k: list(dict.fromkeys(l)) for k, l in seen.items()}

    def test_ordinary_loops_come_first_in_the_closing_phases(self):
        kinds = [("Ask", 90, True), ("Chat", 100, False), ("Sort", 40, False), ("Sort", 41, True), ("Chat", 95, True)]
        search, seen = self.closed(kinds)
        self.assertEqual(seen["prove"][:3], [("Chat", 100, False), ("Sort", 40, False), ("Ask", 90, True)])
        self.assertEqual(set(seen["prove"]), {("Chat", 100, False), ("Sort", 40, False), ("Ask", 90, True)})
        for phase in ("grow", "polish", "shake"):
            self.assertEqual([t[-1] for t in seen[phase]], [False, False, True], phase)
        self.assertEqual([r["program"]["steps"] for r in search.open if "settings" in r], [])

    def test_a_loop_behind_such_a_call_gets_its_turn_if_the_ordinary_one_fails(self):
        _, seen = self.closed([("Chat", 100, False), ("Chat", 95, True), ("Sort", 40, False)], failing=(100,))
        self.assertEqual(seen["prove"], [("Chat", 100, False), ("Sort", 40, False), ("Chat", 95, True)])
        self.assertEqual(seen["polish"], [("Chat", True), ("Sort", False)])

    def test_loops_behind_such_calls_do_not_wait_where_they_are_far_better(self):
        _, seen = self.closed([("Chat", 100, False), ("Sort", 40, False), ("Ask", 9000, True), ("Ask", 30, False)])
        self.assertEqual(seen["prove"][0], ("Ask", 9000, True))

    def test_a_find_inside_such_a_call_is_no_start_for_a_loop(self):
        class Inside(Desk):
            def __init__(self):
                super().__init__()
                self.schema = Schema({**self.schema.raw, "component": "inside", "calls": [*self.schema.raw["calls"], {"name": "Inner", "trigger": ["person"], "args": [], "auto": True}]})

            def ask(self, program, cap, limit=1, exe="worker"):
                a = super().ask(program, cap, limit, exe)
                for p, b in zip((program, *program.get("tries", ())), (a, *a.get("tries", ()))) if a else ():
                    for i, z in enumerate(p["steps"]):
                        if z.get("c") == "Open" and i:
                            cost = 90000 if "Tune" in str(p["steps"][:i]) else 100
                            b["calls"]["Inner"] = {"max": cost, "max_step": i, "max_at": 0}
                            b["steps"][i]["ins"] = cost
                return a
        one = lambda c, **a: {"c": c, "a": a, "n": 1}
        desk = Inside()
        search, rows = self.searched(desk, [([one("Tune", v=5), one("Chat"), one("Open", v=3)], "Inner"), ([one("Chat")], "Chat")])
        self.assertIsNone(search.lighter(([one("Tune", v=5), one("Chat"), one("Open", v=3)], "Inner"), 0.1, True))
        self.assertIn("Chat", {r["call"] for r in [*rows, *search.open]})

    def test_a_loop_that_starts_again_is_looked_at_anew(self):
        one = lambda c, **a: {"c": c, "a": a, "n": 1}
        front = [one("Open", v=3)]
        for tail, kept in (("Chat", []), ("Ask", [0, 1])):
            search = loops.Loops(Desk(), 4e6, 99, timed=False)
            search.judge((0, 0), front, [[one("Ask", v=0)]])
            x = search.ranked()["person", "Ask", 0, engine.OUTSIDE][0]
            a, = search.run(front, [[one(tail, **({"v": 1} if tail == "Ask" else {}))]], 30)
            y = search.like(x, front, [one(tail, **({"v": 1} if tail == "Ask" else {}))], a)
            search.endless = lambda *_: [y]
            search.restarted(x, [(5, 0)])
            self.assertEqual([k[2] for k in search.done if engine.OUTSIDE in k], kept)
            self.assertEqual({k[1] for k in search.done}, {tail})

    def test_a_check_without_an_answer_says_nothing(self):
        one = lambda c, **a: {"c": c, "a": a, "n": 1}
        search = loops.Loops(Desk(), 4e6, 99, timed=False)
        run, steps_ = search.run, [one("Open", v=3), one("Chat")]
        search.run = lambda before, *a, **k: run(before, *a, **k) if before else [None]
        search.waiting, search.first = {json.dumps(steps_): []}, 1
        self.assertFalse(search.confirmed(steps_, 1))
        self.assertEqual(({k for k, l in search.pool.items() if l}, [*search.waiting]), (set(), [json.dumps(steps_)]))
        search.run = run
        self.assertTrue(search.confirmed(steps_, 1))
        self.assertEqual(([*search.waiting], {k[4:] for k in search.pool}), ([], {()}))

    def test_a_loop_that_is_refused_without_such_a_call_keeps_it(self):
        class Gate(Desk):
            def play(self, held, program):
                a = super().play(held, program)
                if "loop" in program:
                    a["loop"]["refused"] = [int(("Open", 0) not in held)] * len(a["loop"]["ins"])
                return a
        one = lambda c, **a: {"c": c, "a": a, "n": 1}
        for desk, own in ((Gate(), {0: ["Open"], 1: ["Open"]}), (Desk(), {})):
            search = loops.Loops(desk, 4e6, 99, timed=False)
            search.judge((0, 0), [one("Open", v=3)], [[one("Chat")]])
            for l in list(search.ranked().values()):
                search.keep(l[0])
            self.assertEqual({k[2]: x.rows[k[2]]["settings"] for k, x in search.done.items() if k[-1] == engine.OUTSIDE}, own)

    def test_a_call_of_the_operator_that_changes_nothing_goes(self):
        one = lambda c, **a: {"c": c, "a": a, "n": 1}
        search, rows = self.searched(Desk(), [([one("Open", v=3), one("Count"), one("Chat")], "Chat")])
        self.assertIn("Chat", {r["call"] for r in rows})
        self.assertNotIn("Chat", {r["call"] for r in [*rows, *search.open] if "settings" in r})
        before, tail = [one("Open", v=3)], [one("Chat")]
        search = loops.Loops(Desk(), 4e6, 99, timed=False)
        search.judge((0, 0), before, [tail])
        self.assertEqual({k: [y.before for y in l] for k, l in search.ranked().items()}, {("person", "Chat", i): [[]] for i in (0, 1)})
        x = loops.Loop(before, tail, ("person", "Chat", 0, (0, 0), engine.OUTSIDE), (300, 2e9), {"setup": 0, "paid": [0] * 5, "loop": {"ins": [3000]}})
        search.keep(x)
        self.assertEqual(search.done, {})
        search.pool.clear()
        search.keep(x)
        self.assertEqual({k: y.before for k, y in search.done.items()}, {("person", "Chat", i): [] for i in (0, 1)})
        self.assertEqual(search.unconfirmed(), [])

    def test_no_change_of_a_loop_moves_such_a_call_into_it_or_makes_more_of_them(self):
        one = lambda c, n=1, **a: {"c": c, "a": a, "n": n}
        search = loops.Loops(Desk(), 4e6, 99, timed=False)
        before, tail = [{"n": 2, "s": [one("Open", v=3), one("Chat")]}], [one("Ask")]
        search.judge((0, 0), before, [tail])
        x = search.ranked()["person", "Ask", 0, engine.OUTSIDE][0]
        r, judged = random.Random(1), []
        search.run = lambda before, tails, *a, **k: judged.extend((before, t) for t in tails) or [None] * len(tails)
        for _ in range(400):
            if got := search.change(r, x.before, x.tail):
                search.judge((0, 0), got[0], [got[1]], x)
        search.tried(x, [("count", 2)], 8)
        self.assertGreater(len(judged), 100)
        self.assertFalse([t for _, t in judged if steps.outside(search.s, t)])
        self.assertLessEqual(max(steps.times_called(b, search.s.outside) for b, _ in judged), 2)
        for front, tails in search.seeds(x.before, tail[0], {"n": 3, "s": [*tail, one("Open", v=1)]}):
            self.assertEqual(front, x.before)
            self.assertFalse([t for t in tails if steps.outside(search.s, t)])

    def test_loops_behind_such_calls_are_remembered_apart(self):
        desk, one = Desk(), lambda c, **a: {"c": c, "a": a, "n": 1}
        plain, behind, inside = loops.looped([], [one("Ask")], 30), loops.looped([one("Open", v=1)], [one("Ask")], 30), loops.looped([], [one("Open", v=1), one("Ask")], 30)
        finds = [{"program": {"steps": [one("Open", v=1), one("Ask")]}, "costs": {"Ask": 9}}, {"program": {"steps": [one("Ask"), one("Open", v=1)]}, "costs": {"Open": 9}}]
        self.assertEqual(loops.remembered(desk.schema, [*finds, *({"program": p, "costs": {"loop": 1}} for p in (plain, behind, inside))], [], []), ([(finds[0]["program"]["steps"], "Ask")], [plain, behind]))
        line = lambda what, cost, program, **more: {"what": what, "list": "per_byte", "who": "person", "call": "Ask", "cost": cost, "per_byte": cost, "program": program, **more}
        known = [line("loop", 5000, behind, settings=["Open"]), line("open", 40, plain), line("loop", 30, plain), line("open", 5100, behind, settings=["Open"])]
        self.assertEqual(loops.ahead_of_all(known, [plain, behind]), [plain])
        other = loops.looped([], [one("Sort")], 30)
        known = [line("loop", 3000, other, call="Sort"), line("open", 30000, loops.looped([], [one("Sort"), one("Sort")], 30), call="Sort"), line("open", 1200, behind, settings=["Open"])]
        self.assertEqual(loops.ahead_of_all(known, [d["program"] for d in known]), [known[1]["program"], behind])
        with tempfile.TemporaryDirectory() as folder:
            memory = loops.take.Memory(folder, "desk")
            memory.change(lambda lines: lines.append({**line("loop", 30, plain), "n": 1}))
            gains = memory.add([line("loop", 5000, behind, settings=["Open"])])
            self.assertEqual([(before, now) for before, now, _ in loops.take.better_loops(gains)], [(0, 5000)])
            self.assertEqual(memory.add([line("loop", 20, plain)]), [])
            self.assertEqual([(d["cost"], d.get("settings")) for d in memory.lines()], [(30, None), (5000, ["Open"])])

    def test_such_calls_stay_in_front_when_a_loop_is_carried_over_or_starts_again(self):
        one = lambda c, **a: {"c": c, "a": a, "n": 1}
        number = [{"name": "v", "kind": "int", "lo": 0, "hi": 100}]
        inner = Schema({"component": "inner", "limits": {}, "meters": [], "calls": [{"name": n, "trigger": [t], "args": a} for n, t, a in (("Ring", "person", number), ("Open", "operator", number), ("Shut", "operator", []))]})
        search = loops.Loops(Desk(), 4e6, 99, timed=False)
        search.carry((0, 0), [one("Open", v=3), one("Shut")], [one("Ring")], inner)
        jobs = [search.journal.get(job[3]) for job in search.todo if job[2] == "known"]
        tried, desk = [], Desk()
        other = loops.Loops(desk, 4e6, 99, timed=False)
        other.run = lambda before, tails, *a, **k: tried.extend(tails) or [None] * len(tails)
        other.carry((0, 0), [], [one("Open", v=3), one("Ring", v=1)], inner)
        self.assertTrue(tried)
        self.assertFalse([t for t in tried if steps.outside(other.s, t)])
        self.assertTrue([tail for before, tail in jobs if [z["c"] for z in before] == ["Open"] and [z["c"] for z in tail] == ["Ask"]])
        self.assertFalse([before for before, _ in jobs if "Shut" in str(before)])
        self.assertFalse([tail for _, tail in jobs if steps.outside(search.s, tail)])
        search.judge((0, 0), [one("Open", v=3), one("Chat")], [[one("Ask")]])
        x, wound = search.ranked()["person", "Ask", 0, engine.OUTSIDE][0], []
        search.back = lambda x, pace, ways, life=None: wound.extend(ways) or []
        search.endless(x, 5, 0)
        search.least(x, 0, [])
        self.assertTrue(any(refill for _, refill, _ in wound))
        self.assertFalse([w for w in wound if steps.outside(search.s, [*w[0], *w[1]])])

    def test_where_there_are_no_such_calls_their_rules_are_never_asked(self):
        one = lambda c: {"c": c, "a": {}, "n": 1}
        desk = Desk(ordinary=True)
        with mock.patch.object(loops, "without", side_effect=AssertionError), mock.patch.object(loops.Loops, "plainly", side_effect=AssertionError):
            with mock.patch.object(loops.Loops, "inside", lambda self, steps: steps):
                _, rows = self.searched(desk, [([one("Chat"), one("Ask")], "Ask")], 20)
        self.assertTrue(rows)
        self.assertFalse([r for r in rows if "settings" in r or "setup_settings" in r])

    def grouped(self, names, one):
        schema = Schema({"component": "grouped", "meters": [], "limits": {}, "prices": [], "calls": [{"name": n, "trigger": ["person"], "args": [], **({"finish": True} if n == "Eval" else {})} for n in (*names, "Eval")]})

        def answer(q):
            before, out = [], []
            for s in q["steps"]:
                ins = skipped = calls = 0
                for z in s.get("s", [s]) * s.get("n", 1):
                    cost = one(before, z["c"])
                    before.append(z["c"])
                    ins, skipped, calls = ins + (cost or 0), skipped + (cost is None), calls + 1
                out.append({"ins": ins, "sent": calls, "calls": calls, "skipped": skipped, "meters": {}})
            return {"ok": True, "steps": out}
        e = SimpleNamespace(schema=schema, budget=engine.UNLIMITED_BUDGET, jobs=1, spent=0, until=None, log=lambda *_: None, map=lambda f, xs, each=1: [f(x) for x in xs], ask=lambda q, cap: {"ok": True, "tries": [answer(t) for t in q["tries"]]})
        budget = engine.Budget(e)
        return parts.Parts(e, budget, loops.wake.Waker(e, budget))

    def test_a_call_that_needs_two_others_in_front_becomes_a_start(self):
        p = self.grouped(["First", "Second", "Dear", "Other"], lambda before, c: 10 if c != "Dear" else 9000 if {"First", "Second"} <= {*before} else None)
        self.assertIn({"First", "Second"}, [{z["c"] for z in setup} for setup, x in p.further(random.Random(1)) if x["c"] == "Dear"])

    def test_a_start_that_is_cheap_without_a_call_in_front_is_tried_with_it(self):
        costs, found = {"Eval": 10, "Dear": 1, "Wake": 1, "Rest": 1}, []
        p = self.grouped(["Dear", "Wake", "Rest", "A", "B", "C", "D"], lambda before, c: 9000 if c == "Dear" and before[-2:] == ["Rest", "Wake"] else costs.get(c, 100))
        with mock.patch.object(parts.Parts, "climbed", lambda *_: []):
            p.groups(1e9, float("inf"), lambda _, forms: found.extend(forms), 1)
        self.assertIn({"Dear", "Wake", "Rest"}, [{z["c"] for z in form[-1]["s"]} for form in found])

    def test_a_long_front_is_made_shorter_in_few_steps(self):
        self.assertEqual(parts.fewer(4), [1, 2, 3, 4])
        self.assertEqual(parts.fewer(8), [1, 2, 3, 4, 6, 8])
        self.assertEqual(parts.fewer(1000)[-1], 1000)
        self.assertLess(len(parts.fewer(1 << 20)), 45)

    def test_groups_that_find_nothing_leave_an_empty_result(self):
        import types
        sc = Schema({"component": "none", "meters": [], "limits": {}, "prices": [], "calls": [{"name": "Work", "trigger": ["person"], "args": []}]})
        j = Journal()
        self.addCleanup(j.file.close)
        e = types.SimpleNamespace(schema=sc, budget=engine.UNLIMITED_BUDGET, jobs=1, spent=0, until=None, budget_ctl=None, journal=j, sums={"written": 0}, log=lambda *_: None)
        with tempfile.TemporaryDirectory() as d:
            out = Path(d) / "found.json"
            self.assertEqual(loops.Loops(e, 1e8, 300.0, out, 1, timed=False).groups(), [])
            self.assertEqual(json.loads(out.read_text()), [])

    def test_calls_that_bring_a_level_back_are_put_together(self):
        sc = Schema({"component": "pile", "limits": {}, "meters": [{"name": "height", "max": 4}], "calls": [
            *({"name": n, "trigger": ["person"], "args": []} for n in ("Push", "Copy", "CopyThree", "Eat", "Idle")), {"name": "End", "trigger": ["person"], "finish": True, "args": []}]})
        calls = {"Push": (1, 1, 50), "Copy": (1, 1, 10), "CopyThree": (3, 1, 3), "Eat": (-1, 1000, 1), "Idle": (0, 1, 1), "End": (0, 1, 1)}

        def play(z, height):
            ins = sent = 0
            for i in range(1, z.get("n", 1) + 1):
                before = height
                for c in z["s"] if "s" in z else [{"c": z["c"]}]:
                    if "s" in c or c.get("n", 1) > 1:
                        height, more, size = play(c, height)
                    else:
                        by, more, size = calls[c["c"]]
                        height = height + by if height >= (c["c"] not in ("Push", "End")) and height + by <= 4 else math.nan
                    ins, sent = ins + more, sent + size
                if height == before or math.isnan(height):
                    return height, ins / i * z.get("n", 1), sent / i * z.get("n", 1)
            return height, ins, sent

        class Pile:
            schema, jobs, spent, until, budget_ctl, log, map = sc, 1, 0, None, None, lambda self, line: None, lambda self, f, items, each=1: [f(x) for x in items]

            def ask(self, program, cap):
                self.spent += len(program["tries"])
                return {"ok": True, "odd": 0, "tries": [self.run(t["steps"]) for t in program["tries"]]}

            def run(self, steps):
                height, out = 0, []
                for z in steps:
                    height, ins, sent = play(z, height)
                    out.append({"calls": 1, "skipped": 0, "ins": ins, "sent": sent, "meters": {"height": height}, **({"refused": 1} if math.isnan(height) else {})})
                return {"ok": True, "odd": 0, "spent": 1, "calls": {}, "steps": out}

        def best(way):
            e, emitted = Pile(), []
            budget = engine.Budget(e, max_ins=6000)
            p = parts.Parts(e, budget, wake.Waker(e, budget))
            way(p, lambda path, forms: emitted.extend(forms))
            budget.max_ins = None
            return max(v for v, _ in p.values(emitted))
        with mock.patch.object(parts, "MOST_PAIRS", 400):
            self.assertLess(best(lambda p, found: p.groups(1e9, 9, found)), 200)
            self.assertGreater(best(lambda p, found: p.balancing(found)), 400)

    def test_groups_allocates_real_climb_window_and_preserves_best_first_judge_order(self):
        import types
        sc = Schema({"component": "grp", "meters": [], "limits": {}, "prices": [], "calls": [
            {"name": "Push", "trigger": ["person"], "args": []},
            {"name": "Work", "trigger": ["person"], "args": []},
            {"name": "Eval", "trigger": ["person"], "finish": True, "args": []},
        ]})
        now = [0.0]
        j = Journal()
        self.addCleanup(j.file.close)
        e = types.SimpleNamespace(schema=sc, budget=engine.UNLIMITED_BUDGET, jobs=1, spent=0, until=None, budget_ctl=None, journal=j, log=lambda *_: None, map=lambda f, xs, each=1: [f(x) for x in xs])
        l = loops.Loops(e, 1e8, 300.0, None, 1, timed=False)
        l.start = 0.0
        l.budget = engine.Budget(e, deadline=300.0, clock=lambda: now[0], phases=(*loops.TIMED_WORK, "groups", "wake", "search", "prove", "restart", "polish", "shake", "measure"))

        seen_windows, judged = {}, []
        setup = {"c": "Push", "a": {}, "n": 1}
        base_form = [{"c": "Work", "a": {}, "n": 1}]
        climbed_form = [{"c": "Work", "a": {}, "n": 2}]

        def fake_starts(self_p, r):
            seen_windows["around_rem"] = self_p.budget.remaining_s()
            now[0] = 105.0
            return [([setup], base_form[0])]

        def fake_possible(self_p, front, forms):
            return []

        def fake_growth(self_p, progs, repeats):
            return [(1000.0, 500.0), *[(0, 0)] * (len(progs) - 1)]

        def fake_lasting(self_p, front, form):
            seen_windows["climb_rem"] = self_p.budget.remaining_s()
            return (500.0, 16)

        def fake_climbed(self_p, live, climb_s=None):
            seen_windows["in_climbed_rem"] = self_p.budget.remaining_s()
            live[0][1][:] = [(900.0, 32, climbed_form), *live[0][1]]
            path = [(500.0, 16, base_form), (900.0, 32, climbed_form)]
            live.clear()
            now[0] = 150.0
            return [(path, [setup])]

        def fake_grown(self_p, make, most, n=parts.MIDDLE_REPEATS):
            seen_windows.setdefault("grown_rem", self_p.budget.remaining_s())
            now[0] = min(184.8, now[0] + 17.4)
            return make(n * 2)

        def fake_judge(origin, before, tails, **kw):
            seen_windows.setdefault("judge_rem", l.budget.remaining_s())
            judged.append(tails[0])

        l.judge = fake_judge
        l.search_on = lambda: []
        with mock.patch.object(parts.Parts, "starts", fake_starts), \
             mock.patch.object(parts.Parts, "possible", fake_possible), \
             mock.patch.object(parts.Parts, "growth", fake_growth), \
             mock.patch.object(parts.Parts, "lasting", fake_lasting), \
             mock.patch.object(parts.Parts, "climbed", fake_climbed), \
             mock.patch.object(parts.Parts, "grown", fake_grown):
            l.groups()

        self.assertAlmostEqual(seen_windows["around_rem"], 105.0, places=1)
        self.assertAlmostEqual(seen_windows["climb_rem"], 45.0, places=1)
        self.assertAlmostEqual(seen_windows["in_climbed_rem"], 45.0, places=1)
        self.assertGreater(seen_windows["grown_rem"], 30.0)
        self.assertGreater(seen_windows["judge_rem"], 20.0)
        self.assertEqual(len(judged), 3)
        self.assertEqual(judged[0][1], {"n": 64, "s": climbed_form})
        self.assertEqual(judged[1][1], {"n": 32, "s": base_form})
        self.assertEqual(judged[2][1], {"n": 16, "s": base_form})


if __name__ == "__main__":
    unittest.main()
