import contextlib
import io
import itertools
import json
import math
import random
import sys
import tempfile
import types
import unittest
import unittest.mock
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / "search"))

import engine
import heap
import loops
import measure
import rounds
import take

THING = {"name": "thing", "kind": "id", "of": "thing", "lo": 0, "hi": 9999}
RAW = {"component": "c", "sent": {"name": "bytes", "speed": 10**7}, "prices": [], "triggers": {"person": 0}, "waits": [60], "limits": {}, "meters": [{"name": "time", "max": None}, {"name": "things", "max": 1000}, {"name": "rare", "max": 50}],
       "calls": [{"name": "Add", "trigger": ["person"], "args": [THING]}, {"name": "Make", "trigger": ["build"], "args": [THING]}]}


def program(name, n=8):
    return {"steps": [{"c": "Add", "a": {"thing": {"b": name, "k": [1], "r": n}}, "n": n}], "loop": {"from": 0, "to": 0, "rounds": 30}}


def row(name, rise=500, n=8, **more):
    return {"list": "per_byte", "who": "person", "call": "Add", "per_byte": 50, "per_second": 1, "ins": 1000, "bytes": 20, "pass_s": 0, "share": {}, "heap_rise": rise, "heap_rise_rounds": 60, "program": program(name, n)} | more


class Worker:
    jobs, budget, not_run, spent, runs = 1, 1, 0, 0, 0

    def __init__(self, folder, made, stop=None, things=lambda size: lambda r: 0, rare=lambda r: 0):
        self.things, self.rare, self.sums = things, rare, engine.Shared({"heap": 3e8, "unread": 0})
        self.schema, self.folder, self.made, self.stop, self.asked, self.lines, self.journal = engine.Schema(RAW), Path(folder), made, stop, [], [], engine.Journal()

    def ask(self, p, cap, limit=1, exe="worker"):
        size = p["steps"][-1]["n"] * (len(p["steps"][-1].get("s", ())) and 8 or 1)
        self.asked.append((exe, p["loop"]["rounds"], size))
        assert p["max_heap"] == 3e8
        self.spent += 100
        made = self.made(size)
        if made is None:
            return None
        n = self.stop or p["loop"]["rounds"]
        made = {k: [f(r) for r in range(n)] for k, f in zip(("component", "returned", "outside"), made)}
        return {"ok": True, "stopped": bool(self.stop), "spent": 100, "loop": {"ins": [1] * n, "held": [sum(x) for x in zip(*made.values())], "meters": [[r, min(1000, self.things(size)(r)), self.rare(r * size // 8)] for r in range(n)], **({"made": made} if made else {})}}

    def map(self, f, items, each=1):
        return [f(x) for x in items]

    def log(self, line):
        self.lines.append(line)


flat = lambda r: 7
by = lambda each: lambda r: each * r


def looked(worker, rows, before=(), seconds=99, out=None):
    with unittest.mock.patch.object(loops, "time", types.SimpleNamespace(time=lambda: 1e6)):
        search = loops.Loops(worker, 1e9, seconds, out, timed=False)
        search.start -= loops.SHAKE_END * seconds
        search.results, search.confirmed_before = lambda: rows, list(before)
        search.ended()
    return search


class HeapTest(unittest.TestCase):
    def test_only_a_level_that_keeps_rising_grows(self):
        def own(f, n=300):
            x = heap.look({"made": {"component": [f(r) for r in range(n)], "outside": [0] * n}}, n, engine.Schema(RAW))
            return heap.verdict(x), x["heap_own"]
        self.assertEqual(own(by(400)), ("grows", 400))
        self.assertEqual([own(f) for f in (flat, lambda r: 1000 * (r % 50), lambda r: 900 * min(r, 140), lambda r: 10**6 - r)], 4 * [("ended", 0)])
        self.assertEqual(own(lambda r: 900 * min(r, 200))[0], "overdue")
        self.assertEqual(own(lambda r: 900 * min(r, 200) + 200 * r), ("slowing", 200))
        self.assertEqual(own(lambda r: 65536 * (r // 32)), ("grows", 2048))
        self.assertEqual(heap.look({"held": [1, 2, 3]}, 3, engine.Schema(RAW)), {"heap_rounds": 3})

    def looks(self, made, seconds=99, ins=1000, **k):
        e, x = Worker(".", made, **k), row(1, ins=ins)
        looked(e, [x], seconds=seconds)
        return e, x, heap.loops_told([x], "bytes")[1:]

    def test_a_loop_grows_only_by_what_the_component_made_over_enough_rounds_at_two_sizes(self):
        e, x, told = self.looks(lambda size: (by(60 * size), flat, by(5)))
        self.assertEqual([x.get(k) for k in ("heap_own", "heap_outside", "heap_rounds", "heap_second", "heap_long", "heap_done")], [480, 5, 300, 1200, 3000, 1])
        self.assertEqual(told, ["  Add                          grows by 480 bytes a round that the component made, for 20 bytes, seen for 300, 1,200 and 3,000 rounds; 0 marked as the adapter's, 5 made outside the measured calls"])
        full = lambda at: lambda size: (lambda r: 600 * min(size / 8 * r, at), flat, flat)
        for at, text in ((700, "stops at 701 rounds"), (1700, "stops at 1,701 rounds")):
            e, x, told = self.looks(full(at))
            self.assertEqual(heap.verdict(x), "ended")
            self.assertIn(text + ", before that 600 bytes a round", told[0])
            self.assertIn(", for 20 bytes, seen for 300", told[0])
        e, x, told = self.looks(lambda size: (lambda r: 600 * min(size / 8 * r, 1000) + 90 * size / 8 * r, flat, flat))
        self.assertIn("leaves less than 100 bytes a round in a longer look, before that 690 bytes a round", told[0])
        e, x, told = self.looks(lambda size: (flat, by(70), by(900)))
        self.assertIn("stays: 0 bytes a round that the component made and 900 made outside the measured calls, for 20 bytes", told[0])
        e, x, told = self.looks(lambda size: (by(600), flat, flat), stop=91)
        self.assertEqual((x["heap_rounds"], x["heap_done"], heap.surely(x)), (90, 1, False))
        self.assertIn("grows so far by 600", told[0])
        self.assertIn("seen for 90 rounds;", told[0])
        for made, text in ((lambda size: (), "doesn't say who"), (lambda size: None, "could not run again")):
            e, x, told = self.looks(made)
            self.assertEqual((x.get("heap_own"), x["heap_done"]), (None, 1))
            self.assertIn(text, told[0])

    def test_a_structure_that_doubles_grows_from_jump_to_jump(self):
        doubles = lambda begin, most=math.inf: lambda size: (lambda r: 1024 * 2 ** math.ceil(math.log2(min(most, begin + size / 8 * (r + 1)))), flat, flat)
        for begin in (1, 50, 400, 3880):
            e, x, told = self.looks(doubles(begin))
            self.assertTrue(heap.surely(x), begin)
            self.assertAlmostEqual(x["heap_own"], 1024, delta=5)
            self.assertIn("in jumps, the last one of", told[0])
        self.assertEqual([n for _, n, _ in e.asked], [300, 30000, 7500])
        self.assertIn("in jumps, the last one of 33,554,432 bytes in round 28,892, the next due by round ", told[0])
        e, x, told = self.looks(doubles(3880), seconds=0.015)
        self.assertEqual((heap.verdict(x), [n for _, n, _ in e.asked]), ("open", [300]))
        self.assertIn("undecided: one jump of 4,194,304 bytes that the component made, in round 217, and nothing since, seen for 300 rounds, not longer for lack of time: it is full, or a structure that doubles and then leaves at most 50,534 bytes a round", told[0])
        self.assertNotIn("stops", str(told))
        for begin, most in ((1, 200), (1, 700), (100, 300)):
            e, x, told = self.looks(doubles(begin, most))
            self.assertEqual(heap.verdict(x), "ended", (begin, most))

    def test_a_list_that_doubles_up_to_a_limit_is_not_called_growing_once_a_jump_is_overdue(self):
        full = lambda most: lambda size: (lambda r: 1024 * 2 ** math.ceil(math.log2(min(most, size // 8 * (r + 1)))), flat, flat)
        for most in range(20, 4090, 110):
            e, x, told = self.looks(full(most))
            self.assertIn(heap.verdict(x), ("ended", "overdue"), most)
        e, x, told = self.looks(full(3000))
        self.assertEqual([n for _, n, _ in e.asked], [300, 300, 4312])
        self.assertIn("undecided: no jump since round 2,049, one was due by round 4,302, seen for 300, 1,200 and 4,312 rounds; until then 1,024 bytes a round that the component made", told[0])
        e, x, told = self.looks(full(6000))
        self.assertIn("grows by 1,024 bytes a round that the component made, for 20 bytes, seen for 300, 1,200 and 4,312 rounds, in jumps, the last one of 4,194,304 bytes in round 4,097, the next due by round 8,603", told[0])
        self.assertEqual(heap.course([1000 * min(r, 280) for r in range(300)])["steady"]["is"], "overdue")

    def test_a_later_look_without_any_rise_is_told_too(self):
        for later in (flat, lambda r: 10**6 - r):
            e, x, told = self.looks(lambda size: (by(1000) if size == 8 else later, flat, flat))
            self.assertEqual(len(told), 1)
        x = row(1, heap_own=0.0, heap_rounds=300, heap_second=1200, heap_until=1000.0, heap_done=1)
        self.assertIn("leaves less than 100 bytes a round in a longer look, before that 1,000 bytes a round", heap.loops_told([x], "bytes")[1])
        self.assertIn("can't be told: KeyError", heap.told(lambda: heap.loops_told([{"heap_rise": 500, "program": {"steps": []}, "heap_rounds": 300, "heap_own": 900}], "bytes"))[0])

    def test_steady_growth_shows_beside_large_pieces_at_the_start(self):
        e, x, told = self.looks(lambda size: (lambda r: 10**6 * min(size // 8 * r, 9) + 480 * size // 8 * r, flat, flat))
        self.assertTrue(heap.surely(x))
        self.assertIn("grows by 480 bytes a round", told[0])
        both = lambda size: (lambda r: 2**20 * 2 ** math.ceil(math.log2(size // 8 * (r + 1) / 100 + 1)) + 700 * size // 8 * r, flat, flat)
        e, x, told = self.looks(both)
        self.assertTrue(heap.surely(x))
        self.assertAlmostEqual(x["heap_steady"], 700, delta=2)
        self.assertIn(" steadily, the rest in jumps), seen for", told[0])

    def test_a_look_is_as_long_as_the_run_that_confirmed_the_loop(self):
        e, x = Worker(".", lambda size: (lambda r: 50000 * min(size // 8 * r, 500), flat, flat)), row(1, heap_rise_rounds=2735, heap_rise_last=501, heap_rise_end=0)
        looked(e, [x])
        self.assertEqual(([n for _, n, _ in e.asked], heap.verdict(x)), ([2735], "ended"))
        e, x = Worker(".", lambda size: (by(50000), flat, flat)), row(1, ins=10**7, heap_rise_rounds=2735, heap_rise_last=501, heap_rise_end=0)
        looked(e, [x])
        self.assertTrue(20 < x["heap_rounds"] < 2735)
        self.assertIn("but in the 2,735 rounds that confirmed the loop the heap did not go on rising, nearly all of it was there by round 501", heap.loops_told([x], "bytes")[1])

    def test_what_jumps_grows_only_after_the_long_run(self):
        doubles = lambda size: (lambda r: 1024 * 2 ** math.ceil(math.log2(size // 8 * (r + 1))), flat, flat)
        e, x, told = self.looks(doubles)
        self.assertTrue(heap.surely(x))
        for ins, seen in ((15 * 10**5, "300 and 1,200 rounds, not longer for lack of time"), (10**6, "rounds, not longer for lack of time")):
            e, x, told = self.looks(doubles, ins=ins)
            self.assertEqual((heap.surely(x), heap.verdict(x), x["heap_lacks_time"]), (False, "grows", 1))
            self.assertIn("grows so far by 1,024 bytes", told[0])
            self.assertIn(seen, told[0])
        self.assertTrue(2400 <= x["heap_long"] < 3000)
        again = {**x, "what": "loop"}
        for seconds, asked in ((99, 0), (999, 1)):
            e = Worker(".", doubles)
            looked(e, [], [{**again}], seconds=seconds)
            self.assertEqual(sum(n > 1000 for _, n, _ in e.asked), asked)
        early = {"heap_own": 13107.0, "heap_rounds": 78, "heap_jump": 524288, "heap_jump_round": 41, "heap_due": 90}
        self.assertEqual([heap.verdict(row(1, **early, **more)) for more in ({}, {"heap_steady": 500.0}, {"heap_rise_rounds": 1000, "heap_rise_end": 13000.0})], ["early", "grows", "grows"])
        self.assertIn("undecided: 13,107 bytes a round that the component made, for 20 bytes, in jumps, the last one of 524,288 bytes in round 41, the next due by round 90, and seen for only 78 rounds", heap.loops_told([row(1, **early)], "bytes")[1])

    def test_a_level_at_its_greatest_value_is_not_filling(self):
        e, x, told = self.looks(lambda size: (by(600 * size / 8), flat, flat), things=lambda size: lambda r: 4 * size / 8 * r, seconds=0.015)
        self.assertIn("undecided: things got to its greatest value of 1,000 only at the end of 300 rounds, until then 600 bytes a round", told[0])
        e, x, told = self.looks(lambda size: (by(600 * size / 8), flat, flat), things=lambda size: lambda r: 4 * size / 8 * r)
        self.assertEqual((heap.surely(x), x["heap_still"]), (True, "things"))

    def test_bytes_a_round_at_a_quarter_of_the_size_count_by_what_was_sent(self):
        self.assertEqual([heap.real_size({"sent": [4, 4]}, 20, 1 / 4), heap.real_size({"sent": [80]}, 20, 4), heap.real_size({}, 20, 1 / 4), heap.real_size({"sent": [0]}, 20, 1 / 4)], [0.2, 4, 0.25, 0.25])
        x = heap.look({"made": {"component": [208 * r for r in range(300)]}}, 300, engine.Schema(RAW), 0.2)
        self.assertEqual((x["heap_own"], heap.rounds_seen(x)), (1040, 300))

    def test_steady_growth_after_a_large_set_up_gets_the_long_run(self):
        e, x, told = self.looks(lambda size: (lambda r: 545632 * min(size // 8 * r, 2) + 480 * size // 8 * r, flat, flat))
        self.assertEqual((heap.surely(x), x["heap_own"], [n for _, n, _ in e.asked]), (True, 480, [300, 300, 3000]))

    def test_a_pause_like_an_earlier_one_is_no_end(self):
        bursts = lambda turn: lambda r: 10000 * (r // turn * 302 + min(r % turn, 302))
        state = lambda f, n=3000: {k: x["is"] for k, x in heap.course([f(r) for r in range(n)]).items()}
        self.assertEqual(state(bursts(1008)), {"steady": "overdue"})
        self.assertEqual(state(lambda r: 10000 * min(r, 2318)), {"steady": "ended"})
        self.assertEqual(state(lambda r: 10000 * min(r, 700)), {"jumps": "ended"})
        e, x, told = self.looks(lambda size: (lambda r: bursts(1008)(size // 8 * r), flat, flat))
        self.assertFalse(any("stops" in line for line in told))

    def test_a_store_that_random_keys_fill_is_not_called_growing(self):
        for keys in (1200, 2500, 4000):
            chance, seen, filled = random.Random(keys), set(), [0]
            for _ in range(20000):
                seen.add(chance.randrange(keys))
                filled.append(len(seen))
            e, x, told = self.looks(lambda size: (lambda r: 1000 * filled[size // 8 * r], flat, flat))
            self.assertIn(heap.verdict(x), ("slowing", "ended"), keys)
        self.assertIn("undecided: left ", told[0])
        chance = random.Random(1)
        for _ in range(20):
            left = [*itertools.accumulate(chance.randrange(2000) for _ in range(3000))]
            self.assertEqual(heap.course(left)["steady"]["slower"], 0)

    def test_a_leak_by_the_round_is_no_smaller_at_another_size(self):
        e, x, told = self.looks(lambda size: (by(203), flat, flat))
        self.assertEqual((heap.surely(x), x["heap_own"], x["heap_by_round"]), (True, 203, 1))
        self.assertIn("grows by 203 bytes a round that the component made, by the round, not by the call, for 20 bytes, seen for 300 and 3,000 rounds", told[0])
        at_a_quarter = lambda f: heap.after({"heap_own": 200.0}, heap.look({"made": {"component": [f(r) for r in range(300)]}}, 300, engine.Schema(RAW), 1 / 4), 1 / 4)
        self.assertEqual((at_a_quarter(by(203)), at_a_quarter(by(110))["heap_other"], at_a_quarter(by(5))), ({"heap_other": 1, "heap_by_round": 1}, 1, {**at_a_quarter(by(5))}))
        e, x, told = self.looks(lambda size: (by(25 * size), flat, flat))
        self.assertEqual((heap.surely(x), x["heap_own"], "heap_by_round" in x), (True, 200, False))

    def test_what_grows_at_one_size_only_gets_the_long_run_too(self):
        e, x, told = self.looks(lambda size: (by(600), flat, flat) if size == 8 else None)
        self.assertEqual((heap.verdict(x), heap.surely(x), x["heap_long"]), ("grows", False, 3000))
        self.assertIn("grows so far by 600 bytes a round that the component made, for 20 bytes, seen for 300 and 3,000 rounds;", told[0])

    def test_a_high_start_covers_no_leak(self):
        start = lambda leak: lambda size: (lambda r: 51980000 - 430000 * (size // 8 * r > 3) - 2000000 * (size // 8 * r < 3) + leak * size // 8 * r, flat, flat)
        e, x, told = self.looks(start(640))
        self.assertEqual((heap.surely(x), round(x["heap_own"])), (True, 640))
        for leak in (0, -300):
            self.assertIn(heap.verdict(self.looks(start(leak))[1]), ("ended", "overdue"))
        held = [start(640)(8)[0](r) for r in range(240)]
        self.assertEqual(heap.confirmed({}, {"held": held}, 240, engine.Schema(RAW), 0)["heap_rise_end"], 640)
        self.assertGreater(heap.confirmed({}, {"held": [5 * 10**7, *(4 * 10**7 + 640 * r for r in range(239))]}, 240, engine.Schema(RAW), 0)["heap_rise"], 600)

    def test_a_list_whose_next_jump_is_due_after_the_confirming_run_says_when(self):
        doubles = lambda r: 1024 * 2 ** math.ceil(math.log2(r + 1))
        looks = loops.looks(240)
        seen = heap.confirmed({}, {"held": [doubles(r) for r in looks], "looks": looks}, 240, engine.Schema(RAW), 0)
        self.assertGreater(seen["heap_rise_due"], 240)
        x = row(1, heap_own=1024.0, heap_steady=1024.0, heap_rounds=40, **{**seen, "heap_rise_end": 0})
        self.assertIn(f"rounds that confirmed the loop the heap rose in jumps, the next due by round {seen['heap_rise_due']}", heap.loops_told([x], "bytes")[1])

    def test_curves_with_known_truth_are_named_rightly(self):
        def said(f, confirm, chance):
            held = [f(r + 1) for r in range(confirm)]
            e, x = Worker(".", lambda size: (lambda r: f(size // 8 * (r + 1)), flat, flat)), row(1, **heap.confirmed({}, {"held": held}, confirm, engine.Schema(RAW), 0))
            looked(e, [x])
            return heap.verdict(x) if "heap_rounds" in x else "not looked at"

        def doubles(begin, most=math.inf):
            return lambda r: 1024 * 2 ** math.ceil(math.log2(max(1, min(most, begin + r))))
        for seed in range(150):
            chance = random.Random(seed)
            size = lambda low, high: low * (high / low) ** chance.random()
            each, until, begin, wait, turn = size(300, 1e5), int(size(10, 1200)), int(size(1, 1e4)), size(2, 900), int(size(3, 700))
            by_chance = [chance.randrange(int(each * 20)) for _ in range(997)]
            leaks = [lambda r: int(each * r), doubles(begin), lambda r: doubles(begin)(r) + int(each * r), lambda r: int(each * wait) * int(r / wait + 0.4), lambda r: int(30 * each * min(r, until) + each * r), lambda r: int(each * r) + by_chance[r % 997]]
            bounded = [lambda r: int(each * min(r, until)), doubles(0, until), lambda r: by_chance[r % 997], lambda r: int(each * (r % turn)), lambda r: int(each * 1000), lambda r: int(1e6 * (r >= until))]
            i, confirm = seed % 6, chance.choice((60, 240, 1000))
            self.assertIn(said(leaks[i], confirm, chance), ("grows", "open"), (seed, i))
            self.assertNotIn(said(bounded[i], confirm, chance), ("grows", "rises"), (seed, i))

    def test_a_shorter_look_says_no_growth_where_the_confirming_run_saw_none(self):
        schema = engine.Schema(RAW)
        seen = lambda f, n=240, **l: heap.confirmed({}, {"held": [f(r) for r in l.get("looks", range(n))], **l}, n, schema, 0)
        few = lambda r: 20000 * min(r, 60)
        self.assertEqual([seen(few)[k] for k in ("heap_rise_last", "heap_rise_end")], [61, 0])
        looks = [*range(0, 240, 15), *range(230, 240)]
        self.assertEqual([seen(f, looks=looks)["heap_rise_end"] >= 100 for f in (few, by(500), lambda r: 5000 * r + 10**4 * (r % 30))], [False, True, True])
        chance = [seen(lambda r, k=k: random.Random(1000 * k + r).randrange(10**6))["heap_rise_end"] >= 100 for k in range(100)]
        self.assertLess(sum(chance), 4)
        x = row(1, heap_rise_rounds=832, heap_rise_last=832, heap_rise_end=480.0, heap_own=475874.0, heap_rounds=38)
        self.assertEqual(heap.verdict(x), "short")
        self.assertIn("but at the end of the 832 rounds that confirmed the loop the heap rose by only 480 a round", heap.loops_told([x], "bytes")[1])
        for f, word in ((few, "short"), (by(20000), "grows")):
            e, x = Worker(".", lambda size: (lambda r: f(size // 8 * r), flat, flat)), row(1, ins=10**8, **seen(f))
            looked(e, [x])
            self.assertLess(x["heap_rounds"], 40)
            self.assertEqual(heap.verdict(x), word)
            told = heap.loops_told([x], "bytes")[1]
            self.assertEqual("grows" in told, word == "grows")
            self.assertEqual("but in the 240 rounds that confirmed the loop the heap did not go on rising, nearly all of it was there by round 61" in told, word == "short")

    def test_rare_pieces_are_counted_from_one_to_the_next(self):
        e, x, told = self.looks(lambda size: (lambda r: 10**6 * ((size // 8 * r + 149) // 250), flat, flat))
        self.assertTrue(heap.surely(x))
        self.assertAlmostEqual(x["heap_own"], 4000, delta=150)
        e, x, told = self.looks(lambda size: (lambda r: 10**6 * (r > 2), flat, flat))
        self.assertEqual((heap.verdict(x), [n for _, n, _ in e.asked], "stops" in str(told)), ("ended", [300, 11005], False))

    def test_a_loop_whose_front_needs_more_heap_than_a_job_has_waits_for_one_with_more(self):
        class Front(Worker):
            def ask(self, p, cap, limit=1, exe="worker"):
                if p["max_heap"] >= 5e8:
                    return super().ask(p, cap, limit, exe)
                self.asked.append(p["max_heap"])
                return {"ok": True, "stopped": True, "heap_limit": True, "spent": 100, "loop": {"ins": [], "held": [], "meters": [], "made": {"component": [], "returned": [], "outside": []}}}

        def job(x, most):
            e = Front(".", lambda size: (by(600 * size / 8), flat, flat))
            e.sums["heap"] = most
            looked(e, [], [x])
            return e.asked, e.sums["unread"], e.lines
        for risen in (600, 0):
            x = row(1, heap_rise=risen)
            asked, unread, lines = job(x, 3e8)
            self.assertEqual((asked, unread, x["heap_short_of"], "heap_done" in x, "heap_rounds" in x), ([3e8], 0, 3e8, False, False))
            self.assertIn("1 of these loops need more heap for what stands in front of them, or for one round, than the 300,000,000 bytes of this job", lines)
            self.assertIn("  1 loop not looked at, or not for longer: what stands in front of them, or one round, needs more heap than a job had, at most 300,000,000 bytes", heap.loops_told([x], "bytes"))
            self.assertNotIn("not looked at yet", str(heap.loops_told([x], "bytes")))
            self.assertEqual(job(x, 3.2e8)[0], [])
            self.assertEqual(job(x, 4e8)[0], [4e8])
            with unittest.mock.patch.object(Worker, "ask", lambda self, p, *a, **k: self.asked.append(p["loop"]["rounds"]) or {"ok": True, "spent": 100, "loop": {"ins": [1] * p["loop"]["rounds"], "made": {"component": [600 * p["steps"][-1]["n"] / 8 * r for r in range(p["loop"]["rounds"])]}}}):
                self.assertIn(job(x, 6e8)[0][0], (300, 30000))
            self.assertEqual((x["heap_short_of"], heap.verdict(x)), (0, "grows"))

    def test_a_loop_whose_front_costs_more_than_a_look_may_waits_for_one_that_may_cost_more(self):
        class Front(Worker):
            needs, why = 1e9, {}

            def ask(self, p, cap, limit=1, exe="worker"):
                if cap >= self.needs:
                    return super().ask(p, cap, limit, exe)
                self.asked.append(cap)
                return {"ok": True, "stopped": True, "spent": 50 if self.why else cap + 100, **self.why, "loop": {"ins": [], "held": [], "meters": [], "made": {"component": [], "returned": [], "outside": []}}}

        def job(x, seconds, **why):
            e = Front(".", lambda size: (by(600 * size / 8), flat, flat))
            e.why = why
            looked(e, [], [x], seconds=seconds)
            return e.asked, e.sums["unread"], e.lines
        for risen in (600, 0):
            x = row(1, heap_rise=risen)
            (cap,), unread, lines = job(x, 10)
            self.assertEqual((unread, x["heap_short_of_ins"], "heap_done" in x, "heap_rounds" in x, "heap_lacks_time" in x), (0, cap, False, False, False))
            self.assertIn("1 of these loops need more instructions for what stands in front of them, or for one round, than a look had here", lines)
            self.assertIn("1 confirmed loops whose heap rose: 0 ran again to see who made what stays, 0 had no turn" if risen else "0 confirmed loops whose heap rose", lines[0])
            self.assertIn(f"  1 loop not looked at, or not for longer: what stands in front of them, or one round, needs more instructions than a look had, at most {cap:,}", heap.loops_told([x], "bytes"))
            self.assertNotIn("not looked at yet", str(heap.loops_told([x], "bytes")))
            self.assertEqual([job(x, seconds)[0] for seconds in (5, 10, 10.9)], [[], [], []])
            self.assertGreater(job(x, 12)[0][0], 1.1 * cap)
            self.assertIn(job(x, 99)[0][0][1], (300, 30000))
            self.assertEqual((x["heap_short_of_ins"], heap.verdict(x)), (0, "grows"))
        x = row(1, heap_rise=600)
        self.assertEqual((len(job(x, 10, full=True)[0]), heap.unseen(x), heap.short(x)), (1, True, {}))

    def test_what_still_rises_beside_something_that_was_filled_is_named(self):
        ramp = lambda size: (lambda r: 20000 * min(size / 8 * r, 150) + 528 * size / 8 * r, flat, flat)
        e, x, told = self.looks(ramp)
        self.assertEqual((heap.surely(x), x["heap_own"], [n for _, n, _ in e.asked]), (True, 528, [300, 3000, 750]))
        e, x, told = self.looks(lambda size: (lambda r: 20000 * min(size / 8 * r, 200) + 528 * size / 8 * r, flat, flat), seconds=0.015)
        self.assertEqual(heap.verdict(x), "slowing")
        self.assertIn("Add                          undecided: left 14,128 bytes a round at first and still leaves 528 bytes a round that the component made", told[0])

    def test_the_confirming_run_counts_as_a_whole(self):
        schema, looks = engine.Schema(RAW), [0, 30, 60, 90]
        rose = lambda held, **l: heap.confirmed({}, {"held": held, **l}, 100, schema, 0).get("heap_rise")
        self.assertEqual(rose([10, 90010, 90010, 90010], looks=looks), 1000)
        self.assertEqual(rose([10] * 100), 0)
        self.assertEqual(rose([5000] + [10] * 99), 0)

    def test_what_cannot_be_read_is_left_out_and_said_once(self):
        e, said = Worker(".", lambda size: ()), io.StringIO()
        found = lambda a, l: heap.listened(e, lambda: heap.confirmed(a, l, 30, e.schema, 0), {})
        with contextlib.redirect_stderr(said):
            self.assertEqual([found({}, {"held": x}) for x in (None, [1, 2], "x" * 30, [None] * 30, 7)], 5 * [{}])
        self.assertEqual(said.getvalue().count("can't be read"), 1)
        self.assertEqual(found({"calls": {"Add": {"top_peak": None}, "Drop": {"top_peak": "9", "top_step": 1}, "Look": {"top_peak": 7, "top_step": None, "top_at": None}}}, {}), {"heap_peak": 7, "heap_peak_of": "Look", "heap_peak_rounds": 30})
        for made in ({"component": [1] * 7}, {"component": None}, {"outside": [0] * 300}, 5):
            e, x = Worker(".", lambda size: ()), row(1)
            e.ask = lambda p, cap, limit=1, exe="worker": {"ok": True, "spent": 1, "loop": {"ins": [1] * p["loop"]["rounds"], "made": made}}
            said = io.StringIO()
            with contextlib.redirect_stderr(said):
                looked(e, [x])
            self.assertEqual((x["heap_done"], heap.verdict(x), said.getvalue().count("can't be read")), (1, "unknown", 1))
        e = Worker(".", lambda size: ())
        a = {"ok": True, "calls": {"Add": {"max": 5, **{"max_" + k: 0 for k in measure.COST_KINDS}, "top_peak": [], "top_step": {}}}, "steps": []}
        e.ask, e.renew = lambda *_, **__: a, lambda *_: None
        self.assertEqual([m.get("peaks") for m in measure.measured(e, [("Add", {"steps": []}, 9)], 1)], [None])
        plain = {**RAW, "sent": {"name": "work", "speed": 1}}
        line = {**{k: v for k, v in row(1, heap_own=500.0, heap_open=0, heap_rounds=300, heap_done=1).items() if k not in ("per_byte", "bytes")}, "what": "loop", "per_work": 50, "work": 20, "heap_peak": 5, "heap_peak_of": "Add", "heap_peak_rounds": 9}
        self.assertEqual(engine.Schema(plain).one, "work")
        told = str(rounds.heap_overview([("one", [line])]))
        self.assertIn("for 20 work, seen for 300 rounds", told)
        self.assertIn("within 9 rounds of 20 work and 0 before them, 180 in all", told)

    def test_the_phase_takes_no_more_time_than_the_measurements_may(self):
        for seconds in (100, 1000):
            e, seen = Worker(".", lambda size: (by(600), flat, flat)), []
            search = loops.Loops(e, 1e9, seconds, timed=False)
            search.start -= seconds / 2
            search.results = lambda: [row(1)]
            e.map = lambda f, items, each=1: seen.append(search.budget.remaining_s()) or [None for _ in items]
            search.ended()
            self.assertAlmostEqual(seen[0], (1 / loops.SHAKE_END - 1) * seconds / 2, 1)

    def test_a_level_with_a_limit_that_still_rises_is_no_growth_until_it_stands_still(self):
        things = lambda size: by(size / 8)
        full = lambda size: lambda r: 600 * min(1000, size / 8 * r)
        e, x, told = self.looks(lambda size: (full(size), flat, by(3)), things=things)
        self.assertEqual(([n for _, n, _ in e.asked], heap.verdict(x), x["heap_filling"]), ([300, 3000], "ended", ""))
        self.assertEqual(told, ["  Add                          stops at 1,001 rounds, before that 600 bytes a round that the component made, for 20 bytes, seen for 300 and 3,000 rounds"])
        leak = lambda size: (lambda r: full(size)(r) + 150 * size / 8 * r, flat, flat)
        e, x, told = self.looks(leak, things=things)
        self.assertEqual((e.asked, x["heap_own"], heap.surely(x)), ([("worker_full", 300, 8), ("worker_full", 3000, 8), ("worker_full", 750, 32)], 150, True))
        self.assertIn("grows by 150 bytes a round that the component made, for 20 bytes, seen for 300 and 3,000 rounds, at the end with things standing still", told[0])
        slow = lambda size: by(size / 8 / 4)
        e, x, told = self.looks(lambda size: (lambda r: 600 * min(1000, slow(size)(r)), flat, by(3)), things=slow)
        self.assertEqual(([n for _, n, _ in e.asked], heap.verdict(x)), ([300, 8403], "ended"))
        e, x, told = self.looks(lambda size: (by(600 * size / 8), flat, by(3)), things=things, seconds=0.015)
        self.assertEqual(([n for _, n, _ in e.asked], heap.verdict(x), "heap_long" in x), ([300], "filling", False))
        self.assertEqual(told, ["  Add                          still filling things, at 299 of 1,000 after 300 rounds, full after about 1,001 at this pace: 600 bytes a round that the component made, for 20 bytes; 0 marked as the adapter's, 3 made outside the measured calls"])

    def test_a_level_that_hardly_rises_or_is_never_reached_hides_no_growth(self):
        e, x, told = self.looks(lambda size: (by(600 * size / 8), flat, flat), rare=lambda r: min(50, r // 100))
        self.assertEqual(([n for _, n, _ in e.asked], heap.verdict(x), x["heap_still"]), ([300, 10710, 2678], "grows", "rare"))
        e, x, told = self.looks(lambda size: (by(600 * size / 8), flat, flat), rare=lambda r: r // 100, seconds=0.015)
        self.assertIn("still filling rare, at 2 of 50 after 300 rounds", told[0])
        found = lambda own, rare, n=300: heap.look({"made": {"component": [own(r) for r in range(n)]}, "meters": [[0, 0, rare(r)] for r in range(n)]}, n, engine.Schema(RAW))
        self.assertEqual(heap.verdict(found(lambda r: 90000 * (r // 90), lambda r: r // 90)), "filling")
        with unittest.mock.patch.dict(RAW, {"meters": [{"name": "time", "max": None}, {"name": "things", "max": 1000}, {"name": "rare", "max": 10**9}]}):
            e, x, told = self.looks(lambda size: (by(600 * size / 8), flat, flat), rare=lambda r: r)
        self.assertEqual((heap.verdict(x), [n for _, n, _ in e.asked]), ("rises", [300, 300, 3000]))
        self.assertEqual(told, ["  Add                          rises with rare by 600 bytes a round that the component made, for 20 bytes, seen for 300, 1,200 and 3,000 rounds; rare, at 2,999 of 1,000,000,000 after 3,000 rounds, full only after about 1,000,000,001 rounds; 0 marked as the adapter's, 0 made outside the measured calls"])
        other = row(2, heap_own=700.0, heap_rounds=300, heap_done=1)
        self.assertEqual([t.split()[1] for t in heap.loops_told([x, other], "bytes")[1:]], ["grows", "rises"])
        line = {**x, "what": "loop"}
        self.assertIn("one Add                      rises with rare", rounds.heap_overview([("one", [line])])[1])

    def test_four_rounds_become_one(self):
        tail = program(3, 2)["steps"]
        four, = [{"n": 4, "s": loops.rounds_in_one(tail, 4)}]
        number = lambda v, idx, turn: v["b"] + sum(k * i for k, i in zip(v["k"], idx)) + v["r"] * turn
        apart = [number(tail[0]["a"]["thing"], (i,), turn) for turn in range(8) for i in range(2)]
        self.assertEqual([number(four["s"][0]["a"]["thing"], (j, i), turn) for turn in range(2) for j in range(4) for i in range(2)], apart)

    def test_what_had_no_turn_is_marked_and_comes_first(self):
        grows = lambda size: (by(600), flat, flat)
        with tempfile.TemporaryDirectory() as d:
            out = Path(d) / "out.json"
            rows = [row(1), row(2, rise=0, ins=10**15), row(3, ins=10**15)]
            e = Worker(d, grows)
            looked(e, rows, out=out)
            self.assertEqual(e.asked, [("worker_full", 300, 8), ("worker_full", 300, 32), ("worker_full", 3000, 8)])
            self.assertEqual([("heap_done" in r, heap.unseen(r)) for r in rows], [(True, False), (False, False), (False, True)])
            told = str(heap.loops_told(rows, "bytes"))
            self.assertIn("1 loop not looked at yet, whether the component keeps something isn't known", told)
            self.assertIn("1 loop whose heap did not rise, but that were run for at most 60 rounds", told)
            self.assertIn("2 confirmed loops whose heap rose: 1 ran again to see who made what stays, 1 had no turn or not all of it and come first next time; 1 of 1 that grow or aren't decided ran for 3,000 rounds or more, and so did 0 of 1 whose heap did not rise; spent 300", e.lines[-1])
            late = {**row(4, ins=9000), "what": "loop"}
            e = Worker(d, grows)
            search = looked(e, [row(5), rows[0]], [late, {**rows[0], "what": "loop"}], out=out)
            self.assertEqual((len(e.asked), [r["program"] for r in search.looked_at]), (6, [late["program"]]))
            self.assertEqual({k: x["heap_done"] for k, x in json.loads(Path(f"{out}.heap").read_text())["found"].items()}, {json.dumps(program(n)["steps"]): 1 for n in (4, 5)})
            half = row(6, heap_own=600, heap_rounds=300, heap_one=1)
            self.assertIn("grows so far", str(heap.loops_told([half], "bytes")))
            e = Worker(d, grows)
            looked(e, [half])
            self.assertEqual((e.asked, half["heap_other"]), ([("worker_full", 300, 32), ("worker_full", 3000, 8)], 1))
            e, short = Worker(d, grows), {k: v for k, v in half.items() if k != "heap_long"}
            looked(e, [], [{**short, "what": "loop"}])
            self.assertEqual(e.asked, [("worker_full", 3000, 8)])
            e = Worker(d, grows)
            looked(e, [half], [{**half, "what": "loop"}])
            self.assertEqual(e.asked, [])


    def test_a_loop_too_expensive_for_all_rounds_runs_as_many_as_fit(self):
        grows = lambda size: (by(size * 1000), flat, flat)
        e, x, told = self.looks(grows, ins=10**8)
        (_, n, _), = e.asked
        self.assertTrue(5 < n < 40)
        self.assertEqual((x["heap_rounds"], "heap_done" in x, heap.surely(x)), (n, False, False))
        self.assertIn(f"grows so far by 8,000 bytes a round that the component made, for 20 bytes, seen for {n} rounds;", told[0])
        known = {**x, "what": "loop"}
        for seconds, asked in ((99, 0), (150, 0), (300, 1)):
            e = Worker(".", grows)
            looked(e, [], [{**known}], seconds=seconds)
            self.assertEqual(len(e.asked), asked, seconds)
        looked(e := Worker(".", grows), [], [{**known}], seconds=99999)
        self.assertEqual([n for _, n, _ in e.asked], [300, 300, 3000])
        e, x, told = self.looks(grows, ins=10**10)
        self.assertEqual((e.asked, "heap_rounds" in x), ([], False))
        self.assertIn("1 loop not looked at yet", told[0])
        e, x, told = self.looks(lambda size: (flat, flat, flat), ins=10**8)
        self.assertIn("kept less than 100 bytes a round in these, which decides nothing", told[0])

    def test_the_largest_growth_for_its_price_is_looked_at_first(self):
        e, seen = Worker(".", lambda size: (by(600), flat, flat)), []
        one = e.ask
        e.ask = lambda p, *a, **k: seen.append(p["steps"][0]["a"]["thing"]["b"] if "a" in p["steps"][0] else None) or one(p, *a, **k)
        looked(e, [row(1, rise=200, ins=100), row(2, rise=10**7, ins=10**6), row(3, rise=10**9, ins=10**8), row(4, rise=300, ins=10**5)])
        self.assertEqual([n for n in dict.fromkeys(seen) if n], [3, 2, 1, 4])

    def test_a_worker_without_these_fields_is_asked_nothing_more(self):
        e, plain = Worker(".", lambda size: ()), {k: v for k, v in row(1).items() if not k.startswith("heap")}
        looked(e, [plain])
        self.assertEqual((e.asked, e.lines, heap.loops_told([plain], "bytes"), heap.peaks_told([], "bytes")), ([], [], [], []))
        found = lambda a, l, rounds, since: heap.confirmed(a, l, rounds, e.schema, since)
        self.assertEqual(found({"calls": {"Add": {"max": 9}}}, {"ins": [1]}, 1, 0), {})
        a = {"calls": {"Add": {"top_peak": 50, "top_step": 0}, "Make": {"top_peak": 900, "top_step": 3}}}
        self.assertEqual(found(a, {"ins": [1] * 30, "held": [10 * r for r in range(30)]}, 30, 0), {"heap_rise": 10, "heap_rise_rounds": 30, "heap_rise_last": 30, "heap_rise_end": 0, "heap_rise_due": 0, "heap_peak": 50, "heap_peak_of": "Add", "heap_peak_rounds": 30})
        self.assertNotIn("heap_peak", found(a, {"ins": [1]}, 1, 2))

    def test_a_loop_whose_heap_did_not_rise_runs_longer_if_there_is_time(self):
        doubles = lambda begin: lambda size: (lambda r: 1024 * 2 ** math.ceil(math.log2(begin + size / 8 * (r + 1))), flat, flat)
        for begin in (300, 4097, 8200, 10000):
            e, x = Worker(".", doubles(begin)), row(1, rise=0)
            looked(e, [x])
            self.assertEqual(([n for _, n, _ in e.asked], heap.surely(x), round(x["heap_own"])), ([30000, 7500], True, 1024))
            self.assertIn("grows by 1,024 bytes", heap.loops_told([x], "bytes")[1])
            looked(e, [x])
            self.assertEqual(len(e.asked), 2)
        e, x = Worker(".", lambda size: (flat, flat, flat)), row(1, rise=0)
        looked(e, [x])
        self.assertEqual((len(e.asked), heap.loops_told([x], "bytes")), (1, []))

    def test_the_largest_peak_of_each_call_has_a_list_of_its_own(self):
        high = lambda name, **calls: {"peaks": {"program": {"steps": [name]}, "sent": 40, "calls": {n: {"bytes": v, "step": 1, "at": 2, "ins": 9} for n, v in calls.items()}}}
        rows = [high("a", Add=5, Drop=70), None, high("b", Add=3000), {"time_s": 1}]
        found = heap.highest(rows)
        self.assertEqual([(p["call"], p["bytes"], p["program"]["steps"]) for p in found], [("Add", 3000, ["b"]), ("Drop", 70, ["a"])])
        self.assertEqual(rows, [{}, None, {}, {"time_s": 1}])
        self.assertIn("3,000 bytes with 9 instructions, the call 3 of step 1, in a program of 40 bytes", heap.peaks_told(found, "bytes")[1])
        lines = take.lines_of_result({"results": [{"target": t, "claim": 9, "program": {"steps": [p]}} for t, p in (("call:Add", "a"), ("step:Add", "b"), ("call:Drop", "b"))], "peaks": found}, "x")
        self.assertEqual([[*d.get("peaks", ())] for d in lines], [["Drop"], ["Add"], []])
        a = engine.after_setting({"calls": {"Add": {"max_step": 3, "top_step": 4, "own_step": 2}}}, [{"c": "Tune", "a": {}}])
        self.assertEqual(a["calls"]["Add"], {"max_step": 2, "top_step": 3, "own_step": 1})

    def test_the_memory_keeps_the_fields_until_the_worker_changes(self):
        with tempfile.TemporaryDirectory() as d:
            m = take.Memory(d, "c")
            m.worker("one")
            m.add(take.lines_of_loops([row(1), row(2, call="Drop")], "loops 1"))
            steps = json.dumps(program(1)["steps"])
            c = rounds.Component.__new__(rounds.Component)
            c.memory = m
            c.call = lambda *_, out: Path(f"{out}.json.heap").write_text(json.dumps({"seconds": 3.5, "found": {steps: {"heap_own": 600, "heap_rounds": 300, "heap_done": 1}}})) and []
            c.loops((1, 9), str(Path(d) / "job"))
            self.assertEqual(c.listened, 3.5)
            known = lambda: {json.dumps(x["program"]["steps"]): x for x in m.of("loop")}
            self.assertEqual({k == steps: x.get("heap_done") for k, x in known().items()}, {True: 1, False: None})
            m.worker("two")
            self.assertEqual([k for x in m.lines() for k in x if k in heap.COLUMNS], [])
            m.worker("two")
            m.add(take.lines_of_loops([row(1)], "loops 2"))
            self.assertTrue(heap.unseen(known()[steps]))

    def test_the_overview_has_the_largest_peaks_and_the_growing_loops_of_all_components(self):
        sure = {"heap_rounds": 300, "heap_one": 1, "heap_other": 1, "heap_second": 1200, "heap_done": 1}
        loop = lambda name, **more: {"what": "loop", **row(name, **more)}
        lines = [loop(1, heap_own=600.0, heap_peak=5000, heap_peak_of="Add", heap_peak_rounds=9, **sure), loop(2), {"what": "find", "target": "call:Add", "peaks": {"Add": {"bytes": 9000, "step": 0, "at": 1, "ins": 7, "sent": 30}}}]
        told = rounds.heap_overview([("first", lines), ("second", [loop(n, heap_own=100.0 * n, **sure) for n in range(7, 18)]), ("third", [{"what": "find"}])])
        self.assertIn("first Add                              9,000 bytes with 7 instructions, the call 2 of step 0, in a program of 30 bytes", told[1])
        self.assertEqual(([x.split("by ")[1].split(" ")[0] for x in told[3:13]], told[13:]), (["1,700", "1,600", "1,500", "1,400", "1,300", "1,200", "1,100", "1,000", "900", "800"], ["  2 more", "  1 loop not looked at yet"]))
        self.assertIn("seen for 300 and 1,200 rounds", told[3])
        fills = loop(1, heap_own=500.0, heap_rounds=300, heap_done=1, heap_filling="things", heap_meter=250, heap_meter_max=1000, heap_meter_pace=0.5, heap_meter_rounds=300)
        self.assertEqual([x[:36].strip() for x in rounds.heap_overview([("one", [fills])])], ["loops that leave more on the heap wh", "one Add                      still"])
        self.assertEqual(rounds.heap_overview([("old", [{k: v for k, v in loop(1).items() if not k.startswith("heap")}])]), [])

    def test_the_fields_do_not_count_for_the_length_of_a_line(self):
        long = {"steps": [{"c": "Add", "a": {"l": [1] * 6600}}]}
        d = {"what": "find", "target": "call:Add", "cost": 1e6, "program": long, "from": "x"}
        size = len(json.dumps(d))
        self.assertLess(size, take.LONGEST_LINE)
        for more in ({}, {"peaks": {f"Add{i}": {"bytes": 10**9} for i in range(99)}}):
            with tempfile.TemporaryDirectory() as folder, unittest.mock.patch.object(take, "LONGEST_LINE", size + 1), unittest.mock.patch.object(take, "LONG_LINES", 1):
                m = take.Memory(folder, "c")
                self.assertEqual(len(m.add([{**d, **more}])), 1)

    def test_loops_print_both_lists_after_the_others(self):
        shown = io.StringIO()
        full = row(1, heap_own=600.0, heap_steady=600.0, heap_outside=5, heap_rounds=300, heap_one=1, heap_other=1, heap_done=1, heap_peak=4096, heap_peak_of="Add", heap_peak_rounds=240, wait_s=0, lasts=None, setup_bytes=0)
        with contextlib.redirect_stdout(shown):
            loops.print_loops([full], engine.Schema(RAW), [row(2, heap_own=900.0, heap_rounds=300, heap_one=1)])
        text = shown.getvalue()
        order = [text.index(x) for x in ("most work per second", "most heap at once in one call", "within 240 rounds of 20 bytes and 0 before them, 4,800 in all", "what loops leave on the heap", "grows so far by 900", "grows by 600")]
        self.assertEqual(order, sorted(order))

    def test_of_two_levels_that_rise_the_one_within_reach_is_waited_for_first(self):
        schema = types.SimpleNamespace(raw={"meters": [{"name": "things", "max": 5000}, {"name": "bytes", "max": 75_000_000}]})
        full = lambda i: min(i, 5000)
        answer = lambda rounds: {"made": {"component": [500 * full(i) for i in range(rounds)], "returned": [0] * rounds, "outside": [0] * rounds}, "sent": [100] * rounds,
                                 "meters": [[full(i), 500 * full(i)] for i in range(rounds)]}
        first = heap.look(answer(300), 300, schema)
        self.assertEqual((heap.verdict(first), first["heap_filling"]), ("filling", "things"))
        rounds = heap.wanted_rounds(first)[0]
        self.assertGreater(rounds, 2 * 5000)
        self.assertEqual(heap.verdict(heap.look(answer(rounds), rounds, schema)), "ended")


class RateTest(unittest.TestCase):
    def test_early_jumps_are_no_part_of_the_rate_of_later_ones_of_that_size(self):
        left = [540000 * min(r, 95) + 300 * r + 262000 * ((r >= 2048) + (r >= 2049)) for r in range(1, 2154)]
        found = heap.look({"made": {"component": left, "returned": [0] * len(left), "outside": [0] * len(left)}, "meters": []}, len(left), types.SimpleNamespace(raw={"meters": []}))
        self.assertLess(found["heap_own"], 1000)
        self.assertGreaterEqual(found["heap_own"], 300)


if __name__ == "__main__":
    unittest.main()
