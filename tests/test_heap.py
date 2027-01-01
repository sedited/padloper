import contextlib
import io
import json
import sys
import tempfile
import unittest
import unittest.mock
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / "search"))

import engine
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
    return {"list": "per_byte", "who": "person", "call": "Add", "per_byte": 50, "per_second": 1, "ins": 1000, "bytes": 20, "pass_s": 0, "share": {}, "heap_rise": rise, "heap_rise_rounds": 60, "program": program(name, n), **more}


class Worker:
    jobs, budget, not_run, spent, runs = 1, 1, 0, 0, 0

    def __init__(self, folder, made, stop=None, things=lambda size: lambda r: 0, rare=lambda r: 0):
        self.things, self.rare, self.sums = things, rare, {"heap": 3e8}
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
        return {"ok": True, "stopped": bool(self.stop), "spent": 100, "loop": {"ins": [1] * n, "held": [sum(x) for x in zip(*made.values())], "meters": [[r, min(1000, self.things(size)(r)), self.rare(r)] for r in range(n)], **({"made": made} if made else {})}}

    def map(self, f, items, each=1):
        return [f(x) for x in items]

    def log(self, line):
        self.lines.append(line)


flat = lambda r: 7
by = lambda each: lambda r: each * r


def looked(worker, rows, before=(), seconds=99, out=None):
    search = loops.Loops(worker, 1e9, seconds, out, timed=False)
    search.results, search.confirmed_before = lambda: rows, list(before)
    search.ended()
    return search


class HeapTest(unittest.TestCase):
    def test_only_a_level_that_keeps_rising_grows(self):
        grown = lambda f, n=300, **more: measure.growth({"made": {"component": [f(r) for r in range(n)], "outside": [0] * n}, **more}, n, engine.Schema(RAW))["heap_own"]
        self.assertEqual(grown(by(400)), 400)
        self.assertEqual([grown(f) for f in (flat, lambda r: 1000 * (r % 50), lambda r: 900 * min(r, 150), lambda r: 10**6 - r)], [0, 0, 0, 0])
        self.assertEqual(grown(lambda r: 900 * min(r, 150) + 200 * r), 0)
        self.assertAlmostEqual(grown(lambda r: 4096 * (r // 32)), 4096 * 3 / 100, 1)
        self.assertEqual(measure.growth({"held": [1, 2, 3]}, 3, engine.Schema(RAW)), {"heap_rounds": 3})

    def test_a_loop_grows_only_by_what_the_component_made_over_enough_rounds_at_two_sizes(self):
        one = lambda made, **k: looked(Worker(".", made, **k), [r := row(1)]) and ({n: r.get(n) for n in ("heap_own", "heap_outside", "heap_rounds", "heap_sizes", "heap_done", "heap_long")}, measure.growth_told([r], "bytes"))
        found, told = one(lambda size: (by(60 * size), flat, by(5)))
        self.assertEqual(found, {"heap_own": 480, "heap_outside": 5, "heap_rounds": 300, "heap_sizes": 2, "heap_done": 1, "heap_long": 3000})
        self.assertIn("grows by 480 bytes a round that the component made, for 20 bytes, seen for 300, 1,200 and 3,000 rounds; 0 marked as the adapter's, 5 made outside the measured calls", told[1])
        full = lambda at: lambda size: (lambda r: 600 * min(size // 8 * r, at), flat, flat)
        found, told = one(full(700))
        self.assertEqual((found["heap_own"], "grows" in str(told)), (0, False))
        self.assertIn("stops at 700 rounds, before that 600 bytes a round", told[1])
        found, told = one(lambda size: (lambda r: 600 * min(size / 8 * r, 1000) + 90 * size / 8 * r, flat, flat))
        self.assertEqual((found["heap_own"], "grows" in str(told)), (0, False))
        self.assertIn("slows down to 90, before that 690 bytes a round", told[1])
        found, told = one(full(2000))
        self.assertEqual((found["heap_own"], found["heap_sizes"], found["heap_long"], "grows" in str(told)), (0, 2, 3000, False))
        self.assertIn("stops at 1,981 rounds, before that 600 bytes a round", told[1])
        found, told = one(lambda size: (lambda r: 900 * min(r, 150) + 200 * r, flat, flat))
        self.assertEqual((found["heap_own"], "grows" in str(told)), (0, False))
        self.assertIn("less than half as much at the end as at the beginning", told[1])
        found, told = one(lambda size: (by(600) if size == 8 else flat, flat, flat))
        self.assertEqual((found["heap_own"], found["heap_sizes"], "grows" in str(told)), (0, 2, False))
        found, told = one(lambda size: (flat, by(70), by(900)))
        self.assertEqual((found["heap_own"], found["heap_outside"], "grows" in str(told)), (0, 900, False))
        self.assertIn("stays: 0 bytes a round that the component made and 900 made outside the measured calls, for 20 bytes", told[1])
        found, told = one(lambda size: (by(600), flat, flat), stop=91)
        self.assertEqual((found["heap_rounds"], found["heap_done"]), (90, 1))
        self.assertIn("grows so far by 600", told[1])
        self.assertIn("seen for 90 rounds;", told[1])
        for made, text in ((lambda size: (), "doesn't say who"), (lambda size: None, "could not run again")):
            found, told = one(made)
            self.assertEqual((found["heap_own"], found["heap_done"], "grows" in str(told)), (None, 1, False))
            self.assertIn(text, told[1])

    def test_a_level_with_a_limit_that_still_rises_is_no_growth_until_it_stands_still(self):
        def one(made, seconds=99, ins=1000, **k):
            e, x = Worker(".", made, **k), row(1, ins=ins)
            looked(e, [x], seconds=seconds)
            return e, x, measure.growth_told([x], "bytes")[1:]
        things = lambda size: by(size / 8)
        full = lambda size: lambda r: 600 * min(1000, size / 8 * r)
        e, x, told = one(lambda size: (full(size), flat, by(3)), things=things)
        self.assertEqual(([n for _, n, _ in e.asked], measure.rises(x), x["heap_filling"]), ([300, 3000], False, ""))
        self.assertEqual(told, ["  Add                          stops at 991 rounds, before that 600 bytes a round that the component made, for 20 bytes"])
        leak = lambda size: (lambda r: full(size)(r) + 150 * size / 8 * r, flat, flat)
        e, x, told = one(leak, things=things)
        self.assertEqual((e.asked, x["heap_own"], measure.surely(x)), ([("worker_full", 300, 8), ("worker_full", 3000, 8), ("worker_full", 750, 32)], 150, True))
        self.assertIn("grows by 150 bytes a round that the component made, for 20 bytes, seen for 300 and 3,000 rounds, at the end with things standing still", told[0])
        slow = lambda size: by(size / 8 / 4)
        e, x, told = one(lambda size: (lambda r: 600 * min(1000, slow(size)(r)), flat, by(3)), things=slow)
        self.assertEqual([n for _, n, _ in e.asked], [300, 7202])
        self.assertFalse(measure.rises(x))
        e, x, told = one(lambda size: (by(600 * size / 8), flat, by(3)), things=things, seconds=1e-3, ins=1000)
        self.assertEqual(([n for _, n, _ in e.asked], measure.grows(x), measure.fills(x), "heap_long" in x), ([300], False, True, False))
        self.assertEqual(told, ["  Add                          still filling things, at 299 of 1,000 after 300 rounds, full after about 1,001 at this pace: 600 bytes a round that the component made, for 20 bytes; 0 marked as the adapter's, 3 made outside the measured calls"])

    def test_a_level_that_hardly_rises_hides_no_growth(self):
        e, x = Worker(".", lambda size: (by(600 * size / 8), flat, flat), rare=lambda r: r // 100), row(1)
        looked(e, [x])
        self.assertEqual((measure.surely(x), x["heap_beside"]), (True, "rare"))
        self.assertIn("rare, at 29 of 50 after 3,000 rounds, rises too, but in too few rounds to be the reason", measure.growth_told([x], "bytes")[1])
        found = measure.growth({"made": {"component": [600 * (r // 100) for r in range(300)]}, "meters": [[0, 0, r // 100] for r in range(300)]}, 300, engine.Schema(RAW))
        self.assertEqual(found.get("heap_filling"), None)
        found = measure.growth({"made": {"component": [60000 * (r // 90) for r in range(300)]}, "meters": [[0, 0, r // 90] for r in range(300)]}, 300, engine.Schema(RAW))
        self.assertEqual((found["heap_filling"], found["heap_meter"]), ("rare", 3))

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
            rows = [row(1), row(2, rise=0), row(3, ins=10**15)]
            e = Worker(d, grows)
            looked(e, rows, out=out)
            self.assertEqual(e.asked, [("worker_full", 300, 8), ("worker_full", 300, 32), ("worker_full", 3000, 8)])
            self.assertEqual([("heap_done" in r, measure.unseen(r)) for r in rows], [(True, False), (False, False), (False, True)])
            self.assertIn("1 loop not looked at yet, whether the component keeps something isn't known", str(measure.growth_told(rows, "bytes")))
            self.assertIn("2 confirmed loops whose heap still rose: 1 ran again to see who made what stays, 1 had no turn or not all of it and come first next time; 1 of 1 that grow or still fill something ran for 3,000 rounds or more; spent 300", e.lines[-1])
            late = {**row(4, ins=9000), "what": "loop"}
            e = Worker(d, grows)
            search = looked(e, [row(5), rows[0]], [late, {**rows[0], "what": "loop"}], out=out)
            self.assertEqual((len(e.asked), [r["program"] for r in search.looked_at]), (6, [late["program"]]))
            self.assertEqual({k: x["heap_done"] for k, x in json.loads(Path(f"{out}.heap").read_text()).items()}, {json.dumps(program(n)["steps"]): 1 for n in (4, 5)})
            half = row(6, heap_own=600, heap_rounds=300, heap_sizes=1)
            self.assertIn("grows so far", str(measure.growth_told([half], "bytes")))
            e = Worker(d, grows)
            looked(e, [half])
            self.assertEqual((e.asked, half["heap_sizes"]), ([("worker_full", 300, 32), ("worker_full", 3000, 8)], 2))
            e, short = Worker(d, grows), {k: v for k, v in half.items() if k != "heap_long"}
            looked(e, [], [{**short, "what": "loop"}])
            self.assertEqual(e.asked, [("worker_full", 3000, 8)])
            e = Worker(d, grows)
            looked(e, [half], [{**half, "what": "loop"}])
            self.assertEqual(e.asked, [])


    def test_a_worker_without_these_fields_is_asked_nothing_more(self):
        e, plain = Worker(".", lambda size: ()), {k: v for k, v in row(1).items() if not k.startswith("heap")}
        looked(e, [plain])
        self.assertEqual((e.asked, e.lines, measure.growth_told([plain], "bytes"), measure.peaks_told([], "bytes")), ([], [], [], []))
        found = loops.Loops(e, 1e9, 9, timed=False)
        self.assertEqual(found.heap({"calls": {"Add": {"max": 9}}}, {"ins": [1]}, 1, 0), {})
        a = {"calls": {"Add": {"top_peak": 50, "top_step": 0}, "Make": {"top_peak": 900, "top_step": 3}}}
        self.assertEqual(found.heap(a, {"ins": [1] * 30, "held": [10 * r for r in range(30)]}, 30, 0), {"heap_rise": 10, "heap_rise_rounds": 30, "heap_peak": 50, "heap_peak_of": "Add"})
        self.assertNotIn("heap_peak", found.heap(a, {"ins": [1]}, 1, 2))

    def test_the_largest_peak_of_each_call_has_a_list_of_its_own(self):
        high = lambda name, **calls: {"peaks": {"program": {"steps": [name]}, "sent": 40, "calls": {n: {"bytes": v, "step": 1, "at": 2, "ins": 9} for n, v in calls.items()}}}
        rows = [high("a", Add=5, Drop=70), None, high("b", Add=3000), {"time_s": 1}]
        found = measure.highest(rows)
        self.assertEqual([(p["call"], p["bytes"], p["program"]["steps"]) for p in found], [("Add", 3000, ["b"]), ("Drop", 70, ["a"])])
        self.assertEqual(rows, [{}, None, {}, {"time_s": 1}])
        self.assertIn("3,000 bytes with 9 instructions, the call 3 of step 1, in a program of 40 bytes", measure.peaks_told(found, "bytes")[1])
        lines = take.lines_of_result({"results": [{"target": t, "claim": 9, "program": {"steps": [p]}} for t, p in (("call:Add", "a"), ("step:Add", "b"), ("call:Drop", "b"))], "peaks": found}, "x")
        self.assertEqual([[*d.get("peaks", ())] for d in lines], [["Drop"], ["Add"], []])
        a = engine.after_setting({"calls": {"Add": {"max_step": 3, "top_step": 4}}}, [{"c": "Tune", "a": {}}])
        self.assertEqual(a["calls"]["Add"], {"max_step": 2, "top_step": 3})

    def test_the_memory_keeps_the_fields_until_the_worker_changes(self):
        with tempfile.TemporaryDirectory() as d:
            m = take.Memory(d, "c")
            m.worker("one")
            m.add(take.lines_of_loops([row(1), row(2, call="Drop")], "loops 1"))
            steps = json.dumps(program(1)["steps"])
            c = rounds.Component.__new__(rounds.Component)
            c.memory = m
            c.call = lambda *_, out: Path(f"{out}.json.heap").write_text(json.dumps({steps: {"heap_own": 600, "heap_rounds": 300, "heap_sizes": 2, "heap_done": 1}})) and []
            c.loops((1, 9), str(Path(d) / "job"))
            known = lambda: {json.dumps(x["program"]["steps"]): x for x in m.of("loop")}
            self.assertEqual({k == steps: x.get("heap_done") for k, x in known().items()}, {True: 1, False: None})
            m.worker("two")
            self.assertEqual([k for x in m.lines() for k in x if k in measure.HEAP_COLUMNS], [])
            m.worker("two")
            m.add(take.lines_of_loops([row(1)], "loops 2"))
            self.assertTrue(measure.unseen(known()[steps]))

    def test_the_overview_has_the_largest_peaks_and_the_growing_loops_of_all_components(self):
        sure = {"heap_rounds": 300, "heap_sizes": 2, "heap_second": 1200, "heap_done": 1}
        loop = lambda name, **more: {"what": "loop", **row(name, **more)}
        lines = [loop(1, heap_own=600.0, heap_peak=5000, heap_peak_of="Add", **sure), loop(2), {"what": "find", "target": "call:Add", "peaks": {"Add": {"bytes": 9000, "step": 0, "at": 1, "ins": 7, "sent": 30}}}]
        told = rounds.heap_overview([("first", lines), ("second", [loop(n, heap_own=100.0 * n, **sure) for n in range(7, 18)]), ("third", [{"what": "find"}])])
        self.assertIn("first Add                              9,000 bytes with 7 instructions, the call 2 of step 0, in a program of 30 bytes", told[1])
        self.assertEqual(([x.split("by ")[1].split(" ")[0] for x in told[3:13]], told[13:]), (["1,700", "1,600", "1,500", "1,400", "1,300", "1,200", "1,100", "1,000", "900", "800"], ["  2 more", "  1 loop not looked at yet"]))
        self.assertIn("seen for 300 and 1,200 rounds", told[3])
        fills = loop(1, heap_own=500.0, heap_rounds=300, heap_done=1, heap_filling="things", heap_meter=250, heap_meter_max=1000, heap_meter_pace=0.5, heap_meter_rounds=300)
        self.assertEqual([x[:36].strip() for x in rounds.heap_overview([("one", [fills])])], ["loops that fill something with a lim", "one Add                      still"])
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
        full = row(1, heap_own=600.0, heap_outside=5, heap_rounds=300, heap_sizes=2, heap_done=1, heap_peak=4096, heap_peak_of="Add", wait_s=0, lasts=None, setup_bytes=0)
        with contextlib.redirect_stdout(shown):
            loops.print_loops([full], engine.Schema(RAW), [row(2, heap_own=900.0, heap_rounds=300, heap_sizes=1)])
        text = shown.getvalue()
        order = [text.index(x) for x in ("most work per second", "most heap at once in one call", "in a round of 20 bytes", "what loops leave on the heap", "grows so far by 900", "grows by 600")]
        self.assertEqual(order, sorted(order))


if __name__ == "__main__":
    unittest.main()
