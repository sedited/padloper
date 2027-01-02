import contextlib
import io
import json
import subprocess
import sys
import tempfile
import time
import unittest
from pathlib import Path
from types import SimpleNamespace
from unittest import mock

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "search"))
import engine
import find as finder
import measure
import rounds
import take


def state(call, spent, **meters):
    return {"what": "state", "program": {"steps": [{"c": call, "a": {}, "n": spent}]}, "meters": meters, "spent": spent}


def find(cost, target="call:Add", what="find", a=""):
    return {"what": what, "target": target, "a": a, "operator": False, "cost": cost, "program": {"steps": [{"c": "Add", "a": {"x": cost}}]}}


class MemoryTest(unittest.TestCase):
    def setUp(self):
        self.folder = tempfile.TemporaryDirectory()
        self.addCleanup(self.folder.cleanup)
        self.m = take.Memory(self.folder.name, "toy")

    def test_only_the_best_stays_in_its_place(self):
        self.assertEqual([(g[0], g[2], g[3]) for g in self.m.add([find(4e8)])], [("find", 0, 4e8)])
        self.assertEqual(self.m.add([find(4.5e8), find(1e8)]), [])
        self.assertEqual([(g[2], g[3]) for g in self.m.add([find(9e8), find(5e8, a="Wait")])], [(4e8, 9e8), (9e8, 5e8)])
        self.assertEqual([d["cost"] for d in self.m.of("find")], [9e8, 5e8])

    def test_one_state_of_each_kind(self):
        full, wide, small = state("Add", 1000, size=3000, tiny=1), state("Add", 900, size=2000, width=50), state("Send", 9, size=30)
        self.assertEqual([g[1] for g in self.m.add([full, wide, small])], ["", "size width", "size"])
        self.m.crossed(1, "x")
        self.assertEqual(self.m.add([state("Send", 100, size=2900)]), [])
        self.assertEqual([(d["spent"], d.get("crossed")) for d in self.m.of("state")], [(900, None), (9, None), (100, "x")])
        self.assertEqual([g[1] for g in self.m.add([state("Add", 5000, size=9000)])], ["size"])
        self.assertEqual(sorted(d["spent"] for d in self.m.of("state")), [9, 900, 5000])

    def test_what_stays_out(self):
        long = {**find(9e9), "program": {"steps": [{"c": "Add", "a": {"x": i}} for i in range(2000)]}}
        self.m.add([find(8e9)])
        left = []
        self.assertEqual(self.m.add([long, find(5e4, "call:Small")], left), [])
        self.assertEqual(left, [(5e4, False)])
        self.assertEqual([g[3] for g in self.m.add([{**long, "cost": 2e10}])], [2e10])
        self.assertEqual([p.name for p in Path(self.folder.name).iterdir()], ["toy.jsonl"])

    def test_another_worker_makes_costs_old_and_states_new(self):
        self.assertFalse(self.m.worker("one"))
        self.m.add([find(8e8), state("Add", 10, size=1)])
        self.m.crossed(2, "x")
        self.assertFalse(self.m.worker("one"))
        self.assertTrue(self.m.worker("two"))
        self.assertTrue(self.m.of("find")[0]["old"])
        self.assertNotIn("crossed", self.m.of("state")[0])
        self.m.add([{**find(7e8), "old": True}])
        self.assertTrue(self.m.of("find")[0]["old"])
        self.assertEqual(len(self.m.add([find(8.1e8)])), 1)
        self.assertNotIn("old", self.m.of("find")[0])

    def test_a_memory_is_read_again_only_when_its_file_has_changed(self):
        self.m.add([find(4e8)])
        reads, read = [], self.m.read
        with mock.patch.object(self.m, "read", lambda: reads.append(1) or read()):
            self.assertEqual(self.m.lines(), self.m.lines())
            self.assertEqual(len(reads), 1)
            take.Memory(self.m.path.parent, self.m.component).add([find(5e8, "call:Small")])
            self.assertEqual({d["cost"] for d in self.m.of("find")}, {4e8, 5e8})
            self.assertEqual(len(reads), 2)
        self.m.path.unlink()
        self.assertEqual(self.m.lines(), [])

    def test_lines_that_a_caller_alters_stay_as_they_are_for_others(self):
        self.m.add([find(4e8)])
        lines = self.m.lines()
        lines[0]["cost"] = 1
        lines[0]["old"] = True
        lines.append({"what": "find"})
        self.assertEqual([(d["cost"], "old" in d) for d in self.m.lines()], [(4e8, False)])

    def test_the_gain_of_a_job(self):
        self.assertEqual(take.doublings(self.m.add([find(4e8), find(2e6, "call:Small"), find(9e9, what="later")])), 3)
        self.assertEqual(take.doublings(self.m.add([find(8e8)])), 1)
        self.assertEqual(take.doublings(self.m.add([find(8e8, "step:Send+Add", a="Wait")])), 0)
        self.assertEqual(take.doublings(self.m.add([find(1.6e9, "step:Send+Add", a="Send")])), 1)

    def test_what_results_give(self):
        row = {"target": "step:Add+Work", "a": "Wait s=9 once", "operator": False, "program": {"steps": [1, 2, 3], "digest": "none"}, "cut": [1, 2], "price": 5}
        lines = take.lines_of_result({"results": [{**row, "claim": 7}, {**row, "claim": 0}], "later": [{**row, "cost": 9}]}, "here")
        self.assertEqual([(d["what"], d["cost"], d["a"], d["cut"]) for d in lines], [("find", 7, "Wait", [1, 2]), ("later", 9, "Wait", [1, 2])])


    def test_another_price_changes_what_is_saved_and_is_no_gain(self):
        slow = lambda: {"results": [{"target": "time:Small", "claim": 10**8, "program": {"steps": []}, "estimate": engine.estimated_time(10**8, 10**7, 10**6), "kernel": 10**7, "misses": 10**6}]}
        with mock.patch.multiple(engine, KERNEL_INSTRUCTIONS=1, MISS_INSTRUCTIONS=400):
            self.assertEqual([now for *_, now, _ in self.m.add(take.lines_of_result(slow(), "x"))], [510_000_000])
        with mock.patch.multiple(engine, KERNEL_INSTRUCTIONS=1, MISS_INSTRUCTIONS=800):
            self.assertEqual([(d["cost"], d["estimate"]) for d in self.m.of("find")], [(910_000_000, 910_000_000)])
            self.assertEqual(self.m.add(take.lines_of_result(slow(), "y")), [])
        self.assertEqual(engine.priced({"target": "call:Small", "cost": 5, "estimate": 7})["estimate"], 7)

    def test_a_program_known_without_the_kernel_is_kept_but_no_gain_and_any_other_is_one(self):
        slow = lambda program, misses, kernel=None, target="time:Add": engine.priced({**find(10**8, target), "program": {"steps": [{"c": "Add", "a": {"x": program}}]}, "instructions": 10**8, "misses": misses, **({} if kernel is None else {"kernel": kernel})})
        kept = lambda: [(d["target"], d["cost"]) for d in self.m.of("find")]
        with mock.patch.multiple(engine, KERNEL_INSTRUCTIONS=4, MISS_INSTRUCTIONS=400):
            for target in ("call:Add", "step:Add", "step:Look+Add", "time:Add"):
                for program, what in ((1, "again"), (2, "find")):
                    self.m.path.unlink(missing_ok=True)
                    self.m.add([slow(1, 10**6, target=target)])
                    gains = self.m.add([slow(program, 10**6, 10**9)])
                    self.assertEqual([(g[0], g[2], g[3]) for g in gains], [(what, 5 * 10**8, 45 * 10**8)])
                    self.assertEqual(take.doublings(gains) > 0, program == 2)
                    self.assertIn(("time:Add", 45 * 10**8), kept())
                    self.assertEqual(self.m.add([slow(program, 10**6, 10**9)]), [])
                    self.assertEqual([(g[0], g[2], g[3]) for g in self.m.add([slow(3, 10**6, 2 * 10**9)])], [("find", 45 * 10**8, 85 * 10**8)])
            self.m.path.unlink()
            self.m.add([slow(1, 10**6, target="call:Add"), slow(2, 2 * 10**6)])
            self.assertEqual([g[0] for g in self.m.add([slow(1, 10**6, 10**9)])], ["again"])
            self.assertIn(("time:Add", 45 * 10**8), kept())

    def test_a_find_keeps_the_counters_of_its_lower_estimate(self):
        seen = lambda kernel, misses: finder.Find(1000, 1, {"steps": []}, other=(engine.estimated_time(1000, kernel, misses), kernel, misses))
        with mock.patch.multiple(engine, KERNEL_INSTRUCTIONS=1, MISS_INSTRUCTIONS=100):
            m = {"kernel_ins": 500, "misses": 20}
            self.assertEqual(measure.estimate(seen(None, 30), m), {"estimate": 3500, "kernel": 500, "misses": 20})
            self.assertEqual(measure.estimate(seen(None, 10), m), {"estimate": 2500, "kernel": 500, "misses": 10})
            self.assertEqual(measure.estimate(seen(400, 10), m), {"estimate": 2400, "kernel": 400, "misses": 10})
            self.assertEqual(measure.estimate(seen(None, 10), None), {"estimate": 2000, "misses": 10})
            self.assertEqual(measure.estimate(finder.Find(1000, 1, {"steps": []}), None), {"estimate": 1000})


class ChoiceTest(unittest.TestCase):
    def test_what_a_target_costs(self):
        a = {"ok": True, "calls": {"Add": {"max": 3}, "Work": {"max": 90}}, "whole": {"Add": {"Add": {"max": 5}, "Work": {"max": 100}}}}
        self.assertEqual([rounds.cost_of_target(a, t) for t in ("call:Add", "call:Work", "step:Add", "step:Add+Work", "step:Add+Gone", "call:Gone")], [3, 90, 100, 100, 0, 0])
        self.assertEqual(rounds.cost_of_target({**a, "odd": 1}, "call:Add"), 0)

    def test_which_job_comes_next(self):
        ways = [("toy", "search"), ("toy", "pairs"), ("toy", "waiting")]
        row = lambda kind, seconds, score: {"component": "toy", "kind": kind, "seconds": seconds, "score": score}
        self.assertEqual(rounds.next_job(ways, []), ways[0])
        log = [row("search", 100, 5)]
        self.assertEqual(rounds.next_job(ways, log), ways[1])
        log += [row("pairs", 100, 50), row("waiting", 100, 0)]
        self.assertEqual(rounds.next_job(ways, log), ways[1])
        self.assertEqual(rounds.next_job(ways, log + [row("pairs", 1000, 50)]), ways[0])

    def test_loops_that_wait_take_turns_with_those_that_are_owed_time(self):
        row = lambda kind, at, seconds, score, **more: {"component": "toy", "kind": kind, "at": at, "seconds": seconds, "score": score, **more}
        place = lambda waits, longest, *rows: rounds.place_in_turn(rows, waits, 0.4, longest)
        owed, over = [row("search", 9000, 9000, 1), row("loops", 9500, 400, 2)], [row("search", 900, 900, 1), row("loops", 5000, 1800, 2)]
        self.assertGreater(place(True, True, *over), place(True, True, *owed))
        self.assertGreater(place(True, True, row("search", 900, 900, 1)), place(True, True, *over))
        self.assertGreater(place(True, True, *owed), place(True, True, *over, row("loops", 9900, 1800, 1)))
        self.assertGreater(place(True, True, *over), place(False, True, *owed, row("search", 20000, 9000, 1)))
        self.assertIsNone(place(True, False, *over))
        self.assertGreater(place(True, False, *owed, row("search", 20000, 9000, 1)), place(True, False, *owed))
        self.assertIsNone(place(True, True, *over, row("loops", 9900, 1800, 0)))
        self.assertIsNotNone(place(True, True, *over, row("loops", 9900, 50, 0, failed="ended")))


class HandOverTest(unittest.TestCase):
    def test_only_a_group_that_leaves_a_state_gets_a_place(self):
        thing = {"name": "thing", "kind": "id", "of": "thing", "lo": 0, "hi": 999}
        raw = lambda component, call: {"sent": {"name": "bytes", "speed": 1}, "prices": [], "triggers": {"person": 0}, "limits": {}, "component": component, "meters": [], "calls": [{"name": call, "trigger": ["person"], "args": [thing, {**thing, "name": "parents", "kind": "list", "max_len": 9}]}]}
        find = lambda cost, estimate, target="call:add", **more: {"what": "find", "target": target, "a": f"{cost}", "cost": cost, **({"estimate": estimate} if estimate else {}), "program": {"steps": [{"c": "add", "a": {"thing": {"k": [1]}}, "n": 300}, {"c": "add", "a": {"thing": int(cost / 1e8)}, "n": 1}]}, **more}
        with tempfile.TemporaryDirectory() as d:
            for name, call in (("giver", "add"), ("taker", "send")):
                (Path(d) / name).mkdir()
                (Path(d) / name / "schema.json").write_text(json.dumps(raw(name, call)))
            memory = Path(d) / "memory"
            memory.mkdir()
            giver, taker = (rounds.Component(name, Path(d) / name, SimpleNamespace(memory=memory, seed=1, budget=1e10)) for name in ("giver", "taker"))
            for c in (giver, taker):
                c.memory.worker("v1")
            giver.add([find(5e9, 6e9), find(9e9, 4e10, "time:add", instructions=8e8), find(3e9, None), {**find(7e9, 7e9), "program": {"steps": [{"c": "add", "a": {"thing": 7}, "n": 1}]}}])
            taker.add([{"what": "find", "target": "call:send", "cost": 1e9, "estimate": 1e9, "program": {"steps": [{"c": "send", "a": {"thing": 1}, "n": 1}]}}])
            with unittest.mock.patch.object(rounds, "CARRIED_STATES_PER_JOB", 1):
                own, got = taker.memory.lines(), []
                while given := taker.of_others(own):
                    got += [(len(given["giver"]), given["giver"][0]["target"], given["giver"][0]["cost"])]
                    worker = next(d for d in own if d["what"] == "worker")
                    worker.setdefault("carried", {}).setdefault("giver", []).extend(d["n"] for d in given["giver"])
            self.assertEqual(got, [(1, "call:add", 5e9), (1, "time:add", 8e8), (1, "call:add", 3e9)])


class SettingTest(unittest.TestCase):
    def test_a_state_with_a_setting_has_places_of_its_own(self):
        with tempfile.TemporaryDirectory() as d:
            raw = {"sent": {"name": "bytes", "speed": 1}, "prices": [], "triggers": {"person": 0}, "component": "c", "meters": [], "calls": [{"name": n, "trigger": [t], "args": []} for n, t in (("Add", "person"), ("Tune", "setting"))]}
            (Path(d) / "schema.json").write_text(json.dumps(raw))
            c = rounds.Component("c", d, SimpleNamespace(memory=d, seed=1))
            find = lambda cost, *steps: {"what": "find", "target": "call:Add", "cost": cost, "program": {"steps": [{"c": n, "a": {}} for n in steps]}}
            state = lambda spent, *steps: {"what": "state", "meters": {"m": 100}, "spent": spent, "program": {"steps": [{"c": n, "a": {}} for n in steps]}}
            c.add([{"what": "form", "form": {"call": "Add", "name": "x"}, "cost": 1}, find(2e8, "Add"), find(9e8, "Tune", "Add"), state(9, "Add", "Add"), state(1, "Tune", "Add")])
            self.assertEqual(sorted((x["cost"], x.get("settings")) for x in c.memory.of("find")), [(2e8, None), (9e8, ["Tune"])])
            self.assertEqual([c.candidate("pairs", done).get("settings") for done in range(10)], [None] * 9 + [["Tune"]])

    def test_a_loop_behind_a_call_of_the_operator_has_a_place_of_its_own(self):
        with tempfile.TemporaryDirectory() as d:
            raw = {"sent": {"name": "bytes", "speed": 1}, "prices": [], "triggers": {"person": 0}, "component": "c", "meters": [], "calls": [{"name": n, "trigger": [t], "args": []} for n, t in (("Add", "person"), ("Open", "operator"))]}
            (Path(d) / "schema.json").write_text(json.dumps(raw))
            c = rounds.Component("c", d, SimpleNamespace(memory=d, seed=1))
            loop = lambda what, cost, *front: {"what": what, "list": "per_byte", "who": "person", "call": "Add", "cost": cost, "per_byte": cost, "program": {"steps": [{"c": n, "a": {}} for n in (*front, "Add")], "loop": {"from": len(front), "to": len(front), "rounds": 30}}}
            c.add([loop("loop", 50), loop("loop", 900, "Open"), {"what": "find", "target": "call:Add", "cost": 2e8, "program": {"steps": [{"c": "Open", "a": {}}, {"c": "Add", "a": {}}]}}])
            self.assertEqual([(x["what"], x["cost"], x.get("settings")) for x in c.memory.lines()], [("loop", 50, None), ("loop", 900, ["Open"]), ("find", 2e8, None)])
            self.assertFalse(c.better_loop_waits())
            c.add([loop("open", 910, "Open")])
            self.assertFalse(c.better_loop_waits())
            c.add([loop("open", 60)])
            self.assertTrue(c.better_loop_waits())
            tried = lambda seconds: c.memory.change(lambda lines: [d.update(tried_s=seconds) for d in lines if d["what"] == "open"])
            tried(rounds.CLOSING_LOOPS_S / 2)
            self.assertTrue(c.better_loop_waits())
            tried(rounds.CLOSING_LOOPS_S)
            self.assertFalse(c.better_loop_waits())
            c.memory.worker("another build")
            c.add([loop("loop", 50)])
            self.assertTrue(c.better_loop_waits())

    def operated(self, d):
        raw = {"sent": {"name": "bytes", "speed": 1}, "prices": [], "triggers": {"person": 0}, "component": "c", "meters": [{"name": "m", "max": 100}], "calls": [{"name": n, "trigger": [t], "args": []} for n, t in (("Add", "person"), ("Fill", "person"), ("Open", "operator"))]}
        (Path(d) / "schema.json").write_text(json.dumps(raw))
        return rounds.Component("c", d, SimpleNamespace(memory=d, seed=1, grow=False)), lambda target, cost, *steps, **more: {"what": "find", "target": target, "a": "", "operator": False, "cost": cost, "program": {"steps": [{"c": n, "a": {}, "n": k} for n, k in steps]}, "from": "x", **more}

    def test_states_and_finds_behind_a_call_of_the_operator_stand_apart_also_in_an_old_memory(self):
        with tempfile.TemporaryDirectory() as d:
            c, f = self.operated(d)
            gains = c.add([f("call:Add", 9e8, ("Open", 1), ("Fill", 200), ("Add", 1), a="Open", operator=True)])
            with mock.patch.object(rounds.replay, "run", lambda *_: {"ok": True, "meters": {"m": 50}, "setup": 5, "spent": 5, "steps": [], "tries": []}), mock.patch.object(rounds.pairs, "light_calls", lambda *_: []):
                c.add(c.states([line for *_, line in gains]))
            plain = {"what": "state", "meters": {"m": 50}, "spent": 9, "program": {"steps": [{"c": "Fill", "a": {}, "n": 200}]}}
            c.add([plain])
            self.assertEqual(sorted((x.get("operator", False), len(x["program"]["steps"])) for x in c.memory.of("state")), [(False, 1), (True, 2)])
            self.assertEqual([c.candidate("pairs", done).get("operator") for done in range(10)], [None] * 9 + [True])
            c.add([f("call:Add", 1e8, ("Add", 1)), f("call:Add", 5e8, ("Open", 1), ("Fill", 200), ("Add", 2), a="Fill", cut=[1, 2])])
            self.assertEqual(sorted((x["cost"], x["operator"]) for x in c.memory.of("find")), [(1e8, False), (5e8, True), (9e8, True)])
        with tempfile.TemporaryDirectory() as d:
            c, f = self.operated(d)
            old = [f("call:Add", 5e8, ("Fill", 9), ("Open", 1), ("Add", 1), a="Fill", cut=[2, 2]), f("call:Open", 7e8, ("Open", 1), ("Open", 1)), f("call:Fill", 6e8, ("Fill", 9), ("Open", 1), ("Fill", 1)), {**plain, "program": {"steps": [{"c": "Open", "a": {}}, *plain["program"]["steps"]]}}]
            c.memory.path.write_text("".join(json.dumps({**x, "n": n}) + "\n" for n, x in enumerate(old)))
            self.assertEqual([x.get("operator", False) for x in c.memory.lines()], [True, False, False, True])
            c.add([f("call:Add", 2e8, ("Add", 1))])
            self.assertEqual(sorted((x["cost"], x["operator"]) for x in c.memory.of("find") if x["target"] == "call:Add"), [(2e8, False), (5e8, True)])

    def test_the_memory_of_another_component_gets_its_marks_too(self):
        with tempfile.TemporaryDirectory() as d:
            c, _ = self.operated(d)
            line = {"what": "state", "n": 1, "meters": {"m": 50}, "spent": 9, "program": {"steps": [{"c": "Open", "a": {}}, {"c": "Fill", "a": {}, "n": 200}]}}
            c.memory.path.write_text(json.dumps(line) + "\n")
            lines, ((state,),) = rounds.remembered(c.memory.path, 0, c.schema)
            self.assertEqual((lines[0]["operator"], state["operator"]), (True, True))

    def test_the_mark_of_a_find_is_taken_over_and_not_guessed(self):
        with tempfile.TemporaryDirectory() as d:
            c, f = self.operated(d)
            steps_ = [{"c": n, "a": {}} for n in ("Fill", "Open", "Fill")]
            row = lambda target, **more: {"target": target, "claim": 10 ** 9, "program": {"steps": steps_}, **more}
            c.add(take.lines_of_result({"results": [row("call:Fill", step=0), row("call:Inner", step=1, operator=True), row("step:Fill", step=2, operator=True, a="Open")]}, "search 1"))
            lines = lambda: [(x["target"], x["step"], x["operator"]) for x in c.memory.of("find")]
            self.assertEqual(lines(), [("call:Fill", 0, False), ("call:Inner", 1, True), ("step:Fill", 2, True)])
            c.memory.worker("v1")
            self.assertEqual(lines(), [("call:Fill", 0, False), ("call:Inner", 1, True), ("step:Fill", 2, True)])
            known = json.loads(c.known_finds(Path(d) / "known").read_text())
            self.assertEqual([(x["target"], x["operator"]) for x in known], [("call:Fill", False), ("call:Inner", True)])
            late = {"what": "later", "target": "call:Inner", "a": "", "operator": False, "cost": 5, "program": {"steps": steps_[:2]}, "from": "x"}
            c.a.jobs, c.jobs = 2, 2
            with mock.patch.object(rounds.replay, "run", lambda *_: {"ok": True, "calls": {"Inner": {"max": 5, "max_step": 1, "max_at": 0}}, "steps": [{}, {}]}):
                self.assertEqual([(x["step"], x["operator"]) for x in c.waiting([{**late, "n": 99}], None)], [(1, True)])

    def test_a_saved_program_keeps_its_mark_when_a_memory_is_filled(self):
        with tempfile.TemporaryDirectory() as d:
            c, _ = self.operated(d)
            (Path(d) / "saved").mkdir()
            path = Path(d) / "saved" / "c.jsonl"
            path.write_text(take.replay.text([{"costs": {"Add": v}, "program": {"steps": [{"c": n, "a": {}} for n in (*front, "Add")]}, **more} for v, front, more in ((9e9, ["Open"], {"operator": True}), (3e8, [], {}))]))
            with mock.patch.object(rounds.Component, "states", lambda *_: []):
                list(rounds.fill_memory(d, {"c": c}, [str(path)]))
            self.assertEqual(sorted((x["cost"], x["operator"]) for x in c.memory.of("find")), [(3e8, False), (9e9, True)])

    def test_a_known_find_inside_a_call_of_the_operator_is_no_bar_for_ordinary_ones(self):
        with tempfile.TemporaryDirectory() as d:
            c, f = self.operated(d)
            c.add([f("call:Inner", 1e10, ("Fill", 200), ("Open", 1), operator=True, step=1), f("call:Inner", 1e8, ("Add", 1), step=0)])
            path = c.known_finds(Path(d) / "known")
            with mock.patch.dict("os.environ", {"PADLOPER_KNOWN": str(path)}):
                known = finder.known_finds(False)
            e = SimpleNamespace(schema=c.schema)
            e.known, e.known_inside = (finder.known_costs(x for x in known if x["operator"] == inside) for inside in (False, True))
            of = lambda cost, *names: finder.Find(cost, 1, {"steps": [{"c": n, "a": {}} for n in names]}, at=(len(names) - 1, 0))
            inside, ordinary = of(1e10, "Fill", "Open"), of(5e9, "Fill", "Add")
            self.assertEqual([finder.is_new(e, "Inner", x) for x in (inside, ordinary, of(1.1e8, "Add"), of(2e10, "Open"))], [False, True, False, True])
            e.finds = lambda odd=False: {"Inner": [inside, ordinary]}
            self.assertEqual({t: [x.cost for x in l] for t, l in finder.new_ones(e).items()}, {"Inner": [5e9]})
            e.finds = lambda odd=False: {"Inner": [inside]}
            self.assertEqual(finder.new_ones(e), {})

    def test_a_find_behind_a_call_of_the_operator_is_no_bar_in_the_memory(self):
        with tempfile.TemporaryDirectory() as d:
            c, f = self.operated(d)
            first, behind = f("call:Add", 1e6, ("Add", 1)), f("call:Add", 9e9, ("Open", 1), ("Add", 1), a="Open", operator=True, estimate=9e9)
            for new in (f("time:Add", 3e9, ("Add", 3), instructions=2e8, estimate=3e9), f("call:Add", 3e9, ("Add", 4), estimate=3e9), f("call:Add", 3e9, *[("Add", k) for k in range(1, 1001)]), f("call:Fill", 5e4, ("Fill", 1))):
                seen = []
                for before in ([first], [first, behind]):
                    c.memory.path.unlink(missing_ok=True)
                    c.add(before)
                    left = []
                    gains = c.add([new], left)
                    seen.append((take.doublings(gains, 1e8), left, new["cost"] in [x["cost"] for x in c.memory.of("find")], c.memory.dearest()))
                self.assertEqual(seen[0], seen[1])
                self.assertTrue(seen[0][2])
            c.memory.path.unlink()
            c.add([f("call:Add", 3e9, ("Add", 1), estimate=6e9), f("call:Add", 2e9, ("Open", 1), ("Add", 1), a="Open", operator=True)])
            for cost, before in ((5e9, None), (9e9, 6e9), (2e10, 9e9)):
                gains = c.add([f("time:Add", cost, ("Open", 1), ("Add", 2), a="Open", operator=True, instructions=2e9)])
                self.assertEqual([t[2] for t in gains], [before] if before else [])
            gains = c.add([f("time:Add", 1e10, ("Add", 2), instructions=2e9)])
            self.assertEqual([t[2] for t in gains], [6e9])
            same = [{**x, "places": [["here", 1.0]], "beside": 7} for x in (f("call:Add", 2e8, ("Add", 1)),)]
            lines = [{**behind, "places": [["here", 1.0]]}, *same]
            with mock.patch.object(take, "alike", lambda *_: True):
                self.assertEqual(take.only_causes(lines), [])

    def test_woken_unlocks_loops_and_starved_phases_surface(self):
        with tempfile.TemporaryDirectory() as d:
            raw = {"sent": {"name": "bytes", "speed": 1}, "prices": [], "triggers": {"person": 0}, "component": "c", "meters": [], "calls": [{"name": n, "trigger": [t], "args": []} for n, t in (("Add", "person"), ("Tune", "setting"))]}
            (Path(d) / "schema.json").write_text(json.dumps(raw))
            c = rounds.Component("c", d, SimpleNamespace(memory=d, seed=1))
            self.assertIsNone(c.candidate("loops", 0))
            c.add([
                {"what": "woken", "call": "Add", "cost": 900, "program": {"steps": [{"c": "Tune", "a": {}}, {"c": "Add", "a": {}}]}},
            ])
            self.assertEqual(c.candidate("loops", 0), 1)
            self.assertEqual(c.memory.of("woken")[0].get("settings"), ["Tune"])
            c.memory.worker("v1")
            c.memory.worker("v2")
            self.assertEqual(c.memory.of("woken"), [])
            job = c.begin("search", 1, Path(d) / "job0", 2, 4)
            Path(f"{job.out}.log").write_text("[1s] phases: begin 1.0s/1e+05(2), wake 0.0s/0(0); STARVED: wake, pairs\n")
            self.assertEqual(job.starved(), ["wake", "pairs"])
            rep = "\n".join(rounds.report([{"at": 10, "component": "c", "kind": "search", "seconds": 10, "score": 0, "states": 0, "gains": [], "starved": ["wake", "pairs"]}]))
            self.assertIn("starved phases: c search:pairs x1, c search:wake x1", rep)

    def test_wake_resting_job_runs_once_per_worker_and_resets_on_rebuild(self):
        with tempfile.TemporaryDirectory() as d:
            raw = {"sent": {"name": "bytes", "speed": 1}, "prices": [], "triggers": {"person": 0}, "component": "c", "meters": [], "calls": [{"name": "Add", "trigger": ["person"], "args": []}]}
            (Path(d) / "schema.json").write_text(json.dumps(raw))
            c = rounds.Component("c", d, SimpleNamespace(memory=d, seed=1, budget=1e10))
            c.memory.worker("v1")
            self.assertTrue(c.candidate("wake", 0))
            c.call = lambda prog, *more, out: {"component": "c", "woken": [{"call": "Add", "cost": 5000, "program": {"steps": [{"c": "Add", "a": {}}]}}]}
            c.add(c.wake(True, Path(d) / "w0"))
            self.assertIsNone(c.candidate("wake", 1))
            self.assertEqual(len(c.memory.of("woken")), 1)
            c.memory.worker("v2")
            self.assertTrue(c.candidate("wake", 1))
            self.assertEqual(c.memory.of("woken"), [])
        log = [
            {"at": 100, "component": "a", "kind": "wake", "seconds": 50, "score": 0, "states": 0, "woken": 1},
            {"at": 120, "component": "a", "kind": "loops", "seconds": 20, "score": 0, "states": 0},
            {"at": 150, "component": "a", "kind": "wake", "seconds": 10, "score": 0, "states": 0, "woken": 2},
        ]
        self.assertTrue(rounds.something_new(log, "a", "loops"))
        self.assertEqual(rounds.next_job([("b", "wake"), ("b", "search")], [{"component": "a", "kind": "wake", "seconds": 50, "score": 0}, {"component": "a", "kind": "search", "seconds": 50, "score": 5}]), ("b", "wake"))

    def test_finds_of_a_job_that_did_not_end_wait_for_confirmation(self):
        steps = lambda n: {"steps": [{"c": "Add", "a": {}, "n": n}]}
        with tempfile.TemporaryDirectory() as d:
            (Path(d) / "schema.json").write_text(json.dumps({"sent": {"name": "bytes", "speed": 1}, "prices": [], "triggers": {"person": 0}, "component": "c", "meters": [], "calls": [{"name": n, "trigger": ["person"], "args": []} for n in ("Add", "Look")]}))
            c = rounds.Component("c", Path(d), SimpleNamespace(memory=Path(d) / "m", seed=1, budget=1e10, grow=False))
            c.memory.worker("v1")
            c.add([{"what": "find", "target": "call:Look", "cost": 8e8, "program": steps(1)}])

            def stopped(*more, out):
                finder.in_one_piece(Path(f"{out}.json.part"), json.dumps({"Add": [5e9, steps(7)], "Add+Look": [4e9, steps(6)], "Look": [8e8, steps(1)]}))
                Path(f"{out}.2.json.part").write_text("{")
                raise subprocess.TimeoutExpired("find", 1)
            c.call = stopped
            job = c.begin("search", 1, Path(d) / "job", 2, 4)
            job.whole()
            self.assertTrue(job.failed)
            self.assertEqual({(x["target"], x["cost"]) for x in c.memory.of("later")}, {("call:Add", 5e9), ("step:Add+Look", 4e9)})
            self.assertEqual([x["target"] for x in c.memory.of("find")], ["call:Look"])
            self.assertEqual(len(c.candidate("waiting", 0)), 2)

    def test_a_find_that_runs_again_gets_its_counters_anew(self):
        with tempfile.TemporaryDirectory() as d, mock.patch.multiple(engine, KERNEL_INSTRUCTIONS=1, MISS_INSTRUCTIONS=400):
            (Path(d) / "schema.json").write_text(json.dumps({"sent": {"name": "bytes", "speed": 1}, "prices": [], "triggers": {"person": 0}, "component": "c", "meters": [], "calls": [{"name": "Add", "trigger": ["person"], "args": []}]}))
            c = rounds.Component("c", Path(d), SimpleNamespace(memory=Path(d) / "m", seed=1, jobs=2))
            c.memory.add([{**find(2e8), "misses": 10**6}, {**find(6e8, "time:Add"), "instructions": 2 * 10**8, "misses": 10**6}, {**find(4e8, "step:Add"), "misses": 1}])
            call = {"max": 10**8, "max_step": 0, "max_at": 0, "max_kins": 7, "max_l2": 2 * 10**6}
            found = {"ok": True, "calls": {"Add": call, "Sort": {**call, "max_l2": 0}}, "steps": [{"kins": 9, "l2": 3 * 10**6}], "whole": {"Add": {"Sort": {"max": 2 * 10**8, "max_step": 0, "max_at": 0, "with": {"Add": 10**8, "Sort": 10**8}}}}}
            with mock.patch.object(rounds.replay, "run", lambda *_: found):
                c.waiting(c.memory.of("find"), None)
            got = {x["target"]: (x["cost"], engine.instructions(x), x["estimate"], x["kernel"], x["misses"]) for x in c.memory.of("find")}
            self.assertEqual(got, {"call:Add": (10**8, 10**8, 900_000_007, 7, 2 * 10**6), "time:Add": (900_000_007, 10**8, 900_000_007, 7, 2 * 10**6), "step:Add": (2 * 10**8, 2 * 10**8, 1_000_000_014, 14, 2 * 10**6)})

    def test_a_known_loop_gets_what_its_line_lacks_when_the_same_program_is_found_again(self):
        loop = lambda n, cost, **more: {"what": "loop", "list": "per_byte", "who": "person", "call": "Add", "cost": cost, "per_byte": cost, "ins": 1000, "program": {"steps": [{"c": "Add", "a": {}, "n": n}], "loop": {"from": 0, "to": 0, "rounds": 30}}, **more}
        counted = {"kins": 50, "l2": 7, "sent": 10, "idle_s": 0, "apart_s": 0, "saved": True}
        with tempfile.TemporaryDirectory() as d:
            m = take.Memory(Path(d), "c")
            m.add([loop(1, 100)])
            self.assertEqual(m.add([loop(2, 90, **counted)]), [])
            self.assertNotIn("l2", m.lines()[0])
            self.assertEqual(m.add([loop(1, 99, **counted)]), [])
            line, = m.lines()
            self.assertEqual((line["cost"], line["kins"], line["l2"], line["time_per_byte"], "saved" in line), (100, 50, 7, engine.estimated_time(1000, 50, 7) / 10, False))
            m.add([loop(1, 99, **{**counted, "l2": 9})])
            self.assertEqual(m.lines()[0]["l2"], 7)

    def test_a_find_that_is_kept_without_a_gain_gets_its_label_and_is_no_new_cause(self):
        with tempfile.TemporaryDirectory() as d, mock.patch.multiple(engine, KERNEL_INSTRUCTIONS=4, MISS_INSTRUCTIONS=400):
            (Path(d) / "schema.json").write_text(json.dumps({"sent": {"name": "bytes", "speed": 1}, "prices": [], "triggers": {"person": 0}, "component": "c", "meters": [], "calls": [{"name": "Add", "trigger": ["person"], "args": []}]}))
            (Path(d) / "worker_full").touch()
            c = rounds.Component("c", Path(d), SimpleNamespace(memory=Path(d) / "m", seed=1, jobs=2))
            c.memory.add([{**find(10**8), "misses": 10**6}])
            new = engine.priced({**find(10**8, "time:Add"), "instructions": 10**8, "kernel": 10**9, "misses": 10**6})
            call = {"max": 10**8, "max_step": 0, "max_at": 0, "max_kins": 10**9, "max_l2": 10**6}
            answer = lambda exe, program: {"ok": True, "calls": {"Add": call}, "steps": [{}], **({"places": [{"here": 1}]} if "places" in program else {})}
            job = c.begin("search", 1, Path(d) / "job", 2, 4)
            with mock.patch.object(rounds.replay, "run", answer), mock.patch.object(rounds.places, "shares", lambda found, exe: {"here": 1.0}):
                gains = job.add([new], job.left)
                self.assertEqual([g[0] for g in gains], ["again"])
                self.assertEqual(job.causes(gains, []), [])
            self.assertEqual({x["target"]: x.get("places") for x in c.memory.of("find")}, {"call:Add": None, "time:Add": {"here": 1.0}})

    def test_loops_that_no_turn_was_long_enough_for_are_told_with_their_component(self):
        def loop(what, call, cost, times, tried=None, rate="per_byte"):
            return {"what": what, "list": rate, "who": "person", "call": call, "cost": cost, rate: cost, **({"tried_s": tried, "ended_s": 0} if tried else {}), "program": {"steps": [{"c": call, "a": {}, "n": times}], "loop": {"from": 0, "to": 0, "rounds": 30}}}
        lines = [loop("loop", "Add", 100, 1), loop("open", "Add", 105, 2, 600), loop("open", "Add", 300, 3, 600), loop("open", "Add", 3e9, 3, 600, "per_second"), loop("open", "Add", 200, 4, 600), loop("open", "Take", 50, 5, 75), loop("open", "Take", 60, 6), {**loop("open", "Take", 70, 7, 600), "ended_s": 94}, loop("loop", "Look", 98, 8), {**loop("open", "Look", 3754, 8), "tried_s": 600}]
        told = ["c: 2 loops wait for a turn longer than 600 s", "c: 1 loop waits for a turn longer than 75 s", "c: 1 loop stays open, not for lack of time: a turn of 600 s ended by itself after 94 s"]
        self.assertEqual(rounds.longer_turns([("c", lines), ("other", lines[:2]), ("empty", [])]), told)
        with tempfile.TemporaryDirectory() as d:
            (Path(d) / "c.jsonl").write_text("".join(json.dumps({**x, "n": n}) + "\n" for n, x in enumerate(lines)))
            for more, want in ((["--memory", d], told), ([], [])):
                out = io.StringIO()
                with mock.patch.object(sys, "argv", ["rounds", "--log", str(Path(d) / "log.jsonl"), "--show", *more]), contextlib.redirect_stdout(out):
                    rounds.main()
                self.assertEqual([line for line in out.getvalue().splitlines() if "longer than" in line or "stays open" in line], want)

    def test_a_job_only_confirms_if_something_waits(self):
        self.assertEqual([rounds.how_long(due, 300, waits) for due, waits in ((9, True), (-9, True), (9, False), (-9, False), (0, False))], [(300,), (rounds.CLOSING_LOOPS_S, "--confirm"), (300,), (300,), (300,)])

    def test_a_job_that_took_nearly_all_memory_can_start_again_when_nothing_else_runs(self):
        log = [{"component": "c", "kind": "loops", "jobs": jobs, "memory": memory} for jobs, memory in ((2, 5.2), (1, 5.2))]
        fits = lambda free, alone: rounds.fitting(log, ("c", "loops"), 2, 2, free, alone, 5.8)
        self.assertEqual([fits(5.8, True), fits(5.8, False), fits(5, True)], [(1, 5.8), None, None])
        self.assertEqual(rounds.fitting(log[:1], ("c", "loops"), 2, 2, 5.8, True, 5.8), (1, rounds.MEMORY_MARGIN * 2.6))

    def test_an_open_loop_keeps_its_line_in_both_lists(self):
        loop = {"what": "open", "who": "person", "call": "Add", "program": {"steps": [{"c": "Add", "a": {}, "n": 1}], "loop": {"from": 0, "to": 0, "rounds": 30}}}
        with tempfile.TemporaryDirectory() as d:
            m = take.Memory(Path(d), "c")
            m.worker("v1")
            m.add([{**loop, "list": "per_byte", "cost": 20}, {**loop, "list": "per_second", "cost": 3e9}])
            self.assertEqual(sorted(l["list"] for l in m.of("open")), ["per_byte", "per_second"])

    def test_groups_count_as_done_only_if_every_run_had_its_time(self):
        for left, done in ((1000, True), (-1, False)):
            with self.subTest(left=left), tempfile.TemporaryDirectory() as d:
                (Path(d) / "schema.json").write_text(json.dumps({"sent": {"name": "bytes", "speed": 1}, "prices": [], "triggers": {"person": 0}, "component": "c", "meters": [], "calls": [{"name": "Eval", "trigger": ["person"], "finish": True, "args": []}]}))
                c = rounds.Component("c", Path(d), SimpleNamespace(memory=Path(d), seed=1, budget=1e10, end=time.time() + left))
                c.memory.worker("v1")
                ways = []
                c.call = lambda prog, *more, out: ways.append(more) or []
                c.groups((1, 7), Path(d) / "g")
                self.assertEqual(len(ways), 3)
                self.assertIn("--balance", ways[0])
                self.assertEqual(any(l.get("grouped") == 7 for l in c.memory.lines()), done)

    def test_woken_wiring_in_take_rounds_search_and_carry(self):
        with tempfile.TemporaryDirectory() as d:
            maker_raw = {"sent": {"name": "bytes", "speed": 1}, "prices": [], "triggers": {"person": 0}, "component": "maker", "meters": [], "calls": [{"name": "Prep", "trigger": ["person"], "args": []}, {"name": "Make", "trigger": ["person"], "args": []}]}
            outer_raw = {"sent": {"name": "bytes", "speed": 1}, "prices": [], "triggers": {"person": 0}, "component": "outer", "meters": [], "calls": [{"name": "Use", "trigger": ["person"], "args": [{"name": "v", "kind": "list", "of": "int", "lo": 0, "hi": 9, "max_len": 9, "made_by": ["maker"]}]}]}
            (Path(d) / "maker").mkdir()
            (Path(d) / "outer").mkdir()
            (Path(d) / "maker" / "schema.json").write_text(json.dumps(maker_raw))
            (Path(d) / "outer" / "schema.json").write_text(json.dumps(outer_raw))
            mem = Path(d) / "mem"
            mem.mkdir()
            m_maker = take.Memory(mem, "maker")
            m_maker.worker("v1")
            w_steps = [{"c": "Prep", "a": {}}, {"c": "Make", "a": {}}]
            m_maker.add([{"what": "woken", "call": "Make", "cost": 7000, "program": {"steps": w_steps}}])
            wake_json = Path(d) / "maker_wake.json"
            wake_json.write_text(json.dumps({"component": "maker", "woken": [{"call": "Make", "cost": 7000, "program": {"steps": w_steps}}]}))

            from_jsonl = list(take.read_component_programs([str(m_maker.path)]))
            self.assertEqual(from_jsonl, [("maker", [(7000, {"steps": w_steps}, {})])])
            from_json = list(take.read_component_programs([str(wake_json)]))
            self.assertEqual(from_json, [("maker", [(7000, {"steps": w_steps}, {})])])
            self.assertEqual(take.read_woken_inputs([str(m_maker.path), str(wake_json)], "maker"), [w_steps])
            self.assertEqual(take.read_woken_inputs([str(m_maker.path), str(wake_json)], "outer"), [])

            outer = rounds.Component("outer", Path(d) / "outer", SimpleNamespace(memory=mem, seed=1, budget=1e10))
            outer.memory.worker("v1")
            given = outer.of_others(outer.memory.lines())
            self.assertIn("maker", given)
            self.assertEqual(given["maker"][0]["what"], "woken")
            self.assertTrue(rounds.something_new([
                {"at": 100, "component": "outer", "kind": "carry", "seconds": 10, "score": 0, "states": 0},
                {"at": 120, "component": "maker", "kind": "wake", "seconds": 10, "score": 0, "states": 0, "woken": 1},
            ], "outer", "carry"))

            own = lambda cost, **more: {"what": "find", "target": f"call:Use {cost}", "cost": cost, "program": {"steps": [{"c": "Use", "a": more}]}}
            outer.add([own(2e8), own(4e8, v={"made_by": "maker", "program": {}, "at": 0})])
            marked = lambda: [{"what": "worker", "carried": done}, *(d for d in outer.memory.lines() if d["what"] != "worker")]
            new = [d["n"] for d in outer.memory.of("find")]
            for done, due in (({}, {"maker": 1, "outer": 2}), ({"maker": [1]}, {"maker": 1, "outer": 2}), ({"maker": [1], "outer": new}, {}), ({"maker": [1], "outer": new[:1]}, {"maker": 1, "outer": 1})):
                self.assertEqual({name: len(l) for name, l in outer.of_others(marked()).items()}, due)
            with unittest.mock.patch.object(rounds, "CARRIED_FINDS_PER_JOB", 1):
                done = {"maker": [1]}
                self.assertEqual([d["n"] for d in outer.of_others(marked())["outer"]], new[1:])
            last, loop = {"at": 100, "component": "outer", "kind": "carry", "seconds": 10, "score": 0}, {"at": 120, "component": "maker", "kind": "loops", "seconds": 10, "score": 3}
            self.assertFalse(rounds.something_new([last, loop], "outer", "carry", {"maker"}))
            self.assertTrue(rounds.something_new([last, loop], "outer", "carry", {"maker"}, {"maker"}))
            self.assertTrue(rounds.something_new([last, {**loop, "component": "outer", "kind": "search"}], "outer", "carry", {"maker"}, {"maker"}))

            calls = []
            outer.call = lambda prog, *more, out: calls.append((prog, more, out)) or {"results": []}
            outer.search(1, Path(d) / "s0")
            self.assertNotIn("--groups", calls[-1][1])
            self.assertNotIn("--from", calls[-1][1])
            outer.add([{"what": "woken", "call": "Use", "cost": 8000, "program": {"steps": [{"c": "Use", "a": {}}]}}])
            outer.search(2, Path(d) / "s1")
            self.assertIn("--groups", calls[-1][1])
            self.assertIn("--from", calls[-1][1])
            woken_path = Path(calls[-1][1][calls[-1][1].index("--from") + 1])
            self.assertTrue(woken_path.exists())
            self.assertEqual(json.loads(woken_path.read_text())["component"], "outer")
            self.assertEqual(len(json.loads(woken_path.read_text())["woken"]), 1)

            aliased = rounds.Component("outer_alias", Path(d) / "outer", SimpleNamespace(memory=mem, seed=1, budget=1e10))
            aliased.add([{"what": "woken", "call": "Use", "cost": 8000, "program": {"steps": [{"c": "Use", "a": {}}]}}])
            alias_calls = []
            aliased.call = lambda prog, *more, out: alias_calls.append(more) or {"results": []}
            aliased.search(3, Path(d) / "s2")
            alias_path = Path(alias_calls[-1][alias_calls[-1].index("--from") + 1])
            self.assertEqual(json.loads(alias_path.read_text())["component"], "outer")

            null_json = Path(d) / "nulls.json"
            null_json.write_text(json.dumps({"component": "maker", "results": None, "woken": None}))
            self.assertEqual(list(take.read_component_programs([str(null_json)])), [("maker", [])])
            self.assertEqual(take.read_woken_inputs([str(null_json)], "maker"), [])

            import unittest.mock as mock
            import transfer
            fin_maker_raw = {**maker_raw, "calls": [*maker_raw["calls"], {"name": "Eval", "trigger": ["person"], "finish": True, "args": []}]}
            (Path(d) / "maker" / "schema.json").write_text(json.dumps(fin_maker_raw))
            seen_made = []
            fake_e = SimpleNamespace(
                schema=rounds.Schema(outer_raw),
                folder=Path(d) / "outer",
                jobs=1,
                sums=SimpleNamespace(add=lambda *a: None),
                log=lambda *a: None,
            )
            with mock.patch.object(transfer, "made", lambda folder, text, cap: seen_made.append(json.loads(text)) or ([{"value": [1], "ins": 1000, "sent": 10}], 1000)):
                vals = transfer.made_values(fake_e, [str(wake_json)])
            self.assertTrue(vals)
            self.assertEqual([z["c"] for z in seen_made[0]["steps"]], ["Prep", "Make", "Eval"])


if __name__ == "__main__":
    unittest.main()
