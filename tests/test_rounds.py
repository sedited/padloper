import json
import sys
import tempfile
import unittest
from pathlib import Path
from types import SimpleNamespace

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "search"))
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

    def test_the_gain_of_a_job(self):
        self.assertEqual(take.doublings(self.m.add([find(4e8), find(2e6, "call:Small"), find(9e9, what="later")])), 3)
        self.assertEqual(take.doublings(self.m.add([find(8e8)])), 1)
        self.assertEqual(take.doublings(self.m.add([find(8e8, "step:Send+Add", a="Wait")])), 0)
        self.assertEqual(take.doublings(self.m.add([find(1.6e9, "step:Send+Add", a="Send")])), 1)

    def test_what_results_give(self):
        row = {"target": "step:Add+Work", "a": "Wait s=9 once", "operator": False, "program": {"steps": [1, 2, 3], "digest": "none"}, "cut": [1, 2], "price": 5}
        lines = take.lines_of_result({"results": [{**row, "claim": 7}, {**row, "claim": 0}], "later": [{**row, "cost": 9}]}, "here")
        self.assertEqual([(d["what"], d["cost"], d["a"], d["cut"]) for d in lines], [("find", 7, "Wait", [1, 2]), ("later", 9, "Wait", [1, 2])])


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


if __name__ == "__main__":
    unittest.main()
