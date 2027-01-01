import json
import subprocess
import sys
import tempfile
import unittest
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
from unittest import mock

ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / "search"))

import replay
import take


def step(name, v):
    return {"c": name, "a": {"v": v}, "n": 1}


class ReplayTest(unittest.TestCase):
    def test_verdict(self):
        self.assertEqual(replay.verdict(10000, 10100), "same")
        self.assertEqual(replay.verdict(10000, 12600), "SLOWER")
        self.assertEqual(replay.verdict(100, 4000), "same")
        self.assertEqual(replay.verdict(100, 6000), "SLOWER")
        self.assertEqual(replay.verdict(10000, 7000), "cheaper")
        self.assertEqual(replay.verdict(900, 700), "same")
        self.assertEqual(replay.verdict(10000, None), "ERROR")

    def test_cost(self):
        a = {"ok": True, "calls": {"X": {"max": 7}}, "loop": {"stable": True, "cost": 9}}
        self.assertEqual(replay.cost(a, "X"), 7)
        self.assertEqual(replay.cost(a, "Y"), 0)
        self.assertEqual(replay.cost(a, "loop"), 9)
        self.assertEqual(replay.cost({"ok": True, "calls": {}, "loop": {"stable": False, "cost": 9}}, "loop"), 0)
        self.assertIsNone(replay.cost({"ok": False}, "X"))

    def test_a_cost_that_differs_is_the_same_only_if_a_seed_gives_the_saved_one(self):
        def rows(*news):
            return [("p:1", {}, t, 10000, new, replay.verdict(10000, new)) for t, new in zip("XYZ", news)]

        def answers(x, y):
            asked = []

            def again(seed):
                asked.append(seed)
                return {"ok": True, "calls": {"X": {"max": x[seed]}, "Y": {"max": y[seed]}}}
            return again, asked

        again, asked = answers((20000, 10000, 20000), (7000, 7000, 10100))
        self.assertEqual([r[5] for r in replay.settled(rows(20000, 7000, 10100), again)], ["layout", "cheaper", "same"])
        self.assertEqual(asked, [0, 1, 2])
        again, asked = answers((9900, 10100, 20000), (0, 0, 0))
        self.assertEqual([r[5] for r in replay.settled(rows(20000), again)], ["SLOWER"])
        again, asked = answers((20000, 9999, 20000), (0, 0, 0))
        self.assertEqual([r[5] for r in replay.settled(rows(20000), again)], ["layout"])
        again, asked = answers((0, 0, 0), (0, 0, 0))
        self.assertEqual([r[5] for r in replay.settled(rows(10100, 10000), again)], ["same", "same"])
        self.assertEqual([r[5] for r in replay.settled(rows(None), again)], ["ERROR"])
        self.assertEqual(asked, [])

    def test_only_what_changed_since_its_last_clean_replay_is_run(self):
        with tempfile.TemporaryDirectory() as folder, mock.patch.object(replay, "place", lambda what: Path(folder)):
            dirs = {c: Path(folder) / c for c in "abc"}
            for c, d in dirs.items():
                d.mkdir()
                (d / "key").write_text(f"key of {c}")
                (Path(folder) / f"{c}.jsonl").write_text("one")
            row = lambda c, v: (f"{c}:1", {"component": c}, "Call", 1, 1, v)
            self.assertEqual(replay.changed(dirs), dirs)
            replay.remember(dirs, [row("a", "same"), row("b", "same"), row("b", "SLOWER"), row("c", "layout")])
            self.assertEqual(set(replay.changed(dirs)), {"b"})
            replay.remember(dirs, [row("b", "same")])
            self.assertEqual(replay.changed(dirs), {})
            (dirs["a"] / "key").write_text("another build")
            (Path(folder) / "c.jsonl").write_text("one more program")
            self.assertEqual(set(replay.changed(dirs)), {"a", "c"})
            replay.remember({"a": dirs["a"]}, [row("a", "ERROR")])
            self.assertEqual(set(replay.changed(dirs)), {"a", "c"})

    def test_a_saved_program_keeps_the_search_it_came_from(self):
        self.assertEqual(json.loads(replay.text([{"component": "c", "from": "a, seed 1", "costs": {"X": 1}, "program": {}}])), {"costs": {"X": 1}, "from": "a, seed 1", "program": {}})
        self.assertTrue(json.loads(replay.text([{"component": "c", "operator": True, "costs": {"X": 1}, "program": {}}]))["operator"])
        self.assertNotIn("from", json.loads(replay.text([{"component": "c", "costs": {"X": 1}, "program": {}}])))

    def taken(self, saved, loops=(), finds=(), busy=None, said=1, again=0):
        # A program is one step Go with a value: a loop costs that much for each byte, a single run costs that much. Twice costs less if it begins later.
        with tempfile.TemporaryDirectory() as folder:
            schema = {"sent": {"name": "bytes", "speed": 10**7}, "prices": [{"name": "toll"}], "triggers": {"person": 0, "batch": 700}, "waits": [60, 3000, 86400], "component": "toy", "calls": [{"name": n, "trigger": ["person"], "args": [{"name": "v", "kind": "int", "lo": 0, "hi": 1 << 40}]} for n in ("Go", "Run", "Twice", "Late")] + [{"name": "Rare", "trigger": ["batch"], "args": []}, {"name": "Wait", "trigger": ["clock"], "args": [{"name": "s", "kind": "int", "lo": 0, "hi": 1 << 40}]}], "limits": {}, "meters": []}
            (Path(folder) / "schema.json").write_text(json.dumps(schema))
            t = take.Take("toy", Path(folder), saved)

        def ask(program):
            first, last = program["steps"][0], program["steps"][-1]
            n, v = last["c"], last["a"]["v"]
            ins = v // 2 if n == "Twice" and "s" in first else v
            loop = {k: [x] * 30 for k, x in (("ins", ins), ("sent", 1), ("waited", 0), ("meters", [1]), ("shape", ""))}
            if n == "Twice" and v % 2:
                loop.update(ins=[2 * v, 0] * 15, shape=["a", "b"] * 15)
            return {"odd": 0, "calls": {n: {"max": v}}, "steps": [{"ins": v, "sent": 10 ** 6}],
                    "loop": {**loop, "paid": {"toll": [0] * 30}, "calls": {n: ins}, "cost": ins, "stable": n not in ("Twice", "Late") or "s" in first}}
        t.ask, t.replayed = ask, lambda d: {k: v + again for k, v in d["costs"].items()}
        with ThreadPoolExecutor(1) as pool:
            t.take_finds([{"from": "f", "target": n if ":" in n else "call:" + n, "claim": v, "program": {"steps": [step(n.split(":")[-1], v)]}} for n, v in finds], pool, t.take_loops([{"from": "l", "list": "per_second" if busy else "per_byte", "who": "person", "call": n, "per_byte": v * said, "per_second": 3e9 * (busy or 0), "program": {"steps": [step(n, v)], "loop": {"from": 0, "to": 0}}} for n, v in loops], pool))
        return t

    def test_a_loop_is_taken_if_it_is_clearly_more_expensive_or_the_best(self):
        def saved(n, v):
            return {"costs": {"loop": v}, "program": {"steps": [step(n, v)], "loop": {"from": 0, "to": 0, "rounds": 4}}}

        def left(*loops, old=(("Go", 10000), ("Run", 5000))):
            t = self.taken([saved(*x) for x in old], loops)
            return sorted((d["program"]["steps"][-1]["c"], d["costs"]["loop"], d.get("from")) for d in t.saved)
        go, run = ("Go", 10000, None), ("Run", 5000, None)
        self.assertEqual(left(("Go", 10100)), [("Go", 10100, "l"), run])
        self.assertEqual(left(("Run", 5400)), [go, run])
        self.assertEqual(left(("Run", 5600)), [go, ("Run", 5600, "l")])
        self.assertEqual(left(("Go", 9000), ("Late", 8000)), [go, run])
        self.assertEqual(left(("Late", 9500)), [go, ("Late", 9500, "l"), run])
        self.assertEqual(left(("Go", 10000)), [go, run])

    def test_a_loop_that_begins_later_is_taken_only_if_it_costs_as_much(self):
        t = self.taken([], [("Late", 9000), ("Twice", 9000)])
        self.assertEqual([(d["program"]["loop"]["from"], len(d["program"]["steps"])) for d in t.saved], [(1, 2)])
        self.assertEqual([gone for *_, gone in t.told], [None, 0])

    def test_a_loop_that_does_not_hold_what_its_row_says_is_left_out(self):
        self.assertEqual([len(self.taken([], [("Go", 9000)], said=said).saved) for said in (1, 1.2, 2)], [1, 1, 0])

    def test_the_costs_that_are_saved_are_those_of_the_replay(self):
        self.assertEqual([d["costs"] for d in self.taken([], [("Go", 900)], [("Run", 200000)], again=7).saved], [{"loop": 907}, {"Run": 200007}])

    def test_only_the_best_saved_loop_of_a_call_is_replaced(self):
        saved = [{"costs": {"loop": v}, "program": {"steps": [step("Go", v)], "loop": {"from": 0, "to": 0, "rounds": 4}}} for v in (100, 300, 200)]
        self.assertEqual(sorted(d["costs"]["loop"] for d in self.taken(saved, [("Go", 900)]).saved), [100, 200, 900])

    def test_a_loop_over_several_rounds_counts_with_their_mean(self):
        t = self.taken([])
        self.assertEqual(t.loop({"steps": [step("Twice", 9001)], "loop": {"from": 0, "to": 0}}).rates[0], 9001)

    def test_a_single_program_is_taken_if_its_call_is_a_quarter_more_expensive(self):
        old = [{"costs": {"Go": 10 ** 6}, "program": {"steps": [step("Go", 10 ** 6)]}}]
        for v, expected in ((1200000, [10 ** 6]), (1300000, [1300000])):
            self.assertEqual([d["costs"]["Go"] for d in self.taken(old, finds=[("Go", v)]).saved], expected)
        self.assertEqual([d["costs"] for d in self.taken(old, finds=[("Run", 200000), ("Run", 190000), ("Run", 90000)]).saved], [{"Go": 10 ** 6}, {"Run": 200000}])

    def test_a_whole_input_is_taken_if_it_is_clearly_more_expensive_for_its_weight_than_every_loop(self):
        saved = [{"costs": {"loop": 100}, "program": {"steps": [step("Go", 100)], "loop": {"from": 0, "to": 0, "rounds": 4}}}]
        for v, expected in ((105 * 10 ** 6, 1), (120 * 10 ** 6, 2)):
            self.assertEqual(len(self.taken(saved, finds=[("step:Run", v)]).saved), expected)

    def test_a_loop_that_keeps_the_component_busy_counts_from_half_of_the_time(self):
        for busy, expected in ((0.4, 0), (0.6, 1)):
            self.assertEqual(len(self.taken([], [("Go", 9000)], busy=busy).saved), expected)

    def test_the_clock_is_shortened_only_if_the_cost_stays(self):
        for needs, expected in ((0, 60), (50, 60), (61, 3000), (3000, 3000), (5000, 9000)):
            t = self.taken([])
            wait, go = {"c": "Wait", "a": {"s": 9000}, "n": 2}, step("Go", 10 ** 6)
            t.expensive_calls = lambda steps: {"Go": 10 ** 6, "Run": 9 * 10 ** 6} if steps[0]["a"]["s"] >= needs else {"Go": 9 * 10 ** 5, "Run": 9 * 10 ** 6}
            with ThreadPoolExecutor(1) as pool:
                t.take_finds([{"from": "f", "target": "call:Go", "claim": 10 ** 6, "program": {"steps": [wait, go]}}], pool, 1e9)
            self.assertEqual([d["program"]["steps"][0]["a"]["s"] for d in t.saved], [expected])
            self.assertEqual(wait["a"]["s"], 9000)

    def test_a_program_that_takes_weeks_or_idle_days_is_listed_and_not_taken(self):
        rare = lambda n: {"n": n // 2, "s": [{"c": "Rare", "a": {}, "n": 2}, step("Go", 1)]}
        for first, taken in ((rare(864), 1), (rare(866), 0), ({"c": "Wait", "a": {"s": 86400}, "n": 1}, 1), ({"c": "Wait", "a": {"s": 86400}, "n": 2}, 0)):
            t = self.taken([])
            t.expensive_calls = lambda steps: {"Go": 10 ** 6} if steps[0] == first else {}
            with ThreadPoolExecutor(1) as pool:
                t.take_finds([{"from": "f", "target": "call:Go", "claim": 10 ** 6, "program": {"steps": [first, step("Go", 10 ** 6)]}}], pool, 1e9)
            self.assertEqual((len(t.saved), len(t.told), t.told[0][2] is None), (taken, 1, not taken))

    def test_what_needs_a_call_of_the_operator_is_taken_beside_the_rest(self):
        t = self.taken([])
        raw = {**t.s.raw, "calls": [*t.s.raw["calls"], {"name": "Open", "trigger": ["operator"], "args": []}]}
        t.s, opened, costs = take.Schema(raw), {"c": "Open", "a": {}}, {"loop": 300}

        def ask(program, plain=t.ask):
            return {**plain(program), "steps": [{"ins": z["a"].get("v", 9 ** 9) * (1 if opened in program["steps"] else 0.5), "sent": 10 ** 6 * ("v" in z["a"])} for z in program["steps"]]}
        t.ask, t.replayed = ask, lambda d: d["costs"]
        t.saved = [{"costs": costs, "program": {"steps": [step("Go", 300)], "loop": {"from": 0, "to": 0, "rounds": 4}}}]
        row = lambda v, *front, **more: {"from": "l", "list": "per_byte", "who": "person", "call": "Go", "per_byte": v, "per_second": 0, "program": {"steps": [*front, step("Go", v)], "loop": {"from": len(front), "to": len(front)}}, **more}
        with ThreadPoolExecutor(1) as pool:
            dense = t.take_loops([row(9000, opened, settings=["Open"]), row(200)], pool)
            self.assertEqual(dense, 300)
            self.assertEqual([(len(d["program"]["steps"]), d["costs"]["loop"]) for d in t.saved], [(1, 300), (2, 9000)])
            t.take_finds([{"from": "f", "target": "step:Go", "claim": 10 ** 6, "program": {"steps": [*front, step("Go", v)]}} for front, v in (([opened], 2 * 10 ** 8), ([], 4 * 10 ** 8))], pool, dense)
            self.assertEqual([d["program"]["steps"][0]["c"] for d in t.saved[2:]], ["Open"])
            t.expensive_calls = lambda steps: {"Go": steps[-1]["a"]["v"]}
            t.take_finds([{"from": "f", "target": "call:Go", "claim": v, "program": {"steps": [*front, step("Go", v)]}, **more} for front, v, more in (([opened], 9 * 10 ** 8, {"operator": True}), ([], 10 ** 6, {}))], pool, 1e9)
        self.assertEqual([(d["costs"], d.get("operator")) for d in t.saved[2:]], [({"Go": 9 * 10 ** 8}, True), ({"Go": 10 ** 6}, None)])

    def test_the_component_of_a_result(self):
        known = ("store", "store_small", "sort_all_down")
        for path, data, expected in (("x/store/1.json", {"component": "store_small"}, "store_small"), ("x/1.json", [{"component": "store"}], "store"), ("loops/sort_all_down.1.json", [{}], "sort_all_down"),
                                     ("out/store_small/store.json", [], "store_small"), ("a/b.json", [{}], None), ("store/1.json", [{"component": "store"}, {"component": "store_small"}], None)):
            self.assertEqual(take.component(path, data, known), expected)

    def test_the_branch_leaves_everything_else_as_it_is(self):
        with tempfile.TemporaryDirectory() as folder:
            def git(*args):
                return subprocess.run(["git", "-C", folder, "-c", "user.name=a", "-c", "user.email=a@b", *args], check=True, capture_output=True, text=True).stdout.strip()
            git("init", "-q", "-b", "main")
            git("config", "user.name", "a")
            git("config", "user.email", "a@b")
            for name in ("one", "two"):
                (Path(folder) / name).write_text("old\n")
            git("add", "-A")
            git("commit", "-qm", "first")
            before = git("rev-parse", "HEAD")
            take.branch(folder, "review", {"one": "new\n"}, "why\n")
            self.assertEqual((git("rev-parse", "HEAD"), git("status", "--porcelain"), git("branch", "--show-current")), (before, "", "main"))
            self.assertEqual((git("show", "review:one"), git("show", "review:two"), git("rev-parse", "review^"), git("log", "-1", "--format=%s", "review")), ("new", "old", before, "why"))
            with self.assertRaises(subprocess.CalledProcessError):
                take.branch(folder, "review", {"one": "other\n"}, "why\n")


if __name__ == "__main__":
    unittest.main()
