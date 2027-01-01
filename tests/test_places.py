import json
import sys
import tempfile
import unittest
from pathlib import Path
from unittest import mock

ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / "search"))

import find
import places
from engine import Find


def row(target, claim, where):
    return {"target": target, "claim": claim, "program": {"steps": []}, **({"places": where} if where else {})}


class PlacesTest(unittest.TestCase):
    rows = [row("step:thing", 9e9, {"hash": 0.6, "sign": 0.4}), row("call:clear", 3e9, {"hash": 0.5, "copy": 0.5}), row("call:thing", 2e9, {"sort": 1.0}), row("step:thing+Sort", 5e7, {"sort": 0.7, "copy": 0.3}), row("call:old", 4e8, None)]

    def test_what_is_alike_by_half_is_one_cause_and_the_most_expensive_comes_first(self):
        found = places.causes(places.labelled(self.rows))
        self.assertEqual([[r["target"] for *_, r in c] for c in found], [["step:thing", "call:clear"], ["call:thing", "step:thing+Sort"]])
        self.assertEqual(len(places.causes(places.labelled(self.rows, places.CAUSE_COST))[1]), 1)
        lines = "\n".join(places.listed(self.rows)).splitlines()
        self.assertEqual(len(lines), 4)
        self.assertIn("in 1 more: call:clear 3e+09", lines[1])

    def test_places_become_shares_of_functions(self):
        with mock.patch.object(places, "names", lambda exe: ([100, 200, 300, 400], ["first", "second", "third", "padloper::Meter::into"])):
            got = places.shares({"100": 300, "199": 200, "200": 300, "malloc": 190, "350": 9, "300": 1, "401": 500}, "worker")
        self.assertEqual(got, {"first": 0.5, "second": 0.3, "malloc": 0.19, "third": 0.01})
        self.assertEqual(places.told({"a::f<b<c> >": 0.3, "a::f<int>": 0.3, "(anonymous namespace)::g": 0.4}), "a::f 60%, g 40%")

    def test_causes_are_counted_over_several_results(self):
        with tempfile.TemporaryDirectory() as d, mock.patch("builtins.print") as out:
            for n, l in enumerate((self.rows, self.rows[:2])):
                (Path(d) / f"{n}.json").write_text(json.dumps({"results": l}))
            with mock.patch.object(sys, "argv", ["places.py", f"{d}/0.json", f"{d}/1.json"]):
                places.main()
        lines = [c.args[0] for c in out.call_args_list]
        self.assertIn("in 2 of 2, 2 targets", lines[0])
        self.assertTrue(lines[2].startswith("2 of 2 causes") and lines[2].endswith("1 results without a label"))
        self.assertTrue(lines[3].startswith("1 of 2 causes") and lines[3].endswith("1.json"))

    def test_finds_on_the_same_state_are_labelled_in_one_run(self):
        class Fake:
            budget, spent, jobs, folder, asked, lines = 1e12, 0, 4, Path("folder"), [], []

            def renew(self, exe):
                pass

            def map(self, f, jobs):
                return [f(j) for j in jobs]

            def log(self, line):
                self.lines.append(line)

            def ask(self, program, cap, limit, exe):
                self.asked.append((program, exe))
                return {"tries": [{"places": [{"5": 1} for _ in t["places"]]} for t in program["tries"]]}

        f = find.Finish.__new__(find.Finish)
        f.e = e = Fake()
        fill, last = {"c": "fill", "n": 9}, lambda n: {"c": "thing", "n": n}
        both = Find(9e8, 5e9, {"steps": [fill, last(1)]}, 1, 4e9, at=(1, 7))
        rows = [("thing+", both), ("Sort", both._replace(cost=3e7)), ("thing", Find(8e8, 5e9, {"steps": [fill, last(2)]}, 1, 4e9, at=(1, 3))), ("low", Find(5e6, 1e7, {"steps": [last(3)]}, at=(0, 0)))]
        with mock.patch.object(places, "names", lambda exe: ([1], [exe])):
            got = f.label(rows)
        self.assertEqual({t: w for (t, _), w in got.items()}, dict.fromkeys(("thing+", "Sort", "thing"), {"folder/worker_full": 1.0}))
        ((asked, exe),) = e.asked
        self.assertEqual((asked["steps"], exe), ([fill], "worker_full"))
        self.assertEqual([t["places"] for t in asked["tries"]], [[[0, 7, 300_000, ""], [0, 7, 300_000, "Sort"]], [[0, 3, 300_000, "thing"]]])
        self.assertTrue(e.lines[0].startswith("3 of 3 results have their places"))

    def test_programs_that_ran_out_of_time_have_no_places(self):
        class Fake:
            budget, spent, jobs, folder, lines = 1e12, 0, 4, Path("folder"), []
            renew, log = lambda self, exe: None, lambda self, line: self.lines.append(line)

            def map(self, f, jobs):
                return [f(j) for j in jobs]

            def ask(self, program, cap, limit, exe):
                return None if program["tries"][0]["max_ins"] > 1e11 else {"tries": [{"places": [{"5": 1} for _ in t["places"]]} for t in program["tries"]]}

        f = find.Finish.__new__(find.Finish)
        f.e = e = Fake()
        fill, last = {"c": "fill", "n": 9}, lambda n: {"c": "thing", "n": n}
        rows = [("slow", Find(9e10, 9.5e10, {"steps": [fill, last(1)]}, 1, 1e9, at=(1, 0))), ("fast", Find(8e8, 2e9, {"steps": [fill, last(2)]}, 1, 1e9, at=(1, 0)))]
        with mock.patch.object(places, "names", lambda exe: ([1], [exe])):
            got = f.label(rows)
        self.assertEqual([t for t, _ in got], ["fast"])
        self.assertTrue(e.lines[0].startswith("1 of 2 results have their places"))


if __name__ == "__main__":
    unittest.main()
