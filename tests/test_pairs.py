import collections
import json
import sys
import tempfile
import types
import unittest
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "search"))
import pairs
import engine

OUTSIDE = {"sent": {"name": "bytes", "speed": 10**7}, "prices": [], "triggers": {"person": 0, "batch": 700}, "waits": [60, 3000, 86400]}


def Schema(raw):
    return engine.Schema({**OUTSIDE, **raw})


def arg(name, kind, of=None, lo=0, hi=1000, **more):
    return {"name": name, "kind": kind, "lo": lo, "hi": hi, **({"of": of} if of else {}), **more}


SCHEMA = Schema({"component": "toy", "meters": [], "calls": [
    {"name": "Add", "trigger": ["person"], "args": [arg("x", "id", "x"), arg("on", "list", "x", max_len=50), arg("size", "int", lo=1, hi=9)]},
    {"name": "Clear", "trigger": ["batch"], "args": [arg("xs", "list", "x", max_len=100)]},
    {"name": "Wait", "trigger": ["clock"], "args": [arg("s", "int")]},
    {"name": "Undo", "trigger": ["operator"], "args": [arg("x", "id", "x")]},
    {"name": "Work", "trigger": ["person"], "auto": True, "args": []}]})
STATE = [{"n": 5, "s": [{"n": 3, "s": [{"c": "Add", "a": {"x": {"k": [10, 1]}}}]}]}]


class PairsTest(unittest.TestCase):
    def forms(self, *more):
        return {f.name: f for f in pairs.forms(SCHEMA, pairs.ObjectNumbers(SCHEMA, STATE), collections.defaultdict(set), *more)}

    def test_the_numbers_of_a_state(self):
        o = pairs.ObjectNumbers(SCHEMA, STATE)
        self.assertEqual(o.used["x"], [10 * i + j for i in range(5) for j in range(3)])
        self.assertEqual((o.free["x"], o.groups("x", 100)["e"], o.groups("x", 100)["n"], o.all("x", 100)["e"]), (43, 10, 5, 1))
        self.assertEqual(pairs.ObjectNumbers.first_free([0, 5000], 1000), 1)
        self.assertEqual(pairs.ObjectNumbers.first_free(list(range(0, 1001, 3)), 1000), 1000)

    def test_the_forms_of_a_call(self):
        f = self.forms()
        self.assertEqual(f["Add (new, lists empty)"].args, {"x": 43, "on": [], "size": 1})
        self.assertEqual(f["Add size=9 (old)"].args, {"x": 0, "on": [1], "size": 9})
        self.assertEqual(f["Clear (new, xs one of each group)"].args, {"xs": {"b": 0, "k": [0], "n": 5, "e": 10}})
        self.assertIn("Undo (new)", f)
        self.assertNotIn("Work", {x.call for x in f.values()})

    def test_the_second_call_uses_what_the_first_one_made(self):
        f = self.forms(100, {"x": (43, 58)})
        self.assertEqual(f["Undo (the x just made)"].args, {"x": 58})
        self.assertEqual(f["Clear (new, xs all just made)"].args, {"xs": {"b": 43, "k": [0], "n": 16, "e": 1}})
        self.assertEqual(f["Add size=9 (new, on just made)"].args, {"x": 143, "on": [58], "size": 9})
        self.assertTrue(set(f["Add size=9 (new, on just made)"].keys) & {k for x in self.forms(100).values() for k in x.keys})

    def test_the_first_call_many_times(self):
        o, f = pairs.ObjectNumbers(SCHEMA, STATE), self.forms()
        (word, (step,)), = pairs.ways_to_repeat(SCHEMA, o, f["Add (new, lists empty)"])
        self.assertEqual((word, step["n"], step["s"][0]["a"]["x"]), ("16 times", 16, {"b": 43, "k": [1]}))
        self.assertEqual({w: pairs.count(s) for w, (s,) in pairs.ways_to_repeat(SCHEMA, o, f["Undo (old)"])}, {"16 times": 5, "for each object": 15})

    def test_a_pair_that_needs_the_operator_does_not_hide_the_one_that_does_not(self):
        p = pairs.PairsBehindState.__new__(pairs.PairsBehindState)
        p.s, p.best = SCHEMA, {}
        row = {"alone": 0, "alone_was": "skipped", "sent": 10, "a": "Clear (old) once", "b": "b", "steps": []}
        p.rows = [{**row, "target": t, "cost": c} for t, c in (("Undo+Work", 9000), ("Add+Work", 5000), ("Add+Work", 4000))]
        for rows in p.rows_for_table().values():
            self.assertEqual([(r["target"], r["cost"], r["operator"]) for r in rows], [("Undo+Work", 9000, True), ("Add+Work", 5000, False)])

    def test_nothing_more_is_asked_when_the_money_is_spent(self):
        class Paid:
            schema, spent, asked = SCHEMA, 0, 0

            def ask(self, program, cap, state):
                self.asked, self.spent = self.asked + 1, self.spent + 60
                return {"tries": [{"ok": True}] * len(program["tries"])}
        e = Paid()
        p = pairs.PairsBehindState(e, STATE, None, money=100, price=10, key="kept")
        self.assertEqual([p.tries(["x"]), p.tries(["x"]), p.tries(["x"])], [[{"ok": True}], [{"ok": True}], [{}]])
        self.assertEqual((e.asked, p.key), (2, "kept"))

    def crossed(self, states, money, dead=()):
        shares = []

        class Behind:
            def __init__(self, engine, steps, log, money, price, key):
                self.key = key
                shares.append((key, money))
                engine.spent += money / 2

            def run(self):
                return types.SimpleNamespace(tried=0 if self.key in dead else 5)
        real = pairs.PairsBehindState
        pairs.PairsBehindState = Behind
        self.addCleanup(setattr, pairs, "PairsBehindState", real)
        self.any_pairs = pairs.cross_states(types.SimpleNamespace(spent=0), [(frozenset(kind), [], price, key) for kind, price, key in states], money, None)
        return shares

    def test_each_state_gets_an_equal_share_of_what_is_left(self):
        self.assertEqual(self.crossed([("ab", 10, "a"), ("cd", 90, "expensive"), ("ef", 10, "b"), ("e", 1, "inside b"), ("c", 1, "inside expensive")], 300), [("a", 100), ("b", 250)])

    def test_a_state_where_nothing_runs_leaves_its_place_to_one_inside_of_it(self):
        self.assertEqual(self.crossed([("ab", 10, "dead"), ("cd", 10, "other"), ("a", 10, "inside")], 400, {"dead"}), [("dead", 200), ("other", 150), ("inside", 225)])
        self.assertTrue(self.any_pairs)

    def test_without_any_pair_every_call_has_to_be_tried_alone(self):
        self.crossed([("ab", 10, "one"), ("cd", 10, "two")], 400, {"one", "two"})
        self.assertFalse(self.any_pairs)
        self.assertEqual((self.crossed([], 400), self.any_pairs), ([], False))

    def test_free_numbers_of_a_small_kind_that_no_step_uses(self):
        self.assertEqual((pairs.ObjectNumbers.first_free([], 20), pairs.ObjectNumbers.first_free([0, 7], 20)), (0, 8))

    def test_one_of_each_call_after_the_other(self):
        self.assertEqual(pairs.in_turns(["a1", "a2", "a3", "b1", "c1", "c2"], lambda x: x[0]), ["a1", "b1", "c1", "a2", "c2", "a3"])

    def test_the_file_of_states(self):
        with tempfile.NamedTemporaryFile("w", suffix=".jsonl") as f:
            f.write("\n".join(json.dumps(d) for d in ({"fill": json.dumps(STATE[0]), "seeds": [1]}, {"fill": json.dumps(STATE)}, {"steps": STATE})))
            f.flush()
            self.assertEqual([steps for _, steps in pairs.read_states(f.name)], [STATE] * 3)


if __name__ == "__main__":
    unittest.main()
