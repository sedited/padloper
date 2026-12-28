import sys
import unittest
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent.parent / "search"))
import raised
import shapes
import engine

OUTSIDE = {"sent": {"name": "bytes", "speed": 10**7}, "prices": [], "triggers": {"person": 0, "batch": 700}, "waits": [60, 3000, 86400]}


def Schema(raw):
    return engine.Schema({**OUTSIDE, **raw})

CALLS = [
    {"name": "make", "trigger": ["build"], "args": [{"name": "thing", "kind": "id", "of": "thing", "lo": 0, "hi": 999}, {"name": "parents", "kind": "list", "of": "thing", "lo": 0, "hi": 999, "max_len": 9}, {"name": "weight", "kind": "int", "lo": 1, "hi": 1000}, {"name": "fill", "kind": "choice", "options": ["a", "b"]}]},
    {"name": "old", "trigger": ["build"], "args": [{"name": "page", "kind": "id", "of": "page", "lo": 0, "hi": 99}, {"name": "things", "kind": "list", "of": "thing", "lo": 0, "hi": 999, "max_len": 64}]},
    {"name": "ask", "trigger": ["person"], "args": [{"name": "page", "kind": "id", "of": "page", "lo": 0, "hi": 99}, {"name": "depth", "kind": "int", "lo": 0, "hi": 11}]},
]


def schema():
    return Schema({"component": "test", "calls": CALLS, "limits": {}, "meters": []})


def follow(go, costs):
    asked = []
    try:
        form = next(go)
        while True:
            asked.append(form)
            form = go.send(costs(form))
    except StopIteration:
        return asked


class ShapesTest(unittest.TestCase):
    def test_ladder_has_both_limits_and_few_steps(self):
        self.assertEqual(shapes.ladder(1, 1000), [1, 3, 15, 62, 250, 1000])

    def test_objects_inside_objects_are_defined_first(self):
        s = shapes.Shapes(schema())
        chosen = {**s.plain("ask"), ("page", "things"): 3, ("thing", "weight"): 500, ("", "depth"): 5}
        steps = s.steps("ask", chosen, lambda q: 0)
        self.assertEqual([z["c"] for z in steps], ["make", "old", "ask"])
        self.assertEqual((steps[0]["n"], steps[0]["a"]["weight"], steps[1]["a"]["things"]["n"], steps[2]["a"]["depth"]), (3, 500, 3, 5))

    def searching(self, room):
        x = shapes.Search.__new__(shapes.Search)
        x.shapes, x.known, x.room = shapes.Shapes(schema()), {}, room
        small = x.shapes.plain("ask")
        x.known[x.name("ask", small)] = {"t": 10}
        return x, small

    def test_jump_stops_at_once_when_the_number_does_not_matter(self):
        x, small = self.searching({})
        self.assertLessEqual(len(follow(x.jump("ask", "t", small, [("thing", "weight")]), lambda form: 10)), 2)

    def test_jump_halves_down_to_what_a_hidden_limit_lets_through(self):
        x, small = self.searching({})
        asked = follow(x.jump("ask", "t", small, [("thing", "weight")]), lambda form: 10 * form["thing", "weight"] if form["thing", "weight"] <= 400 else 0)
        self.assertGreater(max(f["thing", "weight"] for f in asked if f["thing", "weight"] <= 400), 250)

    def test_jump_goes_to_where_the_room_ends(self):
        x, small = self.searching({})
        key = "thing", "weight"
        for w in range(1, 1001):
            x.room[x.name("ask", {**small, key: w})] = {"LIMIT": (w, 400)}
        asked = follow(x.jump("ask", "t", small, [key]), lambda form: 10 * form[key] if form[key] <= 400 else 0)
        self.assertEqual(max(f[key] for f in asked), 398)
        self.assertLessEqual(len(asked), 3)


class RaisedTest(unittest.TestCase):
    def test_a_loop_gives_what_stands_between_two_finishing_calls(self):
        c = lambda name, n=1: {"c": name, "a": {}, "n": n}
        self.assertEqual(raised.rounds_between([{"n": 4, "s": [c("push"), c("spend"), c("input")]}], {"spend"}), [[c("input"), c("push")]])
        self.assertEqual(raised.rounds_between([c("push"), c("spend"), c("input", 2)], {"spend"}), [[c("push")], [c("input", 2)]])

    def test_counters_stay_where_they_were_one_loop_deeper(self):
        steps = [{"n": 3, "s": [{"c": "sign", "a": {"key": {"b": 1, "k": [2]}, "type": 0}}]}]
        out = raised.deeper(steps)
        self.assertEqual(out[0]["s"][0]["a"], {"key": {"b": 1, "k": [0, 2]}, "type": 0})
        self.assertEqual(steps[0]["s"][0]["a"]["key"]["k"], [2])

    def test_value_is_the_cost_with_the_tightest_limit_full(self):
        x = raised.Raise.__new__(raised.Raise)
        step = {"ins": 50, "ret": 1, "room": {"SIZE": [10, 0, 100, 10], "CHECKS": [1, 0, 100, 1], "BUDGET": [-39, -100, 50, -39]}}
        self.assertEqual(x.value({"ok": True, "steps": [step]})[0], 500)
        self.assertEqual(x.value({"ok": True, "steps": [{**step, "ret": 0}]})[0], 0)


if __name__ == "__main__":
    unittest.main()
