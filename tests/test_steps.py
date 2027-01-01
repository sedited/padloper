import ast
import sys
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / "search"))

import engine
import steps

OUTSIDE = {"sent": {"name": "bytes", "speed": 10**7}, "prices": [], "triggers": {"person": 0, "batch": 700}, "waits": [60, 3000, 86400]}


def Schema(raw):
    return engine.Schema({**OUTSIDE, **raw})


class StepsTest(unittest.TestCase):
    def test_deeper_preserves_wrap_empty_semantics(self):
        s_with_k = {"c": "Op", "a": {"x": {"b": 1, "k": [2]}, "y": {"b": 3}}}
        self.assertEqual(steps.deeper(s_with_k, 0, wrap_empty=False)["a"], {"x": {"b": 1, "k": [0, 2]}, "y": {"b": 3}})
        self.assertEqual(steps.deeper(s_with_k, 0, wrap_empty=True)["a"], {"x": {"b": 1, "k": [0, 2]}, "y": {"b": 3, "k": [0]}})

    def test_objects_and_rename_work_on_nested_trees(self):
        s = Schema({"component": "nest", "meters": [], "limits": {}, "calls": [
            {"name": "Use", "trigger": ["person"], "args": [{"name": "x", "kind": "id", "of": "x", "lo": 0, "hi": 99}]},
        ]})
        tree = [{"n": 2, "s": [{"c": "Use", "a": {"x": 3}}, {"c": "Use", "a": {"x": 7}}]}]
        self.assertEqual(steps.objects(s, tree), [("x", 3), ("x", 7)])
        moved = steps.rename_objects(s, tree, lambda k, v: v + 10)
        self.assertEqual(steps.objects(s, moved), [("x", 13), ("x", 17)])

    def test_maker_shapes_and_probes_respect_format_bounds(self):
        s = Schema({"component": "gen", "meters": [], "limits": {}, "calls": [
            {"name": "Make", "trigger": ["build"], "args": [
                {"name": "id", "kind": "id", "of": "node", "lo": 0, "hi": 50},
                {"name": "parent", "kind": "id", "of": "node", "lo": 0, "hi": 50},
                {"name": "refs", "kind": "list", "of": "node", "lo": 0, "hi": 50, "max_len": 2},
                {"name": "tag", "kind": "int", "options": ["x", "y"]},
            ]},
            {"name": "Read", "trigger": ["person"], "args": [
                {"name": "id", "kind": "id", "of": "node", "lo": 5, "hi": 50},
                {"name": "refs", "kind": "list", "of": "node", "lo": 5, "hi": 50, "max_len": 2},
            ]},
        ]})
        shapes = steps.maker_shapes(s)
        self.assertTrue(all(a["parent"] == 0 for _, a in shapes))
        self.assertTrue(all(a["refs"]["b"] > 50 for _, a in shapes))
        self.assertTrue(any(a["tag"] == 1 for _, a in shapes))
        big = Schema({"component": "big", "meters": [], "limits": {}, "calls": [
            {"name": "Make", "trigger": ["build"], "args": [
                {"name": "id", "kind": "id", "of": "node", "lo": 0, "hi": 5 * 10**6},
                {"name": "refs", "kind": "list", "of": "node", "lo": 0, "hi": 5 * 10**6, "max_len": 2},
            ]},
        ]})
        self.assertTrue(all(a["refs"]["b"] > 5 * 10**6 for _, a in steps.maker_shapes(big)))
        probed = steps.probes(s)
        self.assertTrue(all(z["a"]["id"] == 5 and z["a"]["refs"]["n"] <= 2 for z in probed))

    def test_wait_steps_and_loop_key_handle_general_schemas(self):
        s = engine.Schema({
            **OUTSIDE, "triggers": {"slow": 60, "rarer": 600}, "component": "rare", "meters": [], "limits": {},
            "calls": [
                {"name": "Tick", "trigger": ["clock"], "args": []},
                {"name": "Work", "trigger": ["slow"], "args": []},
            ],
        })
        self.assertEqual(steps.wait_steps(s), [{"c": "Tick", "a": {}}])
        self.assertEqual(engine.loop_key(s, [{"c": "Work", "a": {}}], {"loop": {"paid": {}, "calls": {"Work": 10}}}), ("slow", "Work"))

    def test_strictly_acyclic_layer0_and_no_upward_loops_imports(self):
        search = ROOT / "search"
        names = {p.stem for p in search.glob("*.py")}
        deps = {}
        for p in search.glob("*.py"):
            tree = ast.parse(p.read_text())
            imps = set()
            for node in ast.walk(tree):
                if isinstance(node, ast.Import):
                    imps |= {a.name for a in node.names if a.name in names}
                elif isinstance(node, ast.ImportFrom) and node.module in names:
                    imps.add(node.module)
            deps[p.stem] = imps
        self.assertEqual(deps["steps"], set())
        for mod in ("engine", "take", "waiting", "combine", "pairs", "shapes", "fill", "transfer", "find"):
            self.assertNotIn("loops", deps[mod], f"{mod} must not import loops")

    def test_what_stands_before_a_call_is_told_from_all_steps(self):
        s = Schema({"component": "c", "meters": [], "limits": {}, "calls": [{"name": n, "trigger": [t], "args": []} for n, t in (("Add", "person"), ("Fill", "person"), ("Open", "operator"), ("Shut", "operator"), ("Tune", "setting"))]})
        one = lambda *names: [{"c": n, "a": {}} for n in names]
        group = {"n": 3, "s": one("Open", "Add")}
        twice = one("Add", "Open", "Add", "Fill")
        for program, call, at, want, marked in ((one("Open", "Fill", "Add"), "Add", 2, ["Open"], True), (one("Fill", "Add", "Open"), "Add", 1, [], False), (twice, "Add", 0, [], False), (twice, "Add", 2, ["Open"], True),
                                                ([group], "Add", 0, ["Open"], True), (one("Open", "Shut"), "Shut", 1, ["Open"], True), (one("Fill", "Open"), "Inner", 1, [], True), (one("Tune", "Add"), "Add", 1, ["Tune"], False), (one("Add"), "Add", 0, [], False)):
            self.assertEqual((steps.behind(s, program, call, at), steps.at_step(s, program, at)), (want, {"step": at, **({"operator": True} if marked else {})}))
        for program, cut, marked in ((one("Fill", "Add", "Open"), [1, 2], True), (one("Fill", "Open", "Add"), [1, 2], True), (one("Fill", "Add", "Add"), [1, 2], False), ([*one("Fill"), group], [1, 1], False), (one("Fill", "Tune"), [1, 1], False), (one("Fill", "Add"), [1, 2], False)):
            self.assertEqual((steps.pair_by_operator(s, program, cut), steps.labelled(s, {"what": "find", "target": "call:Inner", "program": {"steps": program}, "cut": cut}).get("operator", False)), (marked, marked))
        line = lambda what, program, **more: steps.labelled(s, {"what": what, "program": {"steps": program}, **more})
        self.assertEqual([(d.get("operator"), d.get("settings")) for d in (line("find", one("Tune", "Add"), target="call:Add"), line("find", one("Tune", "Open", "Add"), target="step:Add+Fill"), line("find", one("Tune", "Open", "Add"), target="step:Add+Fill", cut=[2, 2]), line("find", one("Fill", "Open", "Add"), target="call:Add", cut=[1, 2]), line("state", one("Open", "Fill")), line("state", one("Tune", "Fill")), line("loop", one("Open", "Add")), line("value", one("Open")))],
                         [(None, ["Tune"]), (None, ["Tune"]), (True, ["Tune"]), (True, None), (True, None), (None, ["Tune"]), (None, ["Open"]), (None, None)])


if __name__ == "__main__":
    unittest.main()
