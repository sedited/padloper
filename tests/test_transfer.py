import json
import math
import sys
import tempfile
import time
import unittest
from concurrent.futures import ThreadPoolExecutor
from unittest import mock
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / "search"))

import measure
import transfer
import engine
from engine import Engine, Find

OUTSIDE = {"sent": {"name": "bytes", "speed": 10**7}, "prices": [], "triggers": {"person": 0, "batch": 700}, "waits": [60, 3000, 86400]}


def Schema(raw):
    return engine.Schema({**OUTSIDE, **raw})

THING = {"name": "thing", "kind": "id", "of": "thing", "lo": 0, "hi": 999}
OLD = {"name": "parents", "kind": "list", "of": "thing", "lo": 0, "hi": 999, "max_len": 9}
SIZE, WAIT = ({"name": n, "kind": "int", "lo": 0, "hi": hi} for n, hi in (("size", 50), ("s", 70)))
FILL = {"name": "fill", "kind": "choice", "options": ["a", "b"]}


def schema(component, calls):
    return Schema({"component": component, "calls": [{"name": n, "trigger": [t], "args": args} for n, t, args in calls], "limits": {}, "meters": [{"name": "many", "max": 100}, {"name": "waiting", "max": None}]})


INNER = schema("inner", [("Add", "person", [THING, OLD, SIZE, {**FILL, "options": ["a", "b", "c"]}]), ("Wait", "clock", [WAIT]), ("Look", "operator", [THING]), ("Undo", "batch", [{"name": "depth", "kind": "int", "lo": 1, "hi": 6}])])
OUTER = schema("outer", [("send", "person", [THING, OLD, {"name": "type", "kind": "choice", "options": ["x", "y"]}, SIZE, FILL]), ("again", "person", [THING]), ("time", "clock", [WAIT])])


class TransferTest(unittest.TestCase):
    def test_calls_correspond_by_their_arguments(self):
        self.assertEqual(transfer.pairs(INNER, OUTER), {"Add": "send", "Wait": "time"})
        plain = schema("plain", [("put", "person", [THING, OLD, SIZE]), ("other", "person", [THING, SIZE, FILL]), ("choose", "person", [FILL])])
        self.assertEqual(transfer.pairs(INNER, plain), {"Add": "put"})

    def test_a_number_that_the_other_lacks_is_left_out_if_more_than_twice_as_much_is_shared(self):
        number = lambda n: {**SIZE, "name": n}
        inner = schema("more", [("Add", "person", [THING, OLD, SIZE, number("at")]), ("Ask", "person", [THING, SIZE, number("at")]), ("Two", "person", [THING, OLD, SIZE, number("at"), number("by")])])
        self.assertEqual(transfer.pairs(inner, OUTER), {"Add": "send"})
        self.assertEqual(transfer.carried([{"c": "Add", "a": {"thing": 1, "size": 3, "at": 7}}], {"Add": "send"}, OUTER), [{"c": "send", "a": {"thing": 1, "size": 3}}])

    def test_states_that_promise_most_over_what_is_known_come_first_and_parts_take_turns(self):
        part = lambda n: {"name": n, "trigger": [], "args": [], "auto": True}
        with_parts = lambda s: Schema({**s.raw, "calls": [*s.raw["calls"], part("sort"), part("store")]})
        find = lambda target, cost: {"what": "find", "target": target, "cost": cost}
        groups = [[find("call:Look", 9e10)], [{"what": "state"}, find("step:Add+sort", 8e9)], [find("call:sort", 7e9)], [find("call:Add", 5e9)], [find("time:store", 9e9), find("call:store", 1e9)]]
        got = transfer.most_promising(groups, with_parts(INNER), with_parts(OUTER), [find("call:sort", 1e8), find("step:send", 4e9), find("step:time+store", 2e7)])
        self.assertEqual([groups.index(l) for l in got], [1, 4, 3, 0, 2])

    def test_a_group_that_leaves_no_state_takes_no_place(self):
        find = lambda n, *steps: {"what": "find", "n": n, "target": "call:Add", "cost": 1e9, "program": {"steps": [*steps]}}
        add, many = {"c": "Add", "a": {"thing": 1}, "n": 1}, {"c": "Add", "a": {"thing": {"k": [1]}}, "n": 300}
        groups = [[find(1, add)], [find(2, many, add)], [{"what": "state", "n": 3, "program": {"steps": [many]}}, find(4, many, add)], [find(5, {"c": "Look", "a": {"thing": 1}, "n": 300}, add)], [find(6, {**many, "n": 990}, add)]]
        known = {}
        self.assertEqual([l[0]["n"] for l in transfer.with_states(groups, INNER, OUTER, known)], [2, 3])
        self.assertEqual(known, {1: False, 2: True, 3: True, 5: False, 6: False})
        self.assertEqual(transfer.with_states(groups[:2], None, None, known), [groups[1]])

    def test_a_call_that_defines_is_followed_by_one_that_sends(self):
        person = {"name": "person", "kind": "id", "of": "person", "lo": 0, "hi": 9}
        wide = schema("wide", [("define", "build", [THING, OLD, SIZE]), ("thing", "person", [person, THING]), ("ask", "person", [person, OLD]), ("mode", "person", [FILL]), ("found", "person", [person, THING, WAIT])])
        inner = schema("low", [("Add", "person", [THING, OLD, SIZE]), ("Set", "person", [SIZE, FILL])])
        ways = transfer.pairs(inner, wide)
        self.assertEqual(ways, {"Add": "define"})
        add = {"thing": {"b": 1, "k": [64, 1]}, "size": 3}
        got = transfer.carried([{"n": 5, "s": [{"c": "Add", "a": add, "n": 7}]}, {"c": "Add", "a": {"thing": 9}}], ways, wide)
        self.assertEqual(got, [{"n": 5, "s": [{"n": 7, "s": [{"c": "define", "a": add}, {"c": "thing", "a": {"thing": add["thing"]}}]}]}, {"n": 1, "s": [{"c": "define", "a": {"thing": 9}}, {"c": "thing", "a": {"thing": 9}}]}])
        self.assertEqual(transfer.sizes(wide, got), {"thing": (64 * 4 + 1 + 6 + 1, 64)})

    def test_steps_become_calls_of_the_outer_component(self):
        add = {"c": "Add", "a": {"thing": {"k": [8, 1]}, "parents": {"k": [8], "n": 1}, "size": {"b": 3, "k": [1]}, "fill": 2}, "n": 7}
        steps = [{"n": 5, "s": [add, {"c": "Look", "a": {"thing": 1}}]}, {"n": 2, "s": [{"c": "Undo", "a": {"depth": 1}}]}, {"c": "Wait", "a": {"s": 60}, "n": 1}]
        got = transfer.carried(steps, transfer.pairs(INNER, OUTER), OUTER)
        self.assertEqual(got, [{"n": 5, "s": [{"c": "send", "a": {**add["a"], "fill": 1}, "n": 7}]}, {"c": "time", "a": {"s": 60}, "n": 1}])

    def test_the_last_call_is_not_part_of_the_state(self):
        one, many = {"c": "Add", "a": {}}, {"c": "Add", "a": {}, "n": 3}
        self.assertEqual([transfer.before(s) for s in ([many, one], [one, many], [{"n": 1, "s": [one]}], [])], [[many], [one, many], [{"n": 1, "s": [one]}], []])

    def test_a_find_says_which_steps_led_to_its_expensive_one(self):
        one, many = {"c": "Add", "a": {}}, {"c": "Add", "a": {}, "n": 3}
        answer = {"spent": 70, "steps": [{"meters": {"many": i}} for i in range(3)]}
        for steps, at, want in (([many, one, one], 1, (1, 0)), ([many, one, one], 2, (2, 1)), ([many, many, one], 1, (2, 1)), ([many, one, one], 0, (1, 0))):
            self.assertEqual(measure.prior(answer, {"steps": steps}, at), {"steps": want[0], "meters": {"many": want[1]}, "spent": 70})
        self.assertIsNone(measure.prior(answer, {"steps": [one, one, one]}, 0))

    def test_sizes_count_the_objects_and_see_groups(self):
        send = lambda n, **a: {"c": "send", "a": a, "n": n}
        self.assertEqual(transfer.sizes(OUTER, [{"n": 5, "s": [send(1, thing={"k": [8, 1]}), send(7, thing={"b": 1, "k": [8, 1]}, parents={"k": [8], "n": 1})]}]), {"thing": (40, 8)})
        self.assertEqual(transfer.sizes(OUTER, [send(30, thing={"k": [1]}, parents={"b": 4, "n": 3, "e": 5}), send(1, thing={"k": [1], "m": 9}, parents=[31])]), {"thing": (32, 1)})

    def test_expensive_finds_come_first_and_the_same_fill_levels_only_once(self):
        row = lambda claim, name, spent=9, **meters: (claim, spent, [{"c": name}], meters)
        rows = [row(50, "full", many=100), row(90, "expensive", many=60, waiting=40), row(80, "alike", many=60, waiting=41), row(70, "cheap", many=1), row(60, "more", many=60, waiting=90), row(95, "few", other=1), row(4, "others", other=900, many=1), (5, None, [{"c": "unknown"}], None)]
        got = transfer.wanted(rows, transfer.highest([{"many": 100}]))
        self.assertEqual([s[0]["c"] for _, s, _ in got], ["expensive", "more", "others", "unknown"])

    def test_every_call_is_tried_with_new_and_old_objects_and_after_a_wait(self):
        got = transfer.tries(OUTER, {"thing": (40, 8)})
        last = [(s[-1]["c"], s[-1]["a"].get("thing"), len(s)) for s in got]
        for want in (("send", 40, 1), ("send", 0, 1), ("send", 40, 2), ("again", 0, 1), ("time", None, 1)):
            self.assertIn(want, last)
        self.assertNotIn(("time", None, 2), last)
        self.assertTrue(any(s[-1]["a"].get("size") == 50 for s in got))

    def test_a_new_object_is_defined_before_it_is_sent(self):
        s = schema("outer", [("make", "build", [THING, OLD, SIZE, FILL]), ("send", "person", [THING, SIZE]), ("time", "clock", [WAIT])])
        expensive = [{"c": "send", "a": {"thing": 7}}]
        got = transfer.tries(s, {"thing": (40, 8)}, [expensive])
        self.assertEqual(got[0], expensive)
        both = [t for t in got if t[0]["c"] == "make"]
        self.assertEqual({(t[0]["a"]["thing"], len(t), t[1]["c"], t[1]["a"]["thing"]) for t in both}, {(40, 2, "send", 40)})
        self.assertEqual([(t[0]["a"]["size"], t[0]["a"]["fill"], t[0]["a"]["parents"]["n"]) for t in both], [(0, 0, 1), (0, 0, 4), (50, 0, 1), (0, 1, 1)])

    def test_the_expensive_step_of_every_find_with_the_same_state_is_tried_on_it(self):
        class Aside:
            budget, schema, best, asked = 1e12, OUTER, {}, []

            def ask(self, program, cap, state):
                self.asked.append(program["tries"])

            def log(self, line):
                pass

        add = lambda size, n=1: {"c": "Add", "a": {"thing": 0, "size": size}, "n": n}
        with tempfile.TemporaryDirectory() as d:
            (Path(d) / "inner").mkdir()
            (Path(d) / "inner" / "schema.json").write_text(json.dumps(INNER.raw))
            f = Path(d) / "finds.json"
            f.write_text(json.dumps({"component": "inner", "results": [{"claim": 9, "program": {"steps": [add(1, 2), last]}, "measured": {"state": {"steps": 1, "meters": {"many": 9}, "spent": 5}}} for last in (add(7), {"c": "Look", "a": {"thing": 0}}, add(8), add(7))]}))
            e = Aside()
            e.folder = Path(d) / "outer"
            transfer.states(e, [f], [])
        self.assertEqual([[z["a"].get("size") for z in t["steps"]] for t in e.asked[0][:2]], [[7], [8]])
        self.assertEqual(len(e.asked[0]), 2 + len(transfer.tries(OUTER, {"thing": (1, 1)})))

    def test_a_try_ends_with_the_call_that_carries_it_out(self):
        s = Schema({**OUTER.raw, "calls": [*OUTER.raw["calls"], {"name": "run", "trigger": ["person"], "args": [], "finish": True}]})
        ends = {tuple(z["c"] for z in t if z["c"] != "time") for t in transfer.tries(s, {"thing": (40, 8)})}
        self.assertEqual(ends, {("send", "run"), ("again", "run"), ("run",)})

    def test_a_part_of_a_call_that_is_known_is_nothing_new(self):
        class Known:
            budget, schema, lines, finds, folder = 1000, OUTER, [], Engine.finds, Path()
            best = {(t, odd): [Find(cost, 1, None)] for t, odd, cost in (("send+Rest", False, 9e9), ("send+Check", False, 5e8), ("send+Rare", True, 9e9))}

            def __init__(self, rare):
                self.rare = rare

            def ask(self, program, cap, state=None):
                parts = {"Check": {"max": 5e8, "max_step": 0, "max_at": 0}, "Rare": {"max": self.rare, "max_step": 0, "max_at": 0}}
                return {"ok": True, "odd": 0, "setup": 10, "spent": 20, "meters": {"many": 1}, "tries": [{"ok": True, "odd": 0, "calls": {}, "whole": {"send": parts}} for _ in program["tries"]]}

            def log(self, line):
                self.lines.append(line)

        with tempfile.TemporaryDirectory() as d:
            (Path(d) / "inner").mkdir()
            (Path(d) / "inner" / "schema.json").write_text(json.dumps(INNER.raw))
            f = Path(d) / "finds.json"
            f.write_text(json.dumps({"component": "inner", "results": [{"claim": 9, "program": {"steps": [{"c": "Add", "a": {"thing": 0, "size": 1}, "n": 2}]}, "measured": {"state": {"steps": 1, "meters": {"waiting": 9}, "spent": 5}}}]}))
            for rare, kept in ((1e6, []), (3e8, [0])):
                Known.folder = Path(d) / "outer"
                self.assertEqual(transfer.states(Known(rare), [f], [])[1], kept)

    def test_finds_set_aside_are_known_too(self):
        class Aside:
            budget, schema, best = 1e12, OUTER, {("send+Part", False): [Find(3e7, 0, None)]}

            def ask(self, program, cap, state):
                tries = [{"ok": True, "odd": 0, "calls": {"send": {"max": 9e8, "max_step": 0, "max_at": 0}}} for _ in program["tries"]]
                return {"ok": True, "odd": 0, "setup": 10, "spent": 20, "meters": {}, "tries": tries}

            def log(self, line):
                pass

        with tempfile.TemporaryDirectory() as d:
            (Path(d) / "inner").mkdir()
            (Path(d) / "inner" / "schema.json").write_text(json.dumps(INNER.raw))
            f = Path(d) / "finds.json"
            f.write_text(json.dumps({"component": "inner", "results": [{"claim": 9, "program": {"steps": [{"c": "Add", "a": {"thing": 0, "size": 1}, "n": 2}, {"c": "Look", "a": {"thing": 0}}]}}]}))
            e = Aside()
            e.folder = Path(d) / "outer"
            for known, kept in (({}, [0]), ({("send", False): [Find(8e9, 0, None)]}, []), ({("send", True): [Find(8e9, 0, None)]}, [0])):
                self.assertEqual(transfer.states(e, [f], [], known)[1], kept)

    def test_a_dense_value_gets_to_the_program_that_answers_to_it(self):
        plain = lambda name, kind="person", args=(): (name, kind, [*args])
        s = schema("outer", [plain("put", args=[{"name": "v", "kind": "list", "of": "int", "lo": 0, "hi": 9, "max_len": 9}]), plain("fill"), plain("do"), plain("undo")])
        value = lambda maker, ins: (ins / 1e3, ins, {"c": "put", "a": {"v": {"made_by": maker, "program": {}, "at": ins}}})

        class Engine:
            budget, jobs, schema, spent, seen = 1e12, 1, s, 0, 0
            log, finds, map = lambda self, line: None, lambda self: {}, lambda self, f, items: [f(x) for x in items]

            def ask(self, program, cap):
                each, done, calls, steps = 0, 0, {}, []
                for i, z in enumerate(program["steps"]):
                    n = z.get("n", 1)
                    if z["c"] == "put":
                        each = z["a"]["v"]["at"]
                    cost = {"put": 0, "fill": n * (2e5 + each), "do": 1e6, "undo": done * each + 1}[z["c"]]
                    done = n * (z["c"] == "do")
                    calls[z["c"]] = {"max": min(cost / n, cap), "max_step": i, "max_at": 0}
                    steps.append({"ins": cost, "sent": 1})
                spent = min(cap, sum(z["ins"] for z in steps))
                self.spent += spent
                self.seen = max(self.seen, calls.get("undo", {"max": 0})["max"] if spent < cap else 0)
                tries = [{"ok": True, "steps": [{"ins": 1, "sent": 1}], "spent": 1, "calls": {}} for _ in program.get("tries", ())]
                return {"ok": True, "odd": 0, "spent": spent, "calls": calls, "steps": steps, "tries": tries}

        find = lambda target, cost, *steps: {"what": "find", "target": target, "cost": cost, "program": {"steps": [{"c": c, "a": {}, "n": n} for c, n in steps]}}
        known = [find("call:fill", 2e8 - i, ("fill", 30000 + i), ("do", 1)) for i in range(20)] + [find("call:undo", 3e6, ("do", 400), ("undo", 1))]
        has_one = {**known[-1], "program": {"steps": [value("a", 5)[2], *known[-1]["program"]["steps"]]}}
        for last in (known[-1:], [has_one], [has_one, {**has_one, "target": "step:undo"}]):
            e = Engine()
            with mock.patch.object(transfer, "made_values", lambda *_: [[value(maker, ins) for ins in (5 * 10 ** 7, 10 ** 6, 10 ** 4)] for maker in "abc"]):
                transfer.carry_values(e, [], own=known[:-1] + last)
            self.assertEqual(e.seen, 2e10 + 1)
            self.assertLess(e.spent, 1.2e11)
        slower = lambda maker, ins: (ins ** 0.5, *value(maker, ins)[1:])
        better = {**find("call:undo", 5e9, ("do", 401), ("undo", 1)), "met": True}
        for last, seen in ((known[-1], 4e8), (has_one, 2e10)):
            e = Engine()
            with mock.patch.object(transfer, "made_values", lambda *_: [[slower(maker, ins) for ins in (5 * 10 ** 7, 10 ** 6, 10 ** 4)] for maker in "abc"]):
                transfer.carry_values(e, [], own=[*known[:-1], better, last])
            self.assertEqual(e.seen, seen + 1)

    def test_a_value_that_only_one_call_takes_gets_its_turn_beside_one_that_all_take(self):
        size = {"name": "size", "kind": "int", "lo": 1, "hi": 10 ** 6}
        s = schema("outer", [("put", "person", [{"name": "v", "kind": "list", "of": "int", "lo": 0, "hi": 9, "max_len": 9}]), *((n, "person", [size]) for n in "abc"), ("undo", "person", [])])
        value = lambda maker, dense, ins: (dense, ins, {"c": "put", "a": {"v": {"made_by": maker, "program": {}, "at": ins}}})
        rows = [[value("wide", ins / 1e3, ins) for ins in (5 * 10 ** 7, 10 ** 6, 10 ** 5)], [value("special", ins / 1e4, ins) for ins in (4 * 10 ** 7, 10 ** 6, 10 ** 5)]]

        class Engine:
            budget, jobs, schema, spent, seen, folder = 1e12, 1, s, 0, 0, Path("nowhere")
            log, finds, map = lambda self, line: None, lambda self: {}, lambda self, f, items: [f(x) for x in items]

            def run(self, steps):
                maker, each, last, calls, out = "", 0, 0, {}, []
                for i, z in enumerate(steps):
                    if z["c"] == "put":
                        maker, each = z["a"]["v"]["made_by"], z["a"]["v"]["at"]
                    takes = maker == "wide" or z["c"] == "c"
                    n = z["a"].get("size", 0)
                    cost = each * last * (maker == "special") if z["c"] == "undo" else n * each * takes
                    last = n * (z["c"] == "c")
                    calls[z["c"]] = {"max": cost, "max_step": i, "max_at": 0}
                    out.append({"ins": cost, "sent": 1, "part": z["c"], **({} if takes or z["c"] in ("put", "undo") else {"refused": 1})})
                spent = sum(z["ins"] for z in out) + 1
                self.spent += spent
                self.seen = max(self.seen, calls.get("undo", {"max": 0})["max"])
                return {"ok": True, "odd": 0, "spent": spent, "calls": calls, "steps": out}

            def ask(self, program, cap):
                return {**self.run(program["steps"]), "tries": [self.run([*program["steps"], *t["steps"]]) for t in program.get("tries", ())]}

        find = lambda target, cost, *steps: {"what": "find", "target": target, "cost": cost, "program": {"steps": [{"c": c, "a": a} for c, a in steps]}}
        known = [find(f"call:{c}", 1e13, (c, {"size": 1})) for c in "abc"] + [find("call:undo", 3e6, ("c", {"size": 400}), ("undo", {}))]
        e = Engine()
        with mock.patch.object(transfer, "made_values", lambda *_: rows):
            transfer.carry_values(e, [], own=known)
        self.assertEqual(e.seen, 400 * 4 * 10 ** 7)

    def growing_values(self, rows, made):
        s = schema("outer", [("put", "person", [{"name": "v", "kind": "list", "of": "int", "lo": 0, "hi": 9, "max_len": 9}]), ("use", "person", [{"name": "size", "kind": "int", "lo": 1, "hi": 2 * 10 ** 6}])])
        s.taken = [("put", {"name": "v", "max_len": 9, "made_by": ["maker"]})]

        class Engine:
            budget, jobs, schema, spent, seen = 1e13, 1, s, 0, []
            log, finds, map, sums = lambda self, line: None, lambda self: {}, lambda self, f, items: [f(x) for x in items], mock.Mock()

            def run(self, steps):
                name = json.dumps(steps[0]["a"]["v"]["program"]) if steps[0]["c"] == "put" else ""
                n = steps[-1]["a"].get("size", 0)
                cost = n * 3e6 + n * n * 1e3 * ('"steep": 1' in name) if "dense" not in name else n * 5e6
                self.spent += cost + 1
                self.seen.append((cost, name))
                return {"ok": True, "odd": 0, "spent": cost + 1, "calls": {}, "steps": [{"ins": cost if z["c"] == "use" else 0, "sent": n or 1, "part": z["c"]} for z in steps]}

            def ask(self, program, cap):
                return {**self.run(program["steps"]), "tries": [self.run([*program["steps"], *t["steps"]]) for t in program.get("tries", ())]}

        with tempfile.TemporaryDirectory() as d:
            (Path(d) / "maker").mkdir()
            calls = [{"name": n, "trigger": ["person"], "args": [{"name": "steep", "kind": "choice", "options": ["no", "yes"]}] * (n == "plain")} for n in ("dense", "plain")]
            (Path(d) / "maker" / "schema.json").write_text(json.dumps({**OUTSIDE, "component": "maker", "meters": [], "limits": {}, "calls": calls}))
            e = Engine()
            e.folder = Path(d) / "outer"
            with mock.patch.object(transfer, "made_values", lambda *_: [rows]), mock.patch.object(transfer, "made", made):
                transfer.carry_values(e, [], transfer.CARRY_ALONE_SHARE)
        return max(e.seen)

    def test_a_value_that_grows_faster_goes_large_before_a_denser_one(self):
        value = lambda name, ins, **a: (ins / 1e3, ins, {"c": "put", "a": {"v": {"made_by": "maker", "at": 0, "program": {"steps": [{"c": name, "a": a}]}}}})
        made = lambda folder, text, cap: ([{"value": [1], "ins": 3e6, "sent": 1e3}], 1)
        cost, name = self.growing_values([value("dense", 5e6), value("plain", 3e6, steep=1)], made)
        self.assertGreater(cost, 1.1e12)
        self.assertIn("plain", name)

    def test_a_large_use_is_sized_by_how_the_cost_grows(self):
        cost = lambda n: 7e7 * n + 3e4 * n * n
        n, much = 1400, 2e12
        far = transfer.times_as_large(0.5, cost(n / 2) / cost(n), math.log(cost(n) / cost(n / 2), 2), much / cost(n))
        self.assertAlmostEqual(cost(n * far) / much, 1, 6)
        self.assertAlmostEqual(transfer.times_as_large(0.5, 0.5, 1, 30), 30)
        self.assertAlmostEqual(transfer.times_as_large(0.5, 0.125, 3, 64), 4)

    def test_only_an_object_of_a_step_that_runs_again_can_be_another_each_time(self):
        s = schema("maker", [("make", "person", [THING])])
        z = {"c": "make", "a": {"thing": 5}}
        self.assertEqual([p[0]["a"]["thing"] for p in transfer.one_changed(s, [z])], [0])
        self.assertEqual([p[0]["s"][0]["a"]["thing"] for p in transfer.one_changed(s, [{"n": 4, "s": [{**z, "n": 3}]}])], [0, {"b": 0, "k": [3, 1], "m": 1000}])

    def test_one_change_in_what_makes_a_value_is_tried_where_the_value_is_used(self):
        value = (3e3, 3e6, {"c": "put", "a": {"v": {"made_by": "maker", "at": 0, "program": {"steps": [{"c": "plain", "a": {"steep": 0}}]}}}})
        cost, name = self.growing_values([value], lambda folder, text, cap: ([{"value": [1], "ins": 3e6, "sent": 1e3}], 1))
        self.assertIn('"steep": 1', name)
        self.assertGreater(cost, 1.1e12)

    def test_known_programs_that_use_a_value_often_are_priced_by_that(self):
        s = schema("outer", [("put", "person", [{"name": "v", "kind": "list", "of": "int", "lo": 0, "hi": 9, "max_len": 9}]), ("use", "person", [{"name": "size", "kind": "int", "lo": 1, "hi": 10 ** 5}]), ("look", "person", [SIZE])])
        value = lambda ins: (ins / 1e3, ins, {"c": "put", "a": {"v": {"made_by": "maker", "program": {}, "at": ins}}})

        class Engine:
            budget, jobs, schema, spent, folder = 1e13, 8, s, 0, Path("nowhere")
            log, finds = lambda self, line: None, lambda self: {}

            def map(self, f, items):
                with ThreadPoolExecutor(8) as pool:
                    return list(pool.map(f, items))

            def run(self, steps):
                each = next((z["a"]["v"]["at"] for z in steps if z["c"] == "put"), 0)
                out = [{"ins": 1e6 if z["c"] == "look" else each * z["a"].get("size", 0), "sent": z["a"].get("size", 1), "part": z["c"]} for z in steps]
                return {"ok": True, "odd": 0, "spent": sum(z["ins"] for z in out) + 1, "calls": {z["part"]: {"max": z["ins"], "max_step": i, "max_at": 0} for i, z in enumerate(out)}, "steps": out}

            def ask(self, program, cap):
                a = {**self.run(program["steps"]), "tries": [self.run([*program["steps"], *t["steps"]]) for t in program.get("tries", ())]}
                time.sleep(0.02)
                self.spent += a["spent"] + sum(t["spent"] for t in a["tries"])
                self.seen = max(getattr(self, "seen", 0), *(z["ins"] for z in a["steps"] if program["steps"][-1]["c"] == "look"), 0)
                return a

        known = [{"what": "find", "target": "call:look", "cost": 1e6 + i, "program": {"steps": [{"c": "use", "a": {"size": size}}, {"c": "look", "a": {"size": i}}]}} for i, size in enumerate([10 ** 5] * 8 + [50])]
        e = Engine()
        with mock.patch.object(transfer, "made_values", lambda *_: [[value(5 * 10 ** 7)]]), mock.patch.object(transfer, "LARGE_USE_SHARES", ()):
            transfer.carry_values(e, [], transfer.CARRY_ALONE_SHARE, own=known)
        self.assertEqual(e.seen, 50 * 5 * 10 ** 7)
        self.assertLess(e.spent, transfer.CARRY_ALONE_SHARE * e.budget)

    def test_a_value_goes_behind_the_state_that_its_call_needs(self):
        s = schema("outer", [("make", "person", []), ("search", "person", [{"name": "v", "kind": "list", "of": "int", "lo": 0, "hi": 9, "max_len": 9}, SIZE])])
        value = lambda ins: (ins / 1e3, ins, {"c": "search", "a": {"v": {"made_by": "maker", "program": {}, "at": ins}}})

        class Engine:
            budget, jobs, schema, spent, seen = 1e12, 1, s, 0, {}
            log, finds, map = lambda self, line: None, lambda self: {}, lambda self, f, items: [f(x) for x in items]

            def ask(self, program, cap):
                made, calls, steps = 0, {}, []
                for i, z in enumerate(program["steps"]):
                    n, runs = z.get("n", 1), z["c"] == "make" or made
                    made += n * (z["c"] == "make")
                    cost = 1e3 if z["c"] == "make" else made * z["a"]["v"]["at"] * bool(runs)
                    calls[z["c"]] = {"max": cost, "max_step": i, "max_at": 0}
                    steps.append({"ins": n * cost, "sent": 1, "part": "", **({} if runs else {"skipped": n})})
                    if cost > 1e6:
                        self.seen[z["a"].get("size", 0)] = max(cost, self.seen.get(z["a"].get("size", 0), 0))
                spent = sum(z["ins"] for z in steps)
                self.spent += spent
                return {"ok": True, "odd": 0, "spent": spent, "calls": calls, "steps": steps, "tries": [{"ok": True, "steps": [{"ins": 0, "sent": 0}], "spent": 1, "calls": {}} for _ in program.get("tries", ())]}

        find = lambda target, cost, *steps: {"what": "find", "target": target, "cost": cost, "program": {"steps": [*steps]}}
        known = [find("call:make", 1e3, {"c": "make", "a": {}, "n": 30}), find("call:search", 5e5, {"c": "make", "a": {}, "n": 50}, {**value(10 ** 4)[2], "a": {**value(10 ** 4)[2]["a"], "size": 7}})]
        e = Engine()
        with mock.patch.object(transfer, "made_values", lambda *_: [[value(ins) for ins in (5 * 10 ** 7, 10 ** 6, 10 ** 5)]]):
            transfer.carry_values(e, [], own=known)
        self.assertIn(0, e.seen)
        self.assertEqual(e.seen[7], 50 * 5 * 10 ** 7)

    def test_a_known_program_with_a_value_is_a_find_only_where_it_beats_the_known(self):
        s = schema("outer", [("make", "person", []), ("look", "person", []), ("search", "person", [{"name": "v", "kind": "list", "of": "int", "lo": 0, "hi": 9, "max_len": 9}])])
        value = lambda ins: (ins / 1e3, ins, {"c": "search", "a": {"v": {"made_by": "maker", "program": {}, "at": ins}}})

        class Aside:
            budget, jobs, schema, spent, cheap = 1e12, 1, s, 0, 1e9
            log, map = lambda self, line: None, lambda self, f, items: [f(x) for x in items]
            worth, kept, extract_finds, record, note, keep, finds = Engine.worth, Engine.kept, Engine.extract_finds, Engine.record, Engine.note, Engine.keep, Engine.finds

            def __init__(self):
                self.best, self.seen, self.journal = {}, {}, engine.Journal()
                self.journal.on.update(best=self.keep, seen=self.seen.__setitem__)

            def ask(self, program, cap):
                costs = [{"make": 1e3, "look": 5e7}.get(z["c"]) or (i and 9.0 * z["a"]["v"]["at"]) for i, z in enumerate(program["steps"])]
                a = {"ok": True, "odd": 0, "spent": sum(costs), "calls": {z["c"]: {"max": c, "max_step": i, "max_at": 0} for i, (z, c) in enumerate(zip(program["steps"], costs))}, "steps": [{"ins": c, "sent": 1, **({} if c else {"skipped": 1})} for c in costs]}
                self.spent += a["spent"]
                self.record(program, a, a["spent"])
                return a

        steps = [{"c": "make", "a": {}, "n": 1}, {"c": "look", "a": {}, "n": 1}]
        for known, kept in ((5e7, {"search"}), (1e7, {"search", "look"})):
            e = Aside()
            with mock.patch.object(transfer, "made_values", lambda *_: [[value(ins) for ins in (10 ** 7, 10 ** 6)]]):
                transfer.carry_values(e, [], own=[{"what": "find", "target": t, "cost": c, "program": {"steps": steps}} for t, c in (("call:look", known), ("call:make", 1e3))])
            e.journal.read()
            self.assertEqual({*e.finds()}, kept)

    def test_a_call_that_there_is_no_answer_about_gets_its_values_in_front(self):
        put = {"c": "put", "a": {"v": {"made_by": "maker", "program": {}, "at": 0}}}
        state = [{"c": "do", "a": {}, "n": 3}]
        s = schema("outer", [("put", "person", [{"name": "v", "kind": "list", "of": "int", "lo": 0, "hi": 9, "max_len": 9}]), ("do", "person", [])])
        ran = lambda **more: {"ok": True, "spent": 1, "steps": [{"ins": 1, "sent": 1, **more}]}
        for answer, front in ((None, True), (ran(), True), (ran(skipped=1), False), (ran(refused=1), False)):
            asked, lines = [], []

            class Engine:
                budget, jobs, schema, spent = 1e12, 1, s, 0
                finds, map, log = lambda self: {}, lambda self, f, items: [f(x) for x in items], lambda self, line: lines.append(line)

                def ask(self, program, cap):
                    asked.append(program["steps"])
                    return answer if len(asked) == 1 else None

            with mock.patch.object(transfer, "made_values", lambda *_: [[(1, 10, put)]]):
                transfer.carry_values(Engine(), [], own=[{"what": "find", "target": "call:do", "cost": 1e6, "program": {"steps": state}}])
            self.assertEqual((asked[0], asked[-1]), ([put], [put, *state] if front else [*state, put]))

    def test_programs_that_cost_more_than_the_job_has_make_no_values(self):
        s = schema("outer", [("put", "person", [{"name": "v", "kind": "list", "of": "int", "lo": 0, "hi": 9, "max_len": 9, "made_by": ["maker"]}])])
        ran, lines = [], []

        class Engine:
            budget, jobs, schema, spent, sums = 1e10, 1, s, 0, mock.Mock()
            finds, map = lambda self: {}, lambda self, f, items: [f(x) for x in items]
            log = lambda self, line: lines.append(line)
            ask = lambda self, program, cap: None

        def made(folder, text, cap):
            ran.append(json.loads(text)["steps"][0]["n"])
            return [{"value": ran[-1:], "ins": 1e3, "sent": 1}], 1e3

        with tempfile.TemporaryDirectory() as d:
            f = Path(d) / "finds.json"
            f.write_text(json.dumps({"component": "maker", "results": [{"claim": claim, "program": {"steps": [{"c": "go", "a": {}, "n": i}]}} for i, claim in enumerate([2e11, 3e10, *[1e6] * 12])]}))
            e = Engine()
            e.folder = Path(d) / "outer"
            with mock.patch.object(transfer, "made", made):
                transfer.carry_values(e, [f])
        self.assertEqual(ran, [*range(2, 12)])
        self.assertIn("2 cost too much for this job", lines[0])

    def test_a_small_copy_shows_what_does_not_fill(self):
        send = lambda n, **a: {"c": "send", "a": a, "n": n}
        got = transfer.smaller([{"n": 640, "s": [send(1, thing={"k": [8, 1]}), send(300, thing={"k": [8, 1]})]}, {"n": 1, "s": [send(3200)]}, send(1, parents={"b": 1, "n": 320, "e": 1}), send(9, parents=[*range(320)])])
        self.assertEqual(got, [{"n": 20, "s": [send(1, thing={"k": [8, 1]}), send(300, thing={"k": [8, 1]})]}, {"n": 1, "s": [send(100)]}, send(1, parents={"b": 1, "n": 10, "e": 1}), send(9, parents=[*range(10)])])
        for levels, good in (((100, 90), True), ((100, 2), True), ((3, 2), False)):
            e = type("E", (), {"ask": lambda self, program, cap: {"ok": True, "spent": 7, "meters": {"many": levels[-1]}, "steps": [{"meters": {"many": v}} for v in levels]}})()
            self.assertEqual(transfer.fills_up(e, [send(1)], {"many": 3200, "few": 9, "gone": 5000}, 50), (good, 7))

    def test_a_state_is_kept_where_a_call_is_more_expensive_than_known(self):
        class Engine:
            budget, schema, lines = 1000, OUTER, []

            def __init__(self, folder):
                self.folder, self.asked = folder / "outer", []

            best = {("send", False): [type("F", (), {"cost": 3e7})], ("send", True): [type("F", (), {"cost": 9e9})]}

            def ask(self, program, cap, state):
                self.asked.append(state)
                cost = {1: 2.9e7, 2: 9e7, 3: 5e7}[program["steps"][0]["a"]["size"]]
                tries = [{"ok": True, "odd": 0, "calls": {"send": {"max": cost * (not i), "max_step": 0, "max_at": 0}}} for i, _ in enumerate(program["tries"])]
                return {"ok": True, "odd": 0, "setup": 10, "spent": 20, "meters": {"many": 1, "waiting": 5}, "tries": tries}

            def log(self, line):
                self.lines.append(line)

        with tempfile.TemporaryDirectory() as d:
            (Path(d) / "inner").mkdir()
            (Path(d) / "inner" / "schema.json").write_text(json.dumps(INNER.raw))
            add = lambda size: {"c": "Add", "a": {"thing": 0, "size": size}, "n": 2}
            rows = [{"claim": 10 - size, "program": {"steps": [add(size), {"c": "Look", "a": {"thing": 0}}]}, "measured": {"state": {"steps": 1, "meters": {"waiting": size * 10}, "spent": 5}}} for size in (1, 2, 3)]
            f = Path(d) / "finds.json"
            f.write_text(json.dumps({"component": "inner", "results": rows}))
            e = Engine(Path(d))
            made, kept = transfer.states(e, [f], [object()] * 4)
        self.assertEqual((len(made), kept, e.asked[0]), (3, [5, 6], transfer.named(made[0].steps(None)[1])))
        self.assertEqual(made[1].steps((1, 1)), ([], [{"c": "send", "a": {"thing": 0, "size": 2}, "n": 2}]))
        self.assertTrue(math.isfinite(made[1].known((1, 1))))


if __name__ == "__main__":
    unittest.main()
