import sys
import unittest
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent.parent / "search"))
import engine
import shapes
import steps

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


import pairs


class ShapesTest(unittest.TestCase):
    def test_ladder_has_both_limits_and_few_steps(self):
        self.assertEqual(shapes.ladder(1, 1000), [1, 3, 15, 62, 250, 1000])

    def test_objects_inside_objects_are_defined_first(self):
        s = shapes.Shapes(schema())
        chosen = {**s.plain("ask"), ("page", "things"): 3, ("thing", "weight"): 500, ("", "depth"): 5}
        built = s.steps("ask", chosen, lambda q: 0)
        self.assertEqual([z["c"] for z in built], ["make", "old", "ask"])
        self.assertEqual((built[0]["n"], built[0]["a"]["weight"], built[1]["a"]["things"]["n"], built[2]["a"]["depth"]), (3, 500, 3, 5))

    def test_mode_prefix_builds_and_roundtrips_through_pairs_shaped(self):
        raw = {"component": "mode", "limits": {}, "meters": [], "calls": [
            {"name": "Mode", "trigger": ["person"], "args": [{"name": "k", "kind": "int", "lo": 0, "hi": 99}]},
            *CALLS,
        ]}
        sc = Schema(raw)
        s = shapes.Shapes(sc)
        self.assertEqual(s.modes, ["Mode"])
        prefix = ("Mode", (("k", 99),))
        chosen = {**s.plain("ask"), shapes.MODE_KEY: prefix}
        built = s.steps("ask", chosen, lambda q: 0)
        self.assertEqual([z["c"] for z in built], ["Mode", "make", "old", "ask"])
        self.assertEqual(built[0]["a"], {"k": 99})
        form = {"call": "ask", "name": "mode", "chosen": [[*k, v] for k, v in chosen.items()], "costs": {"ask": 5000}}
        st = pairs.ObjectNumbers(sc, [])
        got = pairs.shaped(sc, st, [form])
        self.assertEqual(len(got), 1)
        self.assertEqual([z["c"] for z in got[0].steps], ["Mode", "make", "old", "ask"])

    def test_values_include_live_learned_ints(self):
        sc = schema()
        sc.learn([["ask", "depth", 7]])
        vals = dict((k, l) for k, l, _ in shapes.Shapes(sc).values("ask"))
        self.assertIn(7, vals["", "depth"])

    def test_explore_collects_finds_across_os_fork_without_mutating_best(self):
        import os, pickle
        sc = Schema({"component": "forked", "limits": {}, "meters": [], "calls": [
            {"name": "Work", "trigger": ["person"], "args": [{"name": "n", "kind": "int", "lo": 1, "hi": 100}]},
        ]})

        class ForkStub:
            folder, budget, jobs, spent, cheap, record_finds = None, 1e12, 2, 0, 1e9, True
            schema, best = sc, {}
            kept, extract_finds = engine.Engine.kept, engine.Engine.extract_finds

            def log(self, m):
                pass

            def ask(self, program, cap, limit=None, exe="worker", state=None):
                tries = []
                for q in program["tries"]:
                    cost = 10**4 * q["steps"][-1]["a"]["n"]
                    tries.append({"ok": True, "calls": {"Work": {"max": cost, "max_step": 0, "max_at": 0}}, "steps": [{"calls": 1, "skipped": 0, "ins": cost}], "spent": cost})
                return {"ok": True, "tries": tries, "spent": sum(t["spent"] for t in tries)}

            def map(self, f, items):
                out = []
                for item in items:
                    r, w = os.pipe()
                    pid = os.fork()
                    if not pid:
                        os.close(r)
                        with os.fdopen(w, "wb") as fp:
                            pickle.dump(f(item), fp)
                        os._exit(0)
                    os.close(w)
                    with os.fdopen(r, "rb") as fp:
                        res = pickle.load(fp)
                    os.waitpid(pid, 0)
                    self.spent += sum(t.get("spent", 0) for t in res)
                    out.append(res)
                return out

        e = ForkStub()
        _, initial = shapes.explore(e, 1e9, 1)
        self.assertEqual(e.best, {})
        self.assertTrue(e.record_finds)
        self.assertEqual(initial["Work", False][0].cost, 10**6)
        self.assertEqual(initial["Work", False][0].at, (0, 0))

    def test_mode_prefixes_handle_non_object_list_args_and_fair_opt_pairs(self):
        sc = Schema({"component": "listmode", "limits": {}, "meters": [], "calls": [
            {"name": "Mode", "trigger": ["person"], "args": [{"name": "tags", "kind": "list", "of": "int", "lo": 0, "hi": 5, "max_len": 4}]},
            {"name": "Flags", "trigger": ["person"], "args": [{"name": "fs", "kind": "list", "options": ["x", "y"], "max_len": 2}]},
            {"name": "Op", "trigger": ["person"], "args": [
                {"name": "a", "kind": "choice", "options": [str(i) for i in range(10)]},
                {"name": "b", "kind": "choice", "options": [str(i) for i in range(10)]},
            ]},
        ]})
        s = shapes.Shapes(sc)
        prefixes = s.mode_prefixes("Op")
        self.assertTrue(prefixes)
        e = type("E", (), {"schema": sc, "folder": None, "budget": 1e12, "jobs": 1, "spent": 0})()
        sr = shapes.Search(e, lambda *_: None)
        keys = [k[0] for k, _ in sr.moves("Op", base=True)]
        self.assertIn("mode+opt", keys)
        self.assertIn("opt+opt", keys)

    def test_explore_scores_and_raises_finish_components(self):
        sc = Schema({"component": "vm", "limits": {}, "meters": [], "calls": [
            {"name": "Push", "trigger": ["person"], "args": [{"name": "n", "kind": "int", "lo": 1, "hi": 500}]},
            {"name": "Eval", "trigger": ["person"], "finish": True, "args": []},
        ]})

        class FinStub:
            folder, budget, jobs, spent, cheap, record_finds = None, 1e12, 1, 0, 1e9, True
            schema, best = sc, {}
            kept, extract_finds = engine.Engine.kept, engine.Engine.extract_finds

            def log(self, m):
                pass

            def map(self, f, items):
                return [f(x) for x in items]

            def ask(self, program, cap, limit=None, exe="worker", state=None):
                tries = []
                for q in program["tries"]:
                    n = q["steps"][0]["a"]["n"]
                    cost = 10**4 * n if q["steps"][-1]["c"] == "Eval" else 10
                    tries.append({"ok": True, "calls": {"Eval": {"max": cost, "max_step": len(q["steps"]) - 1, "max_at": 0}}, "steps": [{"calls": 1, "skipped": 0, "ins": 10}, {"calls": 1, "skipped": 0, "ins": cost}], "spent": cost + 10})
                self.spent += sum(t["spent"] for t in tries)
                return {"ok": True, "tries": tries, "spent": sum(t["spent"] for t in tries)}

        _, initial = shapes.explore(FinStub(), 1e9, 1)
        self.assertEqual(initial["Eval", False][0].cost, 5 * 10**6)

    def test_explore_concurrent_rise_under_real_engine_hold_drops_zero_forms(self):
        import multiprocessing, os, pickle, time
        sc = Schema({"component": "many", "limits": {}, "meters": [], "calls": [
            {"name": f"C{i}", "trigger": ["person"], "args": [{"name": "n", "kind": "int", "lo": 1, "hi": 100}]} for i in range(6)
        ]})
        e = engine.Engine.__new__(engine.Engine)
        e.schema, e.folder, e.budget, e.jobs, e.setting, e.record_finds = sc, None, 1e12, 6, [], True
        e.sums = engine.Shared({"spent": 0, "held": 0, "runs": 0, "heap": 0, "full": 0, "lost": 0})
        e.lock = multiprocessing.get_context("fork").RLock()
        e.best, e.seen, e.workers, e.slots, e.until, e.own, e.cheap, e.budget_ctl = {}, {}, {}, [], None, 0, 1e9, None
        e.log = lambda *_: None
        e.behind = lambda p: p

        class FakeKeeper:
            def ask(self, state, reach, run):
                tries = []
                for q in run["tries"]:
                    c = q["steps"][-1]["c"]
                    cost = 10**4 * q["steps"][-1]["a"]["n"]
                    tries.append({"ok": True, "calls": {c: {"max": cost, "max_step": 0, "max_at": 0}}, "steps": [{"calls": 1, "skipped": 0, "ins": cost}], "spent": cost})
                time.sleep(0.002)
                return {"ok": True, "tries": tries, "spent": sum(t["spent"] for t in tries)}

        e.keeper = FakeKeeper()

        def concurrent_map(f, items):
            items = list(items)
            if len(items) <= 1:
                return [f(x) for x in items]
            procs = []
            for item in items:
                r, w = os.pipe()
                pid = os.fork()
                if not pid:
                    os.close(r)
                    with os.fdopen(w, "wb") as fp:
                        pickle.dump(f(item), fp)
                    os._exit(0)
                os.close(w)
                procs.append((pid, r))
            out = []
            for pid, r in procs:
                with os.fdopen(r, "rb") as fp:
                    out.append(pickle.load(fp))
                os.waitpid(pid, 0)
            return out

        e.map = concurrent_map
        ctl = engine.Budget(e, max_ins=None, phases=("begin",))
        money = 2e9
        with ctl.phase("begin", ins=money):
            _, initial = shapes.explore(e, money, 1)
        self.assertLessEqual(e.spent, money)
        self.assertEqual(ctl.starved(), [])
        for i in range(6):
            self.assertEqual(initial[f"C{i}", False][0].cost, 10**6)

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

    def test_empty_warmup_ask_runs_once_and_explore_records_seen(self):
        schema = Schema({"component": "warm", "meters": [], "calls": [
            {"name": "Work", "trigger": ["person"], "args": [{"name": "n", "kind": "int", "lo": 0, "hi": 10}]},
        ]})
        asks = []

        class Stub:
            jobs, budget, spent, record_finds, cheap = 1, 1e10, 0, True, 1e7
            def __init__(self):
                self.schema = schema
                self.seen, self.best = {}, {}
                self.journal = engine.Journal()
                self.journal.on.update(seen=lambda k, f: self.seen.__setitem__(k, f))
            def map(self, f, items):
                return [f(x) for x in items]
            def kept(self, finds):
                return sorted(finds, key=lambda t: -t.cost)[:4]
            def extract_finds(self, program, a, spent, before=(), setup=0):
                return engine.Engine.extract_finds(self, program, a, spent, before, setup)
            def ask(self, program, cap, limit=None, state=None):
                asks.append(len(program.get("tries", ())))
                self.spent += 30000
                tries = [{"ok": True, "spent": 30000, "calls": {"Work": {"max": int(2e8), "max_step": 0, "max_at": 0}}, "steps": [{"calls": 1, "skipped": 0, "ins": int(2e8), "kins": 0, "l2": 0}]} for _ in program.get("tries", ())]
                return {"ok": True, "spent": 30000, "tries": tries}

        e = Stub()
        self.addCleanup(e.journal.file.close)
        s = shapes.Search(e, lambda *_: None, spend_end=4e8, collect={})
        self.assertEqual(s.ask([]), [])
        self.assertEqual(asks, [0])
        forms, collected = shapes.explore(e, 4e8, 1, lambda *_: None)
        self.assertEqual(asks.count(0), 2)
        self.assertTrue(collected)
        self.assertTrue(e.seen)
        calls = 0
        def no_tries(program, cap, limit=None, state=None):
            nonlocal calls
            calls += 1
            e.spent += 30000
            return {"ok": True, "stopped": True, "spent": 30000}
        e.ask = no_tries
        self.assertEqual(s.ask([[{"c": "Work", "a": {"n": 1}}]]), [{}])
        self.assertEqual(calls, 1)

    def test_partial_batch_truncation_preserves_completed_tries_in_ask(self):
        sc = Schema({"component": "part", "meters": [], "calls": [
            {"name": "Work", "trigger": ["person"], "args": [{"name": "n", "kind": "int", "lo": 0, "hi": 10}]},
        ]})

        class Stub:
            jobs, budget, spent, record_finds, cheap = 1, 1e10, 0, False, 1e7
            schema = sc

            def map(self, f, items):
                return [f(x) for x in items]

            def ask(self, program, cap, limit=None, state=None):
                self.spent += 100
                first = {"ok": True, "spent": 50, "calls": {"Work": {"max": 5000, "max_step": 0, "max_at": 0}}, "steps": [{"calls": 1, "skipped": 0, "ins": 5000, "kins": 0, "l2": 0}]}
                return {"ok": True, "stopped": True, "spent": 100, "tries": [first]}

        s = shapes.Search(Stub(), lambda *_: None, spend_end=1e9)
        jobs = [[{"c": "Work", "a": {"n": i}}] for i in range(3)]
        got = s.ask(jobs)
        self.assertEqual(len(got), 3)
        self.assertTrue(got[0].get("ok"))
        self.assertEqual(got[1:], [{}, {}])


if __name__ == "__main__":
    unittest.main()
