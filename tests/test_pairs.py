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
import steps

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
        self.assertEqual({w: steps.count(s) for w, (s,) in pairs.ways_to_repeat(SCHEMA, o, f["Undo (old)"])}, {"16 times": 5, "for each object": 15})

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
        p = pairs.PairsBehindState(e, STATE, None, money=100, price=10)
        self.assertEqual([p.tries(["x"]), p.tries(["x"]), p.tries(["x"])], [[{"ok": True}], [{"ok": True}], [{}]])
        self.assertEqual(e.asked, 2)

    def crossed(self, states, money, dead=()):
        shares = []

        class Behind:
            def __init__(self, engine, steps, log, found=(), money=0, price=0, include_pairs=True):
                self.steps, self.include_pairs, self.found = steps, include_pairs, found
                shares.append((steps, money))
                engine.spent += money / 2

            def run(self):
                return types.SimpleNamespace(tried=0 if self.steps in dead else 5, ran=0 if self.steps in dead else 5)
        real = pairs.PairsBehindState
        pairs.PairsBehindState = Behind
        self.addCleanup(setattr, pairs, "PairsBehindState", real)
        self.any_pairs = pairs.cross_states(types.SimpleNamespace(spent=0), [(frozenset(kind), steps, price) for kind, price, steps in states], money, None)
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

    def test_small_domain_second_call_offset_stays_in_range(self):
        small = Schema({"component": "small", "meters": [], "calls": [
            {"name": "Use", "trigger": ["person"], "args": [arg("x", "id", "x", lo=0, hi=20)]},
        ]})
        st = pairs.ObjectNumbers(small, [])
        fs = pairs.forms(small, st, collections.defaultdict(set), pairs.SECOND_CALL_OFFSET)
        self.assertTrue(fs)
        self.assertTrue(all(0 <= f.args["x"] <= 20 for f in fs))
        self.assertGreater(fs[0].args["x"], 0)

    def test_alone_only_mode_interleaves_calls_and_skips_pair_waves(self):
        schema = Schema({"component": "ab", "meters": [], "calls": [
            {"name": n, "trigger": ["person"], "args": [arg("v", "choice", options=["a", "b", "c"])]} for n in ("A", "B")
        ]})
        seen = []

        class Stub:
            budget, spent = 1e12, 0
            def __init__(self):
                self.schema = schema
            def map(self, f, items):
                return [f(x) for x in items]
            def ask(self, program, cap, limit=None, state=None):
                for t in program["tries"]:
                    assert "tries" not in t
                    seen.append(t["steps"][-1]["c"])
                self.spent += 100
                return {"ok": True, "spent": 100, "tries": [{"ok": True, "spent": 10, "calls": {t["steps"][-1]["c"]: {"max": 1000, "max_step": 0, "max_at": 0}}, "steps": [{"calls": 1, "skipped": 0}]} for t in program["tries"]]}

        e = Stub()
        p = pairs.PairsBehindState(e, [], lambda *_: None, money=1e9, include_pairs=False).run()
        self.assertEqual(p.tried, 0)
        self.assertGreater(p.ran, 0)
        self.assertEqual(set(seen), {"A", "B"})
        self.assertLessEqual(abs(seen[:4].count("A") - seen[:4].count("B")), 1)

    def test_multi_step_wait_prefix_is_tried_before_other_calls(self):
        schema = Schema({"component": "w", "meters": [], "calls": [
            {"name": "WaitA", "trigger": ["clock"], "args": [arg("s", "int", lo=0, hi=60)]},
            {"name": "WaitB", "trigger": ["clock"], "args": [arg("s", "int", lo=0, hi=30)]},
            {"name": "Leave", "trigger": ["person"], "args": []},
        ]})
        pair_prefixes = []

        class Stub:
            budget, spent = 1e12, 0
            def __init__(self):
                self.schema = schema
            def map(self, f, items):
                return [f(x) for x in items]
            def ask(self, program, cap, limit=None, state=None):
                out = []
                for t in program["tries"]:
                    if "tries" in t:
                        pair_prefixes.append([z["c"] for z in t["steps"] if "c" in z])
                        out.append({"ok": True, "spent": 10, "tries": [{"ok": True, "spent": 5, "calls": {}, "steps": [{"calls": 1, "skipped": 0}]} for _ in t["tries"]]})
                    else:
                        out.append({"ok": True, "spent": 10, "calls": {}, "steps": [{"calls": 1, "skipped": 0}] * len(t["steps"])})
                self.spent += 10
                return {"ok": True, "spent": 10, "tries": out}

        pairs.PairsBehindState(Stub(), [], lambda *_: None, money=1e9).run()
        self.assertIn(["WaitA", "WaitB"], pair_prefixes)

    def test_empty_state_preserves_own_for_repeats_and_object_handoff(self):
        schema = Schema({"component": "kv", "meters": [], "calls": [
            {"name": "Add", "trigger": ["person"], "args": [arg("x", "id", "x", lo=0, hi=99)]},
            {"name": "Lookup", "trigger": ["person"], "args": [arg("x", "id", "x", lo=0, hi=99)]},
        ]})
        st = pairs.ObjectNumbers(schema, [])
        fs = {f.call: f for f in pairs.forms(schema, st, collections.defaultdict(set))}
        self.assertEqual(fs["Add"].own["x"], 1)
        self.assertTrue(pairs.ways_to_repeat(schema, st, fs["Add"]))
        handoff = pairs.forms(schema, st, collections.defaultdict(set), pairs.SECOND_CALL_OFFSET, {"x": (0, 0)})
        self.assertTrue(any(f.call == "Lookup" and f.args["x"] == 0 for f in handoff))

    def test_pairs_on_finish_component_appends_finish_only_at_leaves_and_scores_it(self):
        schema = Schema({"component": "vm", "meters": [], "calls": [
            {"name": "Push", "trigger": ["person"], "args": []},
            {"name": "Op", "trigger": ["person"], "args": []},
            {"name": "Eval", "trigger": ["person"], "finish": True, "args": []},
        ]})
        outer_steps, inner_steps = [], []

        class Stub:
            budget, spent = 1e12, 0
            def __init__(self):
                self.schema = schema
            def map(self, f, items):
                return [f(x) for x in items]
            def ask(self, program, cap, limit=None, state=None):
                out = []
                for t in program["tries"]:
                    if "tries" in t:
                        outer_steps.append([z["c"] for z in t["steps"] if "c" in z])
                        sub = []
                        for u in t["tries"]:
                            cs = [z["c"] for z in u["steps"] if "c" in z]
                            inner_steps.append(cs)
                            cost = 50000 if "Push" in outer_steps[-1] and "Op" in cs else 500
                            sub.append({"ok": True, "spent": cost, "calls": {"Eval": {"max": cost, "max_step": len(u["steps"]) - 1, "max_at": 0}}, "steps": [{"calls": 1, "skipped": 0, "sent": 10}] * len(u["steps"])})
                        out.append({"ok": True, "spent": 10, "tries": sub})
                    else:
                        out.append({"ok": True, "spent": 500, "calls": {"Eval": {"max": 500, "max_step": len(t["steps"]) - 1, "max_at": 0}}, "steps": [{"calls": 1, "skipped": 0, "sent": 10}] * len(t["steps"])})
                self.spent += 100
                return {"ok": True, "spent": 100, "tries": out}

        p = pairs.PairsBehindState(Stub(), [], lambda *_: None, money=1e9).run()
        self.assertTrue(outer_steps)
        self.assertTrue(all("Eval" not in s for s in outer_steps))
        self.assertTrue(all(s and s[-1] == "Eval" for s in inner_steps))
        self.assertTrue(any(r["target"] == "Eval" and r["cost"] == 50000 for r in p.rows))

    def test_large_light_wave_stays_batched_and_reserves_concurrent_hold_cap(self):
        schema = Schema({"component": "wide", "meters": [], "calls": [
            {"name": f"C{i}", "trigger": ["person"], "args": []} for i in range(60)
        ]})
        caps, inner_lens, inner_caps = [], [], []

        class Stub:
            budget, spent, jobs = 1e11, 0, 10
            def __init__(self):
                self.schema = schema
            def map(self, f, items):
                return [f(x) for x in items]
            def ask(self, program, cap, limit=None, state=None):
                caps.append(cap)
                self.spent += 100
                out = []
                for t in program["tries"]:
                    if "tries" in t:
                        inner_lens.append(len(t["tries"]))
                        inner_caps.extend(u["max_ins"] for u in t["tries"])
                        out.append({"ok": True, "spent": 100000, "tries": [{"ok": True, "spent": 100, "calls": {}, "steps": [{"calls": 1, "skipped": 0}]} for _ in t["tries"]]})
                    else:
                        n_rep = sum(steps.count(z) for z in t["steps"])
                        out.append({"ok": True, "spent": 100000 if n_rep > 1 else 100, "calls": {}, "steps": [{"calls": 1, "skipped": 0}] * len(t["steps"])})
                return {"ok": True, "spent": 100, "tries": out}

        pairs.PairsBehindState(Stub(), [], lambda *_: None, money=2e10, price=2e8).run()
        self.assertTrue(inner_lens)
        self.assertEqual(max(inner_lens), 60)
        self.assertLessEqual(max(caps), 2e10 / 10)
        self.assertEqual(min(inner_caps), pairs.SECOND_CALL_CAP)

    def test_boundary_state_warmup_fits_real_engine_hold(self):
        import threading
        schema = Schema({"component": "heavy", "meters": [], "calls": [
            {"name": "Fill", "trigger": ["person"], "args": []},
            {"name": "Probe", "trigger": ["person"], "args": []},
        ]})
        e = engine.Engine.__new__(engine.Engine)
        e.schema, e.folder, e.budget, e.jobs, e.setting, e.record_finds = schema, None, 1e11, 1, [], False
        e.sums = engine.Shared({"spent": 0, "held": 0, "runs": 0, "heap": 0, "full": 0, "lost": 0})
        e.lock = threading.RLock()
        e.best, e.seen, e.workers, e.slots, e.until, e.own, e.cheap, e.budget_ctl = {}, {}, {}, [], None, 0, 1e9, None
        e.log = lambda *_: None
        e.behind = lambda p: p
        e.map = lambda f, items: [f(x) for x in items]

        class FakeKeeper:
            def __init__(self):
                self.there = set()
            def has(self, s):
                return s in self.there
            def ask(self, state, reach, run):
                setup = 0 if state in self.there else 4.8e8
                self.there.add(state)
                tries = [
                    {"ok": True, "spent": 1000, "calls": {"Probe": {"max": 1000, "max_step": 0, "max_at": 0}}, "steps": [{"calls": 1, "skipped": 0, "sent": 10}] * len(t["steps"]),
                     **({"tries": [{"ok": True, "spent": 500, "calls": {"Probe": {"max": 2000, "max_step": 0, "max_at": 0}}, "steps": [{"calls": 1, "skipped": 0, "sent": 10}] * len(u["steps"])} for u in t["tries"]]} if "tries" in t else {})}
                    for t in run["tries"]
                ]
                return {"ok": True, "setup": 4.8e8, "spent": setup + sum(t["spent"] for t in tries), "tries": tries}

        e.keeper = FakeKeeper()
        ctl = engine.Budget(e, max_ins=None, phases=("pairs",))
        with ctl.phase("pairs", ins=1e9):
            ok = pairs.cross_states(e, [(frozenset({"m"}), [{"c": "Fill", "a": {}}], 4.8e8)], 1e9, lambda *_: None)
        self.assertTrue(ok)
        self.assertEqual(ctl.starved(), [])
        self.assertLessEqual(e.spent, 1e9)

    def test_short_pair_cap_is_not_clamped_to_tenth_of_phase_money(self):
        schema = Schema({"component": "p3like", "meters": [], "calls": [
            {"name": "A", "trigger": ["person"], "args": []},
            {"name": "B", "trigger": ["person"], "args": []},
        ]})
        seen_caps = []
        e = types.SimpleNamespace(schema=schema, spent=0, budget=1e10, keeper=None, ask=lambda p, cap, **kw: seen_caps.append((cap, [t["max_ins"] for t in p["tries"]])) or {"ok": True, "spent": 100, "tries": [{"ok": True, "spent": 100, "calls": {}, "steps": [{"calls": 1, "skipped": 0}]} for _ in p["tries"]]})
        p = pairs.PairsBehindState(e, [], lambda *_: None, money=2e9)
        self.assertGreaterEqual(p.short, 2e9)
        self.assertEqual(p.long, 2e8)
        p.tries([{"steps": [{"c": "A", "a": {}}], "max_ins": int(p.short)}])
        self.assertGreaterEqual(seen_caps[0][1][0], 1.5e9)

    def test_pairs_many_concurrent_fork_under_real_engine_hold_drops_zero_batches(self):
        import multiprocessing, os, pickle, time
        schema = Schema({"component": "mp", "meters": [], "calls": [
            {"name": "A", "trigger": ["person"], "args": []},
        ]})
        e = engine.Engine.__new__(engine.Engine)
        e.schema, e.folder, e.budget, e.jobs, e.setting, e.record_finds = schema, None, 1e10, 6, [], False
        e.sums = engine.Shared({"spent": 0, "held": 0, "runs": 0, "heap": 0, "full": 0, "lost": 0})
        e.lock = multiprocessing.get_context("fork").RLock()
        e.best, e.seen, e.workers, e.slots, e.until, e.own, e.cheap, e.budget_ctl = {}, {}, {}, [], None, 0, 1e9, None
        e.log = lambda *_: None
        e.behind = lambda p: p

        class FakeKeeper:
            def has(self, s):
                return True
            def ask(self, state, reach, run):
                time.sleep(0.01)
                tries = [{"ok": True, "spent": 40000000, "calls": {}, "steps": [{"calls": 1, "skipped": 0}]} for _ in run["tries"]]
                return {"ok": True, "setup": 0, "spent": sum(t["spent"] for t in tries), "tries": tries}

        def fork_map(f, items):
            items = list(items)
            if len(items) < 2:
                return [f(x) for x in items]
            pipes = []
            for item in items:
                r, w = os.pipe()
                pid = os.fork()
                if not pid:
                    os.close(r)
                    e.jobs = 1
                    with os.fdopen(w, "wb") as out:
                        out.write(pickle.dumps(f(item), -1))
                    os._exit(0)
                os.close(w)
                pipes.append((pid, r))
            out = []
            for pid, r in pipes:
                with os.fdopen(r, "rb") as src:
                    out.append(pickle.loads(src.read()))
                os.waitpid(pid, 0)
            return out

        e.keeper = FakeKeeper()
        e.map = fork_map
        ctl = engine.Budget(e, max_ins=None, phases=("pairs",))
        with ctl.phase("pairs", ins=1e9):
            p = pairs.PairsBehindState(e, [], lambda *_: None, money=1e9)
            jobs = [{"steps": [{"c": "A", "a": {}}], "max_ins": int(3e8)} for _ in range(10)]
            got = p.many(jobs, 1)
        self.assertEqual(len(got), 10)
        self.assertTrue(all(x.get("ok") for x in got))
        self.assertLessEqual(e.spent, 1e9)
        self.assertEqual(ctl.starved(), [])

    def test_partial_batch_truncation_preserves_completed_tries_and_clamps_per_job(self):
        seen = []

        class Stub:
            schema, spent, budget, keeper = SCHEMA, 0, 1e10, None

            def ask(self, program, cap, limit=None, state=None):
                seen.append((cap, program["tries"]))
                return {"ok": True, "stopped": True, "spent": 100, "tries": [{"ok": True, "spent": 50}]}

        e = Stub()
        p = pairs.PairsBehindState(e, [], lambda *_: None, money=300 + engine.TRY_SLACK)
        flat_jobs = [{"steps": [{"c": "Wait", "a": {"s": 1}}], "max_ins": 1000} for _ in range(3)]
        got = p.tries(flat_jobs)
        self.assertEqual(got, [{"ok": True, "spent": 50}, {}, {}])
        self.assertEqual(seen[0][0], int(300 + engine.TRY_SLACK))
        self.assertEqual([j["max_ins"] for j in seen[0][1]], [100, 100, 100])

        seen.clear()
        e.spent = 0
        p2 = pairs.PairsBehindState(e, [], lambda *_: None, money=200 + engine.TRY_SLACK)
        nested = [
            {"steps": [{"c": "Wait", "a": {"s": 1}}], "max_ins": 1000, "tries": [{"steps": [], "max_ins": 500}, {"steps": [], "max_ins": 500}]},
            {"steps": [{"c": "Wait", "a": {"s": 1}}], "max_ins": 20, "tries": [{"steps": [], "max_ins": 500}, {"steps": [], "max_ins": 500}]},
        ]
        got2 = p2.tries(nested)
        self.assertEqual(got2, [{"ok": True, "spent": 50}, {}])
        self.assertEqual(seen[0][1][0]["max_ins"], 50)
        self.assertEqual([t["max_ins"] for t in seen[0][1][0]["tries"]], [50, 50])
        self.assertEqual(seen[0][1][1]["max_ins"], 20)
        self.assertEqual([t["max_ins"] for t in seen[0][1][1]["tries"]], [80, 80])

    def test_stateful_partial_batch_preserves_tries_without_force_setup_retry(self):
        class HeldKeeper:
            def has(self, s):
                return True

        calls = []

        class Stub:
            schema, spent, budget = SCHEMA, 0, 1e10
            keeper = HeldKeeper()

            def __init__(self, responses):
                self.responses = list(responses)

            def ask(self, program, cap, limit=None, state=None):
                calls.append(cap)
                return self.responses.pop(0)

        e = Stub([{"ok": True, "stopped": True, "spent": 100, "tries": [{"ok": True, "spent": 50}]}])
        p = pairs.PairsBehindState(e, STATE, lambda *_: None, money=1e9, price=1e7)
        jobs = [{"steps": [{"c": "Wait", "a": {"s": 1}}], "max_ins": 1000} for _ in range(3)]
        self.assertEqual(p.tries(jobs), [{"ok": True, "spent": 50}, {}, {}])
        self.assertEqual(len(calls), 1)

        calls.clear()
        e2 = Stub([{"ok": True, "stopped": True, "spent": 50, "tries": []}, {"ok": True, "spent": 100, "setup": 2e7, "tries": [{"ok": True}, {"ok": True}]}])
        p2 = pairs.PairsBehindState(e2, STATE, lambda *_: None, money=1e9, price=1e7)
        self.assertEqual(p2.tries(jobs[:2]), [{"ok": True}, {"ok": True}])
        self.assertEqual(len(calls), 2)


if __name__ == "__main__":
    unittest.main()
