import mmap
import random
import sys
import tempfile
import threading
import types
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / "search"))

import engine
import find
import loops
import recipes
import steps
import take
import wake

OUTSIDE = {"sent": {"name": "bytes", "speed": 10**7}, "prices": [], "triggers": {"person": 0, "batch": 700}, "waits": [60, 3000, 86400]}


def Schema(raw):
    return engine.Schema({**OUTSIDE, **raw})


def real_engine(schema, evaluator, budget=1e11, jobs=1, test=None):
    e = engine.Engine.__new__(engine.Engine)
    e.schema, e.folder, e.budget, e.jobs, e.setting, e.record_finds = schema, None, budget, jobs, [], False
    e.sums = engine.Shared({"spent": 0, "held": 0, "runs": 0, "heap": 0, "full": 0, "lost": 0})
    e.lock = threading.RLock()
    e.journal = engine.Journal()
    if test is not None:
        test.addCleanup(e.journal.file.close)
    e.best, e.seen, e.workers, e.slots, e.until, e.own, e.cheap, e.budget_ctl = {}, {}, {}, [], None, 0, 1e9, None
    e.log = lambda *_: None
    e.map = lambda f, items, each=1: [f(x) for x in items]
    e.asks = 0

    def _run_one(prog):
        if "loop" not in prog:
            return evaluator(prog["steps"])
        first, rounds = prog["loop"]["from"], prog["loop"]["rounds"]
        before, body = prog["steps"][:first], prog["steps"][first:]
        base = evaluator(before) if before else {"ok": True, "spent": 0, "steps": [], "calls": {}}
        ins_l, sent_l, waited_l, meters_l, pass_l, shape_l, calls = [], [], [], [], [], [], {}
        total_spent = base["spent"]
        for _ in range(rounds):
            r = evaluator([*before, *body])
            tail_steps = r["steps"][len(before):]
            ins = sum(s["ins"] for s in tail_steps)
            sent = sum(s["sent"] for s in tail_steps)
            total_spent += ins
            ins_l.append(ins)
            sent_l.append(sent)
            waited_l.append(0)
            meters_l.append([])
            pass_l.append(0)
            shape_l.append("1")
            for k, v in r["calls"].items():
                if v["max"] > calls.get(k, 0):
                    calls[k] = v["max"]
        return {
            "ok": True, "odd": 0, "spent": max(10, total_spent),
            "setup": base["spent"],
            "loop": {"ins": ins_l, "sent": sent_l, "waited": waited_l, "paid": {}, "meters": meters_l, "pass": pass_l, "shape": shape_l, "calls": calls},
            "calls": base["calls"], "steps": base["steps"],
        }

    def _send(exe, program):
        e.asks += 1
        if "tries" in program:
            base = _run_one(program) if "loop" in program else {"setup": 0, "loop": {"ins": [0], "sent": [0], "waited": [0], "paid": {}, "meters": [[]], "pass": [0], "shape": ["1"], "calls": {}}}
            tries = [_run_one({**t, "steps": [*program["steps"], *t["steps"]], **({"loop": {**t["loop"], "from": len(program["steps"]) + t["loop"]["from"]}} if "loop" in t else {})}) if program["steps"] else _run_one(t) for t in program["tries"]]
            return {"ok": True, "tries": tries, "spent": sum(t["spent"] for t in tries), "setup": base.get("setup", 0), "loop": base.get("loop")}
        return _run_one(program)

    e._send = _send
    return e


class WakeTest(unittest.TestCase):
    def test_awake_component_fast_exits_in_one_probe(self):
        sc = Schema({"component": "awake", "meters": [], "limits": {}, "calls": [
            {"name": "A", "trigger": ["person"], "args": []},
            {"name": "B", "trigger": ["person"], "args": [{"name": "x", "kind": "id", "of": "x", "lo": 0, "hi": 9}]},
        ]})

        def run(steps):
            return {"ok": True, "odd": 0, "spent": 100, "calls": {s["c"]: {"max": 100, "max_step": i, "max_at": 0} for i, s in enumerate(steps)},
                    "steps": [{"calls": s.get("n", 1), "skipped": 0, "ins": 100, "sent": 10} for s in steps]}

        e = real_engine(sc, run, test=self)
        ctl = engine.Budget(e, max_ins=None, phases=("wake",))
        with ctl.phase("wake", ins=1e9):
            res = wake.wake(e, ctl)
        self.assertEqual(res, [])
        self.assertEqual(e.asks, 1)
        self.assertEqual(ctl.starved(), [])

    def test_stateful_build_maker_2step_and_3step_gated_calls_wake_and_fit_recipes(self):
        sc = Schema({"component": "stateful", "meters": [], "limits": {}, "calls": [
            {"name": "Make", "trigger": ["build"], "args": [{"name": "t", "kind": "id", "of": "thing", "lo": 1, "hi": 99}]},
            {"name": "Enable", "trigger": ["person"], "args": []},
            {"name": "Arm", "trigger": ["person"], "args": [{"name": "t", "kind": "id", "of": "thing", "lo": 1, "hi": 99}]},
            {"name": "Trigger2", "trigger": ["person"], "args": [{"name": "t", "kind": "id", "of": "thing", "lo": 1, "hi": 99}]},
            {"name": "Trigger3", "trigger": ["person"], "args": [{"name": "t", "kind": "id", "of": "thing", "lo": 1, "hi": 99}]},
        ]})

        def run(steps):
            built, armed, enabled = set(), set(), False
            out_steps, calls, total = [], {}, 0
            for i, s in enumerate(steps):
                c, a, n = s["c"], s["a"], s.get("n", 1)
                skip, cost = 0, 50
                for _ in range(n):
                    if c == "Make":
                        assert a["t"] >= 1
                        built.add(a["t"])
                    elif c == "Enable":
                        enabled = True
                    elif c == "Arm":
                        if a["t"] in built:
                            armed.add(a["t"])
                        else:
                            skip += 1
                    elif c == "Trigger2":
                        if a["t"] in armed:
                            cost = 20000
                        else:
                            skip += 1
                    elif c == "Trigger3":
                        if enabled and a["t"] in armed:
                            cost = 50000
                        else:
                            skip += 1
                ran = n - skip
                ins = cost * ran
                total += ins
                out_steps.append({"calls": n, "skipped": skip, "ins": ins, "sent": 10 * n})
                if ran and cost > calls.get(c, {"max": 0})["max"]:
                    calls[c] = {"max": cost, "max_step": i, "max_at": 0}
            return {"ok": True, "odd": 0, "spent": max(10, total), "calls": calls, "steps": out_steps}

        e = real_engine(sc, run, test=self)
        ctl = engine.Budget(e, max_ins=None, phases=("wake",))
        with ctl.phase("wake", ins=5e9):
            res = wake.wake(e, ctl)
        by_call = {r["call"]: r for r in res}
        self.assertIn("Trigger2", by_call)
        self.assertIn("Trigger3", by_call)
        self.assertEqual([z["c"] for z in by_call["Trigger2"]["program"]["steps"]], ["Make", "Arm", "Trigger2"])
        self.assertEqual(by_call["Trigger2"]["program"]["steps"][0]["a"]["t"], 1)
        seq3 = [z["c"] for z in by_call["Trigger3"]["program"]["steps"]]
        self.assertEqual(seq3[0], "Make")
        self.assertEqual(seq3[-1], "Trigger3")
        self.assertEqual(set(seq3[1:-1]), {"Enable", "Arm"})
        places = memoryview(mmap.mmap(-1, len(sc.calls) * engine.PLACES_PER_CALL * engine.PLACE_BYTES)).cast("I")
        rec = recipes.Recipes(types.SimpleNamespace(schema=sc, places=places, journal=e.journal, jobs=1, budget=1e9), 1)
        for w in res:
            expanded = wake.one_by_one(w["program"]["steps"])
            rec.keep(w["call"], [{"c": z["c"], "a": dict(z["a"])} for z in expanded])
            inst = find.Instance(expanded, random.Random(1), sc)
            self.assertTrue(inst.render({}, {}, inst.room({}, {}), {})[1])

    def test_finish_vm_validates_and_scores_in_finish_call(self):
        sc = Schema({"component": "vm", "meters": [], "limits": {}, "calls": [
            {"name": "Key", "trigger": ["person"], "args": []},
            {"name": "Sig", "trigger": ["person"], "args": []},
            {"name": "Num", "trigger": ["person"], "args": [{"name": "k", "kind": "int", "lo": 0, "hi": 10}]},
            {"name": "Multisig", "trigger": ["person"], "args": []},
            {"name": "Eval", "trigger": ["person"], "finish": True, "args": []},
        ]})

        def run(steps):
            keys, sigs, num, has_ms = 0, 0, None, False
            out_steps, calls, total = [], {}, 0
            for i, s in enumerate(steps):
                c, a, n = s["c"], s["a"], s.get("n", 1)
                if c != "Eval":
                    if c == "Key":
                        keys += n
                    elif c == "Sig":
                        sigs += n
                    elif c == "Num":
                        num = a["k"]
                    elif c == "Multisig":
                        has_ms = True
                    skip, cost = 0, 20
                else:
                    if not has_ms:
                        skip, cost = 0, 50
                    elif num is not None and num == keys:
                        skip, cost = 0, (50000 if keys >= 1 and sigs >= 1 else 2000 if keys >= 1 else 50)
                    else:
                        skip, cost = 1, 0
                ran = n - skip
                ins = cost * ran
                total += ins
                out_steps.append({"calls": n, "skipped": skip, "ins": ins, "sent": 5 * n})
                if ran and cost > calls.get(c, {"max": 0})["max"]:
                    calls[c] = {"max": cost, "max_step": i, "max_at": 0}
            return {"ok": True, "odd": 0, "spent": max(10, total), "calls": calls, "steps": out_steps}

        e = real_engine(sc, run, test=self)
        ctl = engine.Budget(e, max_ins=None, phases=("wake",))
        with ctl.phase("wake", ins=5e9):
            res = wake.wake(e, ctl)
        self.assertTrue(res)
        best = max(res, key=lambda r: r["cost"])
        self.assertEqual(best["call"], "Multisig")
        self.assertGreaterEqual(best["cost"], 2000)
        self.assertIn(["Num", "k"], best.get("moving", []))
        with tempfile.TemporaryDirectory() as d:
            m = take.Memory(d, "vm")
            m.add(take.lines_of_result({"results": [], "woken": res}, "find 1"))
            loaded, _ = take.read_memory_inputs([str(m.path)])
            progs, _, hand = loops.given([loaded], sc, 10**6)
            cached = loops.given_woken([loaded], sc)
            self.assertTrue(any(target == "Eval" for _, target in progs))
            self.assertTrue(cached)
            e.asks = 0
            with ctl.phase("wake", ins=1e9):
                self.assertEqual(wake.wake(e, ctl, known=cached), [])

    def test_dag_non_zero_lo_and_multi_id_calls_avoid_self_cycles(self):
        sc = Schema({"component": "dag", "meters": [], "limits": {}, "calls": [
            {"name": "Add", "trigger": ["person"], "args": [
                {"name": "x", "kind": "id", "of": "node", "lo": 5, "hi": 99},
                {"name": "parents", "kind": "list", "of": "node", "lo": 5, "hi": 99, "max_len": 4},
            ]},
            {"name": "Link", "trigger": ["person"], "args": [
                {"name": "u", "kind": "id", "of": "node", "lo": 5, "hi": 99},
                {"name": "v", "kind": "id", "of": "node", "lo": 5, "hi": 99},
            ]},
        ]})
        add = steps.default_step(sc, "Add", filled=True)
        link = steps.default_step(sc, "Link", filled=True)
        self.assertEqual(add["a"], {"x": 5, "parents": []})
        self.assertEqual(link["a"], {"u": 5, "v": 6})

    def test_two_step_suffix_and_large_schema_order_independence(self):
        dummies = [{"name": f"D{i:02d}", "trigger": ["person"], "args": []} for i in range(12)]
        sc = Schema({"component": "wide", "meters": [], "limits": {}, "calls": [
            *dummies,
            {"name": "Wait", "trigger": ["clock"], "args": [{"name": "s", "kind": "int", "lo": 0, "hi": 60}]},
            {"name": "Begin", "trigger": ["person"], "args": []},
            {"name": "End", "trigger": ["person"], "args": []},
            {"name": "Late", "trigger": ["person"], "args": []},
        ]})

        def run(steps):
            cs = [s["c"] for s in steps]
            waited = any(s["c"] == "Wait" and s["a"].get("s", 0) >= 60 for s in steps)
            closed = "End" in cs
            out_steps, calls, total = [], {}, 0
            for i, s in enumerate(steps):
                c = s["c"]
                if c == "Begin":
                    skip, cost = (0, 4000) if closed and cs.index("End") > i else (1, 0)
                elif c == "Late":
                    skip, cost = (0, 5000) if waited else (1, 0)
                else:
                    skip, cost = 0, 20
                total += cost
                out_steps.append({"calls": 1, "skipped": skip, "ins": cost, "sent": 5})
                if not skip and cost > calls.get(c, {"max": 0})["max"]:
                    calls[c] = {"max": cost, "max_step": i, "max_at": 0}
            return {"ok": True, "odd": 0, "spent": max(10, total), "calls": calls, "steps": out_steps}

        e = real_engine(sc, run, test=self)
        ctl = engine.Budget(e, max_ins=None, phases=("wake",))
        with ctl.phase("wake", ins=5e9):
            res = wake.wake(e, ctl)
        by_call = {r["call"]: r for r in res}
        self.assertEqual([z["c"] for z in by_call["Begin"]["program"]["steps"]], ["Begin", "End"])
        self.assertEqual([z["c"] for z in by_call["Late"]["program"]["steps"]], ["Wait", "Late"])

    def test_loops_search_executes_unfold_on_freshly_woken_call(self):
        sc = Schema({"component": "loopwake", "meters": [], "limits": {}, "calls": [
            {"name": "Prep", "trigger": ["person"], "args": []},
            {"name": "Gated", "trigger": ["person"], "args": []},
        ]})

        def run(steps):
            def leaves(xs):
                for s in xs:
                    if "s" in s:
                        for _ in range(s.get("n", 1)):
                            yield from leaves(s["s"])
                    else:
                        yield s
            prepped = False
            out_steps, calls, total = [], {}, 0
            for i, s in enumerate(leaves(steps)):
                c, n = s["c"], s.get("n", 1)
                if c == "Prep":
                    prepped = True
                    skip, cost = 0, 20
                else:
                    skip, cost = (0, 5000) if prepped else (n, 0)
                ran = n - skip
                ins = cost * ran
                total += ins
                out_steps.append({"calls": n, "skipped": skip, "ins": ins, "sent": 5 * n})
                if ran and cost > calls.get(c, {"max": 0})["max"]:
                    calls[c] = {"max": cost, "max_step": i, "max_at": 0}
            return {"ok": True, "odd": 0, "spent": max(10, total), "calls": calls, "steps": out_steps, "meters": {}, "shape": 1}

        e = real_engine(sc, run, test=self)
        l = loops.Loops(e, 1e8, 0.3, None, 0)
        self.addCleanup(l.journal.file.close)
        unfolded = []
        orig_unfold = l.unfold
        def track_unfold(origin, program, share):
            unfolded.append(program)
            return orig_unfold(origin, program, share)
        l.unfold = track_unfold
        l.search([])
        self.assertTrue(unfolded)
        self.assertTrue(all(isinstance(p, tuple) and len(p) == 2 and p[1] == "Gated" for p in unfolded))
        self.assertTrue(any("Gated" in x.calls for x in l.done.values()))

    def test_trailing_commit_and_budget_exhaustion(self):
        sc = Schema({"component": "commit", "meters": [], "limits": {}, "calls": [
            {"name": "Prep", "trigger": ["person"], "args": []},
            {"name": "Gated", "trigger": ["person"], "args": []},
            {"name": "Commit", "trigger": ["person"], "args": []},
        ]})

        def run(steps):
            cs = [s["c"] for s in steps]
            has_commit = cs and cs[-1] == "Commit"
            prepped = False
            out_steps, calls, total = [], {}, 0
            for i, s in enumerate(steps):
                c = s["c"]
                if c == "Prep":
                    prepped = True
                    skip, cost = 0, 20
                elif c == "Gated":
                    skip, cost = (0, 8000) if prepped and has_commit else (1, 0)
                else:
                    skip, cost = 0, 30
                total += cost
                out_steps.append({"calls": 1, "skipped": skip, "ins": cost, "sent": 5})
                if not skip and cost > calls.get(c, {"max": 0})["max"]:
                    calls[c] = {"max": cost, "max_step": i, "max_at": 0}
            return {"ok": True, "odd": 0, "spent": max(10, total), "calls": calls, "steps": out_steps}

        e = real_engine(sc, run, test=self)
        ctl0 = engine.Budget(e, max_ins=None, phases=("wake",))
        with ctl0.phase("wake", ins=0):
            self.assertEqual(wake.wake(e, ctl0), [])
        self.assertEqual(ctl0.starved(), ["wake"])
        ctl = engine.Budget(e, max_ins=None, phases=("wake",))
        with ctl.phase("wake", ins=5e6):
            res = wake.wake(e, ctl)
        self.assertEqual(len(res), 1)
        self.assertEqual(res[0]["call"], "Gated")
        self.assertEqual(res[0]["cost"], 8000)
        self.assertEqual([z["c"] for z in res[0]["program"]["steps"]], ["Prep", "Gated", "Commit"])
        self.assertLessEqual(e.spent, 5e6)

    def test_matched_handles_negative_more_for_shrinking_forms(self):
        sc = Schema({"component": "shrink", "meters": [], "limits": {}, "calls": [
            {"name": "Key", "trigger": ["person"], "args": []},
            {"name": "Num", "trigger": ["person"], "args": [
                {"name": "k", "kind": "int", "lo": 0, "hi": 10},
                {"name": "mode", "kind": "choice", "options": ["a", "b"]},
            ]},
        ]})
        e = real_engine(sc, lambda steps: {"ok": True, "odd": 0, "spent": 10, "calls": {}, "steps": [{"calls": 1, "skipped": 0, "ins": 10, "sent": 5} for _ in steps]}, test=self)
        ctl = engine.Budget(e, max_ins=None, phases=("wake",))
        w = wake.Waker(e, ctl)
        old = [{"c": "Key", "a": {}, "n": 3}, {"c": "Num", "a": {"k": 4, "mode": 0}, "n": 1}]
        shrunk = [{"c": "Key", "a": {}, "n": 2}, {"c": "Num", "a": {"k": 4, "mode": 0}, "n": 1}]
        got = w.matched(shrunk, old, reach=3, moving={("Num", "k")}, optional=True)
        ks = {(f[1]["a"]["k"], f[1]["a"]["mode"]) for f in got}
        self.assertIn((3, 0), ks)
        self.assertIn((2, 0), ks)
        self.assertIn((1, 0), ks)
        self.assertIn((3, 1), ks)

    def test_run_tries_does_not_crush_try_cap_on_high_core_machines(self):
        sc = Schema({"component": "manycore", "meters": [], "limits": {}, "calls": [
            {"name": "Work", "trigger": ["person"], "args": []},
        ]})
        seen_max_ins = []
        e = real_engine(sc, lambda steps: {"ok": True, "odd": 0, "spent": 100, "calls": {"Work": {"max": 100, "max_step": 0, "max_at": 0}}, "steps": [{"calls": 1, "skipped": 0, "ins": 100, "sent": 5} for _ in steps]}, budget=1e11, jobs=48, test=self)
        orig_send = e._send
        def capture(exe, prog):
            seen_max_ins.extend(t["max_ins"] for t in prog.get("tries", ()))
            return orig_send(exe, prog)
        e._send = capture
        ctl = engine.Budget(e, max_ins=5e9, phases=("wake",))
        with ctl.phase("wake", ins=5e9):
            wake.run_tries(e, ctl, [[{"c": "Work", "a": {}, "n": 1}]], engine.COST_FIELDS, wake.WAKE_TRY_CAP, wake.WAKE_PER_ASK)
            wake.run_tries(e, ctl, [[{"c": "Work", "a": {}, "n": 1}]] * 8, engine.COST_FIELDS, wake.WAKE_TRY_CAP, wake.WAKE_PER_ASK)
        self.assertEqual(len(seen_max_ins), 9)
        self.assertGreaterEqual(seen_max_ins[0], 5e8)
        self.assertTrue(all(x >= 2e8 for x in seen_max_ins[1:]))

    def test_awake_parameter_skips_probes_at_zero_cost(self):
        sc = Schema({"component": "preawake", "meters": [], "limits": {}, "calls": [
            {"name": f"Op{i}", "trigger": ["person"], "args": [{"name": "m", "kind": "choice", "options": ["a", "b", "c"]}]} for i in range(12)
        ]})
        e = real_engine(sc, lambda steps: {"ok": True, "odd": 0, "spent": 100, "calls": {}, "steps": [{"calls": 1, "skipped": 0, "ins": 100, "sent": 5} for _ in steps]}, test=self)
        ctl = engine.Budget(e, max_ins=1e9, phases=("wake",))
        with ctl.phase("wake", ins=1e9):
            res = wake.wake(e, ctl, covered={f"Op{i}" for i in range(12)})
        self.assertEqual(res, [])
        self.assertEqual(e.asks, 0)
        self.assertEqual(ctl.starved(), [])

    def test_wide_schema_starters_do_not_truncate_late_awake_or_high_int_unlockers(self):
        dummies = [{"name": f"A{i:02d}", "trigger": ["person"], "args": []} for i in range(28)]
        dormant = [{"name": f"M{i:02d}", "trigger": ["person"], "args": []} for i in range(10)]
        sc = Schema({"component": "wide40", "meters": [], "limits": {}, "calls": [
            *dummies,
            *dormant,
            {"name": "ZHigh", "trigger": ["person"], "args": [{"name": "v", "kind": "int", "lo": 0, "hi": 100}]},
            {"name": "ZUnlock", "trigger": ["person"], "args": []},
        ]})

        def run(steps):
            unlocked, high = False, False
            out_steps, calls, total = [], {}, 0
            for i, s in enumerate(steps):
                c, a = s["c"], s["a"]
                if c == "ZUnlock":
                    unlocked = True
                    skip, cost = 0, 20
                elif c == "ZHigh":
                    if a.get("v", 0) >= 100:
                        high = True
                    skip, cost = 0, 20
                elif c == "M00":
                    skip, cost = (0, 5000) if unlocked else (1, 0)
                elif c == "M01":
                    skip, cost = (0, 6000) if high else (1, 0)
                elif c.startswith("M"):
                    skip, cost = 1, 0
                else:
                    skip, cost = 0, 20
                total += cost
                out_steps.append({"calls": 1, "skipped": skip, "ins": cost, "sent": 5})
                if not skip and cost > calls.get(c, {"max": 0})["max"]:
                    calls[c] = {"max": cost, "max_step": i, "max_at": 0}
            return {"ok": True, "odd": 0, "spent": max(10, total), "calls": calls, "steps": out_steps}

        e = real_engine(sc, run, test=self)
        ctl = engine.Budget(e, max_ins=None, phases=("wake",))
        with ctl.phase("wake", ins=5e9):
            res = wake.wake(e, ctl)
        by_call = {r["call"]: r for r in res}
        self.assertIn("M00", by_call)
        self.assertIn("M01", by_call)
        self.assertEqual([z["c"] for z in by_call["M00"]["program"]["steps"]], ["ZUnlock", "M00"])
        self.assertEqual([z["c"] for z in by_call["M01"]["program"]["steps"]], ["ZHigh", "M01"])

    def test_wake_cli_main_and_loops_covered_zero_ask_skip(self):
        import json, unittest.mock as mock
        sc = Schema({"component": "cli", "meters": [], "limits": {}, "calls": [
            {"name": "Prep", "trigger": ["person"], "args": []},
            {"name": "Work", "trigger": ["person"], "args": []},
        ]})

        def run(steps):
            prepped = False
            out_steps, calls, total = [], {}, 0
            for i, s in enumerate(steps):
                c = s["c"]
                if c == "Prep":
                    prepped = True
                    skip, cost = 0, 20
                else:
                    skip, cost = (0, 5000) if prepped else (1, 0)
                total += cost
                out_steps.append({"calls": 1, "skipped": skip, "ins": cost, "sent": 5})
                if not skip and cost > calls.get(c, {"max": 0})["max"]:
                    calls[c] = {"max": cost, "max_step": i, "max_at": 0}
            return {"ok": True, "odd": 0, "spent": max(10, total), "calls": calls, "steps": out_steps}

        with tempfile.TemporaryDirectory() as d:
            mem = Path(d) / "cli.jsonl"
            mem.write_text(json.dumps({"what": "find", "n": 1, "target": "call:Prep", "cost": 200000, "program": {"steps": [{"c": "Prep", "a": {}}]}}) + "\n")
            res_json = Path(d) / "find.json"
            res_json.write_text(json.dumps({"results": [{"target": "call:Work", "claim": 200000, "program": {"steps": [{"c": "Prep", "a": {}}, {"c": "Work", "a": {}}]}}]}))
            out_path = Path(d) / "wake.json"
            e = real_engine(sc, run, test=self)
            e.close = lambda: None
            with mock.patch.object(wake, "Engine", lambda *a, **k: e), \
                 mock.patch.object(sys, "argv", ["wake", "cli", str(mem), str(res_json), "--adapter", d, "--budget", "1e9", "--jobs", "1", "--out", str(out_path)]):
                wake.main()
            self.assertEqual(e.asks, 0)
            self.assertEqual(json.loads(out_path.read_text()), {"component": "cli", "seed": 0, "woken": []})
            e2 = real_engine(sc, run, test=self)
            e2.close = lambda: None
            with mock.patch.object(wake, "Engine", lambda *a, **k: e2), \
                 mock.patch.object(sys, "argv", ["wake", "cli", str(mem), "--adapter", d, "--budget", "1e9", "--jobs", "1", "--out", str(out_path)]):
                wake.main()
            wout = json.loads(out_path.read_text())
            got = wout["woken"]
            self.assertEqual([w["call"] for w in got], ["Work"])
            progs, _, _ = loops.given([wout], sc, 1e5)
            self.assertEqual([t for _, t in progs], ["Work"])
        e3 = real_engine(sc, run, test=self)
        l = loops.Loops(e3, 1e8, 0.05, None, 0)
        self.addCleanup(l.journal.file.close)
        l.work = lambda *a, **k: None
        l.search([([{"c": "Prep", "a": {}}], "Prep"), ([{"c": "Prep", "a": {}}, {"c": "Work", "a": {}}], "Work")])
        self.assertEqual(l.budget.slots["wake", "runs"], 0)

    def test_wake_replaces_low_cost_starters_when_expand_jumps(self):
        sc = Schema({"component": "jump", "meters": [], "limits": {}, "calls": [
            {"name": "Add", "trigger": ["person"], "args": [{"name": "tag", "kind": "int", "lo": 0, "hi": 15}]},
            {"name": "Check", "trigger": ["person"], "args": [{"name": "m", "kind": "int", "lo": 1, "hi": 64}]},
        ]})

        def run(steps):
            count, out_steps, calls, total = 0, [], {}, 0
            for i, s in enumerate(steps):
                c, a, n = s["c"], s.get("a", {}), s.get("n", 1)
                if c == "Add":
                    count += n
                    skip, cost = 0, 20 * n
                else:
                    m = a.get("m", 1)
                    if count == m:
                        skip, cost = 0, 500 if m == 1 else 15000 * m
                    else:
                        skip, cost = n, 0
                total += cost
                out_steps.append({"calls": n, "skipped": skip, "ins": cost, "sent": 5 * n})
                if not skip and cost > calls.get(c, {"max": 0})["max"]:
                    calls[c] = {"max": cost, "max_step": i, "max_at": 0}
            return {"ok": True, "odd": 0, "spent": max(10, total), "calls": calls, "steps": out_steps}

        e = real_engine(sc, run, test=self)
        ctl = engine.Budget(e, max_ins=5e7, phases=("wake",))
        with ctl.phase("wake", ins=5e7):
            got = wake.wake(e, ctl)
        self.assertEqual(len(got), 1)
        self.assertEqual(got[0]["call"], "Check")
        self.assertGreaterEqual(got[0]["cost"], 30000)
        self.assertEqual(got[0]["moving"], [["Check", "m"]])
        low_seed = [[{"c": "Add", "a": {"tag": 0}, "n": 2}, {"c": "Check", "a": {"m": 2}, "n": 1}]]
        e2 = real_engine(sc, run, test=self)
        ctl2 = engine.Budget(e2, max_ins=5e7, phases=("wake",))
        with ctl2.phase("wake", ins=5e7):
            got2 = wake.wake(e2, ctl2, programs=low_seed)
        self.assertEqual(len(got2), 1)
        self.assertEqual(got2[0]["call"], "Check")
        self.assertGreaterEqual(got2[0]["cost"], 30000)

    def test_run_tries_preserves_partial_completed_batch(self):
        sc = Schema({"component": "part", "meters": [], "limits": {}, "calls": [
            {"name": "Work", "trigger": ["person"], "args": []},
        ]})
        e = real_engine(sc, lambda steps: {"ok": True, "odd": 0, "spent": 10, "calls": {}, "steps": []}, test=self)
        first = {"ok": True, "spent": 25, "calls": {"Work": {"max": 25}}, "steps": [{"calls": 1, "skipped": 0, "ins": 25}]}
        e._send = lambda exe, prog: {"ok": True, "stopped": True, "spent": 25, "tries": [first]}
        ctl = engine.Budget(e, max_ins=1e8, phases=("wake",))
        with ctl.phase("wake", ins=1e8):
            got = wake.run_tries(e, ctl, [[{"c": "Work", "a": {}, "n": 1}]] * 3, engine.COST_FIELDS, wake.WAKE_TRY_CAP, wake.WAKE_PER_ASK)
        self.assertEqual(got, [first, None, None])
        e2 = real_engine(sc, lambda steps: {"ok": True, "odd": 0, "spent": 10, "calls": {}, "steps": []}, test=self)
        ctl2 = engine.Budget(e2, max_ins=0.5, phases=("wake",))
        with ctl2.phase("wake", ins=0.5):
            got2 = wake.run_tries(e2, ctl2, [[{"c": "Work", "a": {}, "n": 1}]], engine.COST_FIELDS, wake.WAKE_TRY_CAP, wake.WAKE_PER_ASK)
        self.assertEqual(got2, [None])
        self.assertEqual(e2.asks, 0)

    def test_wide_schema_ranks_covered_multi_step_calls_for_starters_seeds_and_trailers(self):
        dummies = [{"name": f"D{i:02d}", "trigger": ["person"], "args": []} for i in range(36)]
        dormant = [{"name": f"M{i:02d}", "trigger": ["person"], "args": []} for i in range(10)]
        sc = Schema({"component": "widecov", "meters": [], "limits": {}, "calls": [
            {"name": "AAwake", "trigger": ["person"], "args": []},
            *dummies,
            *dormant,
            {"name": "ZCov", "trigger": ["person"], "args": []},
            {"name": "ZTrail", "trigger": ["person"], "args": []},
        ]})

        def run(steps):
            cs = [s["c"] for s in steps]
            has_cov = "ZCov" in cs
            has_awake = "AAwake" in cs
            has_trail = bool(cs and cs[-1] == "ZTrail")
            out_steps, calls, total = [], {}, 0
            for i, s in enumerate(steps):
                c = s["c"]
                if c == "M00":
                    skip, cost = (0, 5000) if has_cov else (1, 0)
                elif c == "M01":
                    skip, cost = (0, 6000) if has_awake and has_trail else (1, 0)
                elif c in ("AAwake", "ZCov", "ZTrail"):
                    skip, cost = 0, 20
                else:
                    skip, cost = 1, 0
                total += cost
                out_steps.append({"calls": 1, "skipped": skip, "ins": cost, "sent": 5})
                if not skip and cost > calls.get(c, {"max": 0})["max"]:
                    calls[c] = {"max": cost, "max_step": i, "max_at": 0}
            return {"ok": True, "odd": 0, "spent": max(10, total), "calls": calls, "steps": out_steps}

        e = real_engine(sc, run, test=self)
        ctl = engine.Budget(e, max_ins=None, phases=("wake",))
        w = wake.Waker(e, ctl)
        rel = [f[0]["c"] for f in w._relevant_seeds("M01", {"AAwake"}, {"ZCov"})]
        self.assertEqual(rel[:2], ["AAwake", "ZCov"])
        with ctl.phase("wake", ins=5e9):
            res = w.run(covered={"AAwake", "ZCov", "ZTrail"}, awake={"AAwake"})
        by_call = {r["call"]: r for r in res}
        self.assertIn("M00", by_call)
        self.assertEqual([z["c"] for z in by_call["M00"]["program"]["steps"]], ["ZCov", "M00"])
        self.assertIn("M01", by_call)
        self.assertEqual([z["c"] for z in by_call["M01"]["program"]["steps"]], ["AAwake", "M01", "ZTrail"])

    def test_non_finish_loops_with_programs_skips_wake_phase(self):
        sc = Schema({"component": "nofin", "meters": [], "limits": {}, "calls": [
            {"name": "Prep", "trigger": ["person"], "args": []},
            {"name": "Work", "trigger": ["person"], "args": []},
            {"name": "Dormant", "trigger": ["person"], "args": []},
        ]})

        def run(steps):
            prepped = False
            out_steps, calls, total = [], {}, 0
            for i, s in enumerate(steps):
                c = s["c"]
                if c == "Prep":
                    prepped = True
                    skip, cost = 0, 20
                elif c == "Work":
                    skip, cost = 0, 500
                else:
                    skip, cost = (0, 5000) if prepped else (1, 0)
                total += cost
                out_steps.append({"calls": 1, "skipped": skip, "ins": cost, "sent": 5})
                if not skip and cost > calls.get(c, {"max": 0})["max"]:
                    calls[c] = {"max": cost, "max_step": i, "max_at": 0}
            return {"ok": True, "odd": 0, "spent": max(10, total), "calls": calls, "steps": out_steps}

        e = real_engine(sc, run, test=self)
        l = loops.Loops(e, 1e8, 0.05, None, 0)
        self.addCleanup(l.journal.file.close)
        l.work = lambda *a, **k: None
        l.search([([{"c": "Work", "a": {}}], "Work")])
        self.assertEqual(l.budget.slots["wake", "entered"], 0)
        self.assertEqual(l.budget.slots["wake", "runs"], 0)
        self.assertEqual(l.budget.starved(), [])


if __name__ == "__main__":
    unittest.main()
