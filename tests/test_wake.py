import itertools
import mmap
import random
import sys
import tempfile
import threading
import types
import unittest
import unittest.mock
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

    def test_a_call_whose_programs_are_refused_is_asleep_until_a_given_one_prepares_it(self):
        sc = Schema({"component": "refusing", "meters": [], "limits": {}, "calls": [
            {"name": "Put", "trigger": ["person"], "args": [{"name": "v", "kind": "int", "lo": 0, "hi": 1000}]},
            {"name": "Stop", "trigger": ["person"], "args": []},
            {"name": "Use", "trigger": ["person"], "args": []},
            {"name": "End", "trigger": ["person"], "finish": True, "args": []},
        ]})

        def run(steps):
            calls, out, have = {}, [], []
            for i, s in enumerate(steps):
                stopped = any(z["c"] == "Stop" for z in steps[:i])
                refused = s["c"] == "End" and not stopped and any(z["c"] == "Use" and have[:j].count(371) < 2 for j, z in enumerate(steps[:i]))
                have.append(s.get("a", {}).get("v"))
                ins = 0 if s["c"] == "Use" else 5000 if s["c"] == "End" and not refused and not stopped and "Use" in calls else 10
                if ins == 5000:
                    calls["Use"]["max"] = 20
                calls[s["c"]] = {"max": ins, "max_step": i, "max_at": 0}
                out.append({"calls": 1, "skipped": 0, "ins": ins, "sent": 1, **({"refused": 1} if refused else {})})
            return {"ok": True, "odd": 0, "spent": 100, "calls": calls, "steps": out}

        def woken(programs):
            e = real_engine(sc, run, test=self)
            ctl = engine.Budget(e, max_ins=None, phases=("wake",))
            with ctl.phase("wake", ins=1e7):
                return {(w["call"], w["cost"]) for w in wake.wake(e, ctl, programs)}
        put = {"c": "Put", "a": {"v": 371}, "n": 1}
        self.assertEqual(woken([]), set())
        self.assertEqual(woken([[put, put, {"c": "Use", "a": {}, "n": 1}]]), {("Use", 5000)})

    def test_a_call_that_the_closing_call_did_not_come_to_is_not_awake(self):
        sc = Schema({"component": "stack", "meters": [], "limits": {}, "calls": [
            *({"name": n, "trigger": ["person"], "args": []} for n in ("Halt", "Lay", "Put", "Use")),
            {"name": "End", "trigger": ["person"], "finish": True, "args": []},
        ]})

        def run(steps):
            ran, refused, written = {}, False, [s["c"] for s in steps if s["c"] != "End" for _ in range(s.get("n", 1))]
            for n in written:
                ran[n] = 100
                refused = n == "Use" and not {"Lay", "Put"} <= {*ran}
                if n == "Halt" or refused:
                    break
            total = 1000 + sum(ran.values())
            out = [{"calls": s.get("n", 1), "skipped": 0, "ins": 5, "sent": 1} for s in steps]
            out[-1].update({"ins": total, **({"refused": 1} if refused else {})})
            calls = {n: {"max": 5, "max_step": 0, "max_at": 0} for n in written} | {"End": {"max": total, "max_step": len(steps) - 1, "max_at": 0}}
            return {"ok": True, "odd": 0, "spent": 100, "calls": calls, "steps": out, "whole": {"End": {"End": {"max": total, "max_step": len(steps) - 1, "max_at": 0, "with": {"End": 1000, **ran}}}}}

        e = real_engine(sc, run, test=self)
        ctl = engine.Budget(e, max_ins=None, phases=("wake",))
        with ctl.phase("wake", ins=1e9):
            forms = {w["call"]: [z["c"] for z in w["program"]["steps"]] for w in wake.wake(e, ctl)}
        self.assertEqual(sorted(set(forms["Use"])), ["Lay", "Put", "Use"])

    def test_an_accepted_form_that_does_nothing_is_developed_until_the_call_works(self):
        plain = [{"name": f"Plain{i}", "trigger": ["person"], "args": []} for i in range(8)]
        sc = Schema({"component": "counted", "meters": [], "limits": {}, "calls": [
            {"name": "Num", "trigger": ["person"], "args": [{"name": "v", "kind": "int", "lo": 0, "hi": 100}]},
            {"name": "Part", "trigger": ["person"], "args": []},
            {"name": "Mark", "trigger": ["person"], "args": []},
            {"name": "Again", "trigger": ["person"], "args": []},
            *plain,
            {"name": "Work", "trigger": ["person"], "args": []},
            {"name": "End", "trigger": ["person"], "finish": True, "args": []},
        ]})

        def run(steps):
            stack, own, good = [], {}, True
            again = 1 + sum(s.get("n", 1) for s in steps if s["c"] == "Again")
            for s in steps:
                for _ in range(s.get("n", 1) if good and s["c"] != "End" else 0):
                    c = s["c"]
                    own[c] = own.get(c, 0) + 100 * again
                    if c == "Num":
                        stack.append(s.get("a", {}).get("v", 0))
                    elif c in ("Part", "Mark"):
                        stack.append(c)
                    elif c.startswith("Plain"):
                        good = good and bool(stack) and type(stack.pop()) is int
                    elif c == "Work":
                        groups = []
                        for kind in ("Part", "Mark"):
                            n = stack.pop() if stack else "nothing"
                            good = good and type(n) is int and n <= len(stack)
                            groups.append(stack[len(stack) - n:] if good and n else [])
                            good = good and all(x == kind for x in groups[-1])
                            stack = stack[:len(stack) - n] if good else stack
                        good = good and len(groups[1]) <= len(groups[0])
                        if good:
                            own[c] += 50000 * len(groups[1]) * again
            total = 3000 + sum(own.values())
            most = max(own, key=own.get, default="End")
            part = most if own.get(most, 0) > 3000 else "End"
            out = [{"calls": s.get("n", 1), "skipped": 0, "ins": 0, "sent": 1} for s in steps]
            out[-1].update({"ins": total, **({} if good else {"refused": 1})})
            return {"ok": True, "odd": 0, "spent": 100, "steps": out, "calls": {n: {"max": 1, "max_step": 0, "max_at": 0} for n in own} | {"End": {"max": 3000, "max_step": len(steps) - 1, "max_at": 0}},
                    "whole": {"End": {part: {"max": total, "max_step": len(steps) - 1, "max_at": 0, "with": {"End": 3000, **own}}}}}

        def woken(programs=(), covered=()):
            e = real_engine(sc, run, test=self)
            ctl = engine.Budget(e, max_ins=None, phases=("wake",))
            with ctl.phase("wake", ins=1e8):
                got = [w for w in wake.wake(e, ctl, programs, covered=covered) if w["call"] == "Work"]
            return got
        by_chance = [{"c": c, "a": {"v": v} if c == "Num" else {}, "n": n} for c, v, n in (("Mark", 0, 2), ("Num", 2, 1), ("Part", 0, 2), ("Again", 0, 1), ("Num", 2, 1), ("Work", 0, 1), ("Plain0", 0, 1))]
        by_chance.insert(0, {"c": "Num", "a": {"v": 0}, "n": 1})
        for programs, covered in (((), ()), ((), {"Work"}), ([by_chance], {"Work"})):
            clean = [w for w in woken(programs, covered) if [z["c"] for z in w["program"]["steps"]] == ["Mark", "Num", "Part", "Num", "Work"]]
            self.assertTrue(clean and clean[0]["cost"] >= 50000 and ["Num", "v"] in clean[0]["moving"])

    def test_a_built_form_is_kept_beside_costlier_ones_only_if_it_ran(self):
        rows = [(1000, "found"), (500, "built"), (10, "cheap")]
        self.assertEqual(wake.as_costly(rows, (500, True)), rows[:2])
        self.assertEqual(wake.as_costly(rows, (0, False)), rows[:1])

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
        ticks = itertools.count(1e6, 1e-5)
        clock = unittest.mock.patch.object(loops, "time", types.SimpleNamespace(time=lambda: next(ticks), sleep=lambda seconds: None))
        clock.start()
        self.addCleanup(clock.stop)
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
        with ctl.phase("wake", ins=1e8):
            res = wake.wake(e, ctl)
        self.assertEqual(len(res), 1)
        self.assertEqual(res[0]["call"], "Gated")
        self.assertEqual(res[0]["cost"], 8000)
        self.assertEqual([z["c"] for z in res[0]["program"]["steps"]], ["Prep", "Gated", "Commit"])
        self.assertLessEqual(e.spent, 5e6)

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
        with ctl.phase("wake", ins=2e6):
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


if __name__ == "__main__":
    unittest.main()
