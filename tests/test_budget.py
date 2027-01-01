import json
import math
import mmap
import os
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
import pairs
import recipes
import rounds
import take

OUTSIDE = {"sent": {"name": "bytes", "speed": 10**7}, "prices": [], "triggers": {"person": 0, "batch": 700}, "waits": [60, 3000, 86400]}


def Schema(raw):
    return engine.Schema({**OUTSIDE, **raw})


def mock_engine(budget=1000, record=True):
    e = engine.Engine.__new__(engine.Engine)
    e.budget, e.setting, e.record_finds, e.until, e.own, e.budget_ctl = budget, [], record, None, 0, None
    e.sums = engine.Shared({"spent": 0, "held": 0, "runs": 0, "heap": 0, "full": 0, "lost": 0})
    e.lock = threading.RLock()
    e.recorded = []
    e.record = lambda p, a, spent: e.recorded.append((p, a, spent))
    e._send = lambda exe, p: {"ok": True, "spent": 40, "calls": {}}
    return e


class BudgetTest(unittest.TestCase):
    def test_a_recorded_run_asks_for_all_that_the_estimate_needs(self):
        e = mock_engine()
        for program in ({"steps": []}, {"steps": [], "loop": {}}):
            e.ask(program, 50)
        plain, loop = (set(p["only"]) for p, *_ in e.recorded)
        self.assertEqual(plain - loop, {"max_kins", "max_l2"})

    def test_a_try_behind_a_state_says_nothing_of_the_kernel(self):
        def run(steps):
            e, call = mock_engine(), {"max": 9000, "max_step": 0, "max_at": 0, "max_kins": 5000, "max_l2": 0}
            e._send = lambda exe, p: {"ok": True, "spent": 40, "calls": {"Add": {**call}}, "tries": [{"ok": True, "calls": {"Add": {**call}}, "steps": [{"kins": 5000, "l2": 0}], "loop": {"kins": [7, 8]}, "tries": [{"ok": True, "calls": {"Add": {**call}}}]}]}
            a = e.ask({"steps": steps, "tries": [{"steps": []}]}, 50)
            t = a["tries"][0]
            return [engine.counts(x)["Add"][1] for x in (a, t, t["tries"][0])], t["steps"][0].get("kins"), t["loop"]["kins"]
        self.assertEqual(run([{"c": "Fill"}]), ([5000, None, None], None, [0, 0]))
        self.assertEqual(run([]), ([5000, 5000, 5000], 5000, [7, 8]))

    def test_finds_behind_a_call_of_the_operator_are_kept_apart(self):
        schema = Schema({"component": "c", "limits": {}, "meters": [], "calls": [{"name": n, "trigger": [t], "args": []} for n, t in (("Add", "person"), ("Look", "person"), ("Open", "operator"))]})
        e = engine.Engine.__new__(engine.Engine)
        e.schema, e.cheap, e.best, e.seen, e.journal = schema, 1e9, {}, {}, engine.Journal()
        e.journal.on.update(best=e.keep, seen=e.see)
        one = lambda c: {"c": c, "a": {}}

        def ran(steps, **costs):
            at = [z["c"] for z in steps]
            e.record({"steps": steps}, {"odd": 0, "spent": 9, "calls": {n: {"max": v, "max_step": at.index(n), "max_at": 0} for n, v in costs.items()}, "steps": [{}] * len(steps)}, 9)
        ran([one("Add")], Add=10 ** 6)
        ran([one("Look"), one("Open")], Look=5000, Open=9 * 10 ** 9)
        before = {k: [f.cost for f in l] for k, l in e.best.items()}
        ran([one("Open"), one("Add"), one("Look")], Add=9 * 10 ** 8, Look=5100, Open=1)
        self.assertEqual({k: [f.cost for f in l] for k, l in e.best.items() if k[1] != engine.OUTSIDE}, {**before, ("Open", False): [9 * 10 ** 9, 1]})
        self.assertEqual({n: l[0].cost for n, l in e.finds(engine.OUTSIDE).items()}, {"Add": 9 * 10 ** 8, "Look": 5100})
        self.assertEqual({n: l[0].cost for n, l in e.finds().items()}, {"Add": 10 ** 6, "Look": 5000, "Open": 9 * 10 ** 9})
        f = find.Finish.__new__(find.Finish)
        f.e, f.held = e, lambda finds: ([(t, l[0]._replace(seeds=[1, 1])) for t, l in finds.items()], {})
        e.sums = engine.Shared({"spent": 0})
        e.budget, e.map = 1e9, lambda g, items: [g(x) for x in items]

        def answer(steps):
            last, opened = steps[-1]["c"], any(z["c"] == "Open" for z in steps)
            cost = {"Add": 9 * 10 ** 8 if opened else 10 ** 6, "Look": 5100}[last] if steps[-1]["c"] in ("Add", "Look") else 1
            calls = {z["c"]: {"max": {"Add": 9 * 10 ** 8 if opened else 10 ** 6, "Look": 5100, "Open": 1}[z["c"]], "max_step": i, "max_at": 0} for i, z in enumerate(steps)}
            return {"ok": True, "odd": 0, "spent": cost, "calls": calls, "steps": [{} for _ in steps]}
        e.ask = lambda program, cap, limit=1: answer(program["steps"])
        rows = f.behind({n: l[0] for n, l in e.finds().items()}, 100)
        self.assertEqual([(r["target"], r["a"], r["operator"], r["claim"]) for r in rows], [("call:Add", "Open", True, 9 * 10 ** 8)])
        line, = take.lines_of_result({"results": rows}, "search 1")
        self.assertEqual((line["a"], line["operator"], line["cost"]), ("Open", True, 9 * 10 ** 8))
        count = {"c": "Look", "a": {}, "n": 7}
        for cheap, refused, want in ((9 * 10 ** 8, 0, [("call:Add", None, None)]), (9 * 10 ** 8, 1, [("call:Add", "Open", True)]), (10 ** 6, 0, [("call:Add", "Open", True)])):
            e.ask = lambda program, cap, limit=1: {"ok": True, "odd": 0, "spent": 9, "calls": {"Add": {"max": 9 * 10 ** 8 if len(program["steps"]) == 3 else cheap, "max_step": len(program["steps"]) - 1, "max_at": 0}}, "steps": [{"refused": refused * (len(program["steps"]) == 2)} for _ in program["steps"]]}
            e.best = {("Add", engine.OUTSIDE): [find.Find(9 * 10 ** 8, 9, {"steps": [one("Open"), count, one("Add")]}, at=(2, 0))]}
            rows = f.behind({"Add": find.Find(10 ** 6, 9, {"steps": [one("Add")]})}, 100)
            self.assertEqual([(r["target"], r.get("a"), r.get("operator")) for r in rows], want)
            self.assertEqual(rows[0]["step"], 2 if want[0][2] else 1)
            self.assertEqual([z["c"] for z in rows[0]["program"]["steps"]], ["Open", "Look", "Add"] if want[0][2] else ["Look", "Add"])

    def test_a_slow_find_from_the_beginning_is_not_confirmed_behind_the_state_of_another(self):
        fill, steps = {"c": "Fill", "a": {}}, lambda n: [{"c": "Add", "a": {"n": n}}]
        behind = find.Find(900, 90, {"steps": [fill, *steps(1)]}, 1, 50)
        plain, slow = find.Find(800, 90, {"steps": [fill, *steps(2)]}), find.Find(800, 90, {"steps": [fill, *steps(3)]}, other=(100, 700, 0))
        heads = find.shared_heads([behind, plain, slow])
        self.assertEqual([heads[f.text][1].skip for f in (behind, plain, slow)], [1, 1, 0])

    def test_child_phase_clamps_and_distinguishes_starvation_from_empty_work(self):
        now = [100.0]
        fake = types.SimpleNamespace(spent=50, until=None, budget=1000)
        b = engine.Budget(fake, max_ins=200, deadline=110.0, clock=lambda: now[0], phases=("outer", "inner", "inapplicable", "zero", "rejected"))
        with b.phase("outer", ins=100, seconds=8.0, workers=4):
            self.assertEqual(b.max_ins, 150)
            self.assertEqual(fake.until, 108.0)
            with b.phase("inner", ins=500, seconds=50.0):
                self.assertEqual(b.max_ins, 150)
                self.assertEqual(fake.until, 108.0)
                b.record_ask(25)
                fake.spent += 25
            now[0] = 102.0
        self.assertEqual(b.proc_s("outer"), 8.0)
        with b.phase("inapplicable", ins=10):
            pass
        with b.phase("zero", ins=0):
            pass
        with b.phase("rejected", ins=10):
            b.record_reject()
        self.assertEqual(b.starved(), ["zero", "rejected"])
        self.assertNotIn("inapplicable", b.starved())
        self.assertEqual(b.slots["outer", "runs"], 1)
        self.assertEqual(b.slots["outer", "spent"], 25)
        self.assertIn("STARVED: zero, rejected", b.summary())

    def test_a_phase_whose_state_is_too_expensive_to_begin_is_named(self):
        fake = types.SimpleNamespace(spent=0, until=None, budget=1000)
        b = engine.Budget(fake, phases=("pairs",))
        with b.phase("pairs", ins=100):
            self.assertFalse(pairs.cross_states(fake, [(frozenset("a"), [], 60)], 100, None))
        self.assertEqual(b.starved(), ["pairs"])

    def test_engine_ask_enforces_budget_ceilings_rejects_and_record_flag(self):
        e = mock_engine(budget=100, record=False)
        b = engine.Budget(e, max_ins=None, phases=("search", "finish", "improve", "measure", "starved"))
        with b.phase("search", ins=100):
            self.assertIsNotNone(e.ask({"steps": []}, 50))
            self.assertEqual(e.recorded, [])
        e.record_finds = True
        with b.phase("finish", ins=100):
            with b.phase("improve", ins=max(0.0, 100 - e.spent)):
                self.assertIsNone(e.ask({"steps": []}, 80))
                self.assertIsNotNone(e.ask({"steps": []}, 50))
                self.assertEqual(len(e.recorded), 1)
        with b.phase("measure", ins=60):
            self.assertIsNotNone(e.ask({"steps": []}, 50))
        with b.phase("starved", ins=10):
            self.assertIsNone(e.ask({"steps": []}, 50))
        self.assertEqual(b.starved(), ["starved"])
        e2 = mock_engine(budget=1e10, record=False)
        e2.sums["spent"] = 87984
        b2 = engine.Budget(e2, max_ins=None, phases=("begin",))
        with b2.phase("begin", ins=4e8):
            self.assertIsNotNone(e2.ask({"steps": []}, int(4e8), limit=(87984 + 4e8) / 1e10))
        self.assertIsNotNone(e2.ask({"steps": []}, int(4e8), limit=math.inf))
        self.assertEqual(b2.starved(), [])

    def test_budget_shared_slots_survive_os_fork(self):
        fake = types.SimpleNamespace(spent=0, until=None, budget=1000)
        b = engine.Budget(fake, max_ins=1000, phases=("work",))
        pid = os.fork()
        if not pid:
            with b.account("work"):
                b.record_ask(42)
            os._exit(0)
        os.waitpid(pid, 0)
        self.assertEqual(b.slots["work", "runs"], 1)
        self.assertEqual(b.slots["work", "spent"], 42)
        self.assertEqual(b.starved(), [])

    def test_a_keeper_that_ended_is_started_again_once_for_a_request(self):
        text = """#!/usr/bin/env python3
import os, socket
door, there = socket.socket(fileno=0), []
while True:
    s = door.accept()[0]
    name = s.recv(16).decode()
    new = name and name not in there
    if name == "e" * 16:
        os._exit(1)
    s.sendall(" ".join(["01"[bool(new)], *there]).encode() + b"\\n")
    there += [name] * bool(new)
    while name and s.recv(4096):
        pass
    if name:
        s.sendall(b'{"ok":true,"spent":%d}' % os.getpid())
    s.close()
"""
        with tempfile.TemporaryDirectory() as folder:
            worker = Path(folder) / "worker"
            worker.write_text(text)
            worker.chmod(0o755)
            k, (answers, tell), (go, held) = engine.Keeper(worker), os.pipe(), os.pipe()
            ask = lambda state: k.ask(state, {"steps": []}, {"tries": []})

            def end():
                k.process.kill()
                k.process.wait()
            try:
                first = ask("a" * 16)
                k.ask()
                self.assertTrue(k.has("a" * 16))
                end()
                k.ask()
                self.assertFalse(k.has("a" * 16))
                self.assertNotEqual(ask("b" * 16)["spent"], first["spent"])
                self.assertEqual(k.ended[0], 1)
                self.assertEqual(ask("e" * 16), {"ok": False, "spent": 0})
                self.assertEqual(k.there, set())
                self.assertTrue(ask("a" * 16)["ok"])
                end()
                before = k.ended[0]
                pids = []
                for _ in range(4):
                    pids.append(os.fork())
                    if not pids[-1]:
                        try:
                            os.close(held)
                            os.write(tell, b"%d\n" % ask("a" * 16)["spent"])
                            os.read(go, 1)
                            k.close()
                        finally:
                            os._exit(0)
                os.close(tell)
                got = b""
                while got.count(b"\n") < 4 and (part := os.read(answers, 100)):
                    got += part
                os.close(held)
                for pid in pids:
                    os.waitpid(pid, 0)
                self.assertEqual((len(got.split()), len(set(got.split())), k.ended[0]), (4, 1, before + 1))
                self.assertTrue(ask("a" * 16)["ok"])
                self.assertEqual(k.ended[0], before + 2)
            finally:
                k.close()
                os.close(answers)
                os.close(go)

    def test_recipes_keep_propagates_learned_ints_via_journal(self):
        s = Schema({"component": "cmp", "meters": [], "limits": {}, "calls": [
            {"name": "Go", "trigger": ["person"], "args": [{"name": "k", "kind": "int", "lo": 0, "hi": 10000}]},
        ]})
        places = memoryview(mmap.mmap(-1, engine.PLACES_PER_CALL * engine.PLACE_BYTES)).cast("I")
        e = types.SimpleNamespace(schema=s, places=places, journal=engine.Journal(), jobs=1, budget=1e9)
        r = recipes.Recipes(e, 1, compared=True)
        e.journal.tell("recipe", "Go", [{"c": "Go", "a": {"k": 4321}}], [])
        self.assertIn(4321, s.calls["Go"]["args"][0]["learned"])
        self.assertIn(["Go", "k", 4321], r.learned())

    def test_pairs_tries_unclamped_caps_and_keeper_eviction_retry(self):
        s = Schema({"component": "p", "meters": [], "limits": {}, "calls": [
            {"name": "Go", "trigger": ["person"], "args": []},
        ]})
        caps = []

        class FakeKeeper:
            def has(self, state):
                return True

        seen_jobs = []

        def ask(program, cap, limit=None, exe="worker", state=None):
            caps.append(cap)
            seen_jobs.append(program["tries"])
            if len(caps) == 1:
                return {"ok": True, "stopped": True, "spent": cap, "tries": []}
            return {"ok": True, "spent": 100, "setup": 1e8, "tries": [{"ok": True}]}

        e = types.SimpleNamespace(schema=s, spent=0, budget=1e12, keeper=FakeKeeper(), ask=ask)
        p = pairs.PairsBehindState(e, [{"c": "Go", "a": {}}], lambda *_: None, money=1e11, price=1e8)
        jobs = [{"steps": [{"c": "Go", "a": {}}], "max_ins": int(2e10), "tries": [{"max_ins": int(5e9)} for _ in range(8)]}]
        got = p.tries(jobs)
        self.assertEqual(got, [{"ok": True}])
        self.assertEqual(caps, [int(3e10 + engine.TRY_SLACK), int(2 * 1e8 + engine.SHORT_RUN_CAP + 3e10 + engine.TRY_SLACK)])
        self.assertEqual(seen_jobs[0][0]["max_ins"], int(2e10))
        self.assertEqual([t["max_ins"] for t in seen_jobs[0][0]["tries"]], [int(5e9)] * 8)

    def test_memory_woken_program_contract_rounds_validation_and_empty_jsonl(self):
        raw = {**OUTSIDE, "component": "toy", "meters": [], "limits": {}, "calls": [
            {"name": "Set", "trigger": ["setting"], "args": [{"name": "m", "kind": "int", "lo": 0, "hi": 1}]},
            {"name": "Pre", "trigger": ["person"], "args": [{"name": "x", "kind": "int", "lo": 0, "hi": 10}]},
            {"name": "Wake", "trigger": ["person"], "args": []},
        ]}
        with tempfile.TemporaryDirectory() as d:
            folder = Path(d) / "toy"
            folder.mkdir()
            (folder / "schema.json").write_text(json.dumps(raw))
            comp = rounds.Component("toy", folder, types.SimpleNamespace(memory=d))
            comp.memory.worker("v1")
            rows = take.lines_of_result({
                "results": [],
                "woken": [
                    {"call": "Wake", "cost": 1000, "steps": [{"c": "Set", "a": {"m": 1}}, {"c": "Pre", "a": {"x": 1}}, {"c": "Wake", "a": {}}]},
                    {"call": "Wake", "cost": 5000, "steps": [{"c": "Set", "a": {"m": 1}}, {"c": "Pre", "a": {"x": 9}}, {"c": "Wake", "a": {}}]},
                    {"call": "Wake", "cost": 9999, "steps": [{"c": "GoneCall", "a": {}}, {"c": "Wake", "a": {}}]},
                ],
            }, "find 1")
            comp.add(rows)
            woken = comp.memory.of("woken")
            self.assertEqual(len(woken), 1)
            self.assertEqual(woken[0]["cost"], 5000)
            self.assertIn("settings", woken[0])
            self.assertIn("program", woken[0])
            loaded, _ = take.read_memory_inputs([str(comp.memory.path)])
            self.assertEqual(set(loaded["woken"][0]), {"call", "cost", "program"})
            self.assertTrue(comp.memory.worker("v2"))
            self.assertEqual(comp.memory.of("woken"), [])
            empty = Path(d) / "empty.jsonl"
            empty.write_text("")
            self.assertEqual(list(take.read_component_programs([str(empty)])), [])

    def test_object_numbers_first_free_allocates_in_range_on_small_domains(self):
        self.assertEqual(pairs.ObjectNumbers.first_free([0, 49], 49), 1)
        self.assertEqual(pairs.ObjectNumbers.first_free([0, 31], 31), 1)


if __name__ == "__main__":
    unittest.main()
