import collections
import copy
import itertools
import json
import math
import mmap
import random
import subprocess
import sys
import tempfile
import threading
import types
import time
import unittest
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
from unittest import mock

ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / "search"))

import change
import combine
import engine
import find
import measure
import pairs
import recipes
import replay
import shapes
import steps
from engine import PLACE_BYTES, PLACES_PER_CALL, Engine, Find, Journal
from steps import count, finished, last_call, maker_shapes, names, objects, until

OUTSIDE = {"sent": {"name": "bytes", "speed": 10**7}, "prices": [], "triggers": {"person": 0, "batch": 700}, "waits": [60, 3000, 86400]}

RAW = {
    **OUTSIDE,
    "component": "toy",
    "calls": [
        {"name": "Make", "trigger": ["build"], "args": [{"name": "t", "kind": "id", "of": "unit", "lo": 0, "hi": 999}]},
        {"name": "Add", "trigger": ["person"], "args": [{"name": "t", "kind": "id", "of": "unit", "lo": 0, "hi": 999}, {"name": "p", "kind": "id", "of": "person", "lo": 0, "hi": 49}]},
        {"name": "Drop", "trigger": ["batch"], "args": [{"name": "ts", "kind": "list", "of": "unit", "lo": 0, "hi": 999, "max_len": 100}]},
    ],
    "limits": {"MAX": 10},
    "meters": [{"name": "size", "max": 100}],
}


def Schema(raw):
    return engine.Schema({**OUTSIDE, **raw})


class FindTest(unittest.TestCase):
    def test_a_longer_run_that_is_lost_does_not_end_the_search(self):
        add = {"c": "Add", "a": {}, "n": 1}
        f = Find(5000, 10, {"steps": [add], "digest": "none"}, rest=json.dumps({**add, "n": 100}))
        lost = {"ok": True, "spent": 20, "tries": [{"ok": False, "spent": 10}]}
        e = types.SimpleNamespace(budget=1e9, spent=0, finds=lambda: {("call:Add", False): [f]}, ask=lambda *_: lost, map=lambda g, xs: [g(x) for x in xs], journal=types.SimpleNamespace(read=lambda: None), log=lambda *_: None, note=self.fail)
        with mock.patch.object(find, "closing", lambda _: 0):
            find.Finish.longer(types.SimpleNamespace(e=e, end=1e9))

    def test_walk_is_valid(self):
        s = Schema(RAW)
        for seed in range(50):
            for step in recipes.walk(s, random.Random(seed)):
                self.assertEqual(set(step["a"]), {a["name"] for a in s.calls[step["c"]]["args"]})

    def test_instance_stays_in_range(self):
        s = Schema(RAW)
        steps = [{"c": "Make", "a": {"t": 0}}, {"c": "Add", "a": {"t": 0, "p": 0}}, {"c": "Drop", "a": {"ts": [0]}}]
        full = {"unit": (20, 1), "person": (10, 1)}
        for seed in range(300):
            x = find.Instance(steps, random.Random(seed), s)
            before, after = x.render(full, {}, x.room(full, {}), {})
            self.assertTrue(after)
            for step in before + after:
                self.assertGreaterEqual(count(step), 1)
                self.assertLessEqual(count(step), 10**6)

    def test_instance_takes_any_number_of_sizes(self):
        s = Schema(RAW)
        steps = [{"c": "Make", "a": {"t": 0}}, {"c": "Add", "a": {"t": 0, "p": 0}}, {"c": "Drop", "a": {"ts": [1]}}, {"c": "Drop", "a": {"ts": [2]}}]
        x = find.Instance(steps, random.Random(1), s)
        x.size, x.cut = [2, 3, 5], 0
        x.where = {("unit", 0): ("many", 2, 0), ("person", 0): ("many", 0, 0), ("unit", 1): ("many", 1, 0), ("unit", 2): ("many", 2, 0)}
        for step, wide in zip(x.steps, (False, False, True, False)):
            step["wide"], step["own"] = wide, None
        self.assertEqual(x.render({}, {}, x.room({}, {}), {}), ([], [
            {"c": "Make", "a": {"t": {"b": 0, "k": [1]}}, "n": 5},
            {"n": 2, "s": [{"c": "Add", "a": {"t": {"b": 0, "k": [0, 1]}, "p": {"b": 0, "k": [1, 0]}}, "n": 5}]},
            {"c": "Drop", "a": {"ts": {"b": 5, "n": 3, "e": 1}}, "n": 1},
            {"c": "Drop", "a": {"ts": {"b": 8, "k": [1], "n": 1}}, "n": 5},
        ]))

        search = find.Search(Toy(1), 1)
        search.recipes = {"Drop": [steps]}
        full = {"unit": (20, 1), "person": (10, 1)}
        r, placed, changed = random.Random(1), set(), set()
        for _ in range(100):
            y = x
            for _ in range(20):
                old, y = y, search.mutate(r, y)
                self.assertEqual(len(y.size), 3)
                changed.update(i for i in range(3) if y.size[i] != old.size[i])
                placed.update(g for how, g, _ in y.where.values() if how in ("each", "group", "many"))
                self.assertTrue(all(isinstance(z["wide"], bool) for z in y.steps))
                before, after = y.render(full, {}, y.room(full, {}), {})
                self.assertTrue(all(count(z) >= 1 for z in before + after))
        self.assertEqual((placed, changed), ({0, 1, 2}, {0, 1, 2}))
        self.assertEqual((x.size, [z["wide"] for z in x.steps]), ([2, 3, 5], [False, False, True, False]))
        self.assertNotIn("wide", steps[0])

    def test_new_steps_take_the_list_switch_of_their_neighbour(self):
        s = Schema(RAW)
        steps = [{"c": "Add", "a": {"t": 0, "p": 0}}, {"c": "Drop", "a": {"ts": [0]}}]
        search = find.Search(Toy(1), 1)
        search.recipes = {"Drop": [steps]}
        for seed in range(500):
            x = find.Instance(steps, random.Random(seed), s)
            self.assertEqual(len({z["wide"] for z in x.steps}), 1)
            y = search.mutate(random.Random(seed), x)
            self.assertEqual(len({z["wide"] for z in y.steps}), 1)

    def test_grown_keeps_numbers_apart(self):
        steps = [{"n": 5, "s": [{"c": "Add", "n": 4, "a": {"t": {"b": 0, "k": [4, 1]}, "p": 0}}]}]
        out = find.grown(steps, [(0, 0)], 2)
        self.assertEqual(out[0]["s"][0]["n"], 8)
        self.assertEqual(out[0]["s"][0]["a"]["t"]["k"], [8, 1])
        self.assertEqual(steps[0]["s"][0]["n"], 4)

    def test_until_ends_with_the_most_expensive_call(self):
        steps = [{"c": "Make", "n": 9, "a": {}}, {"n": 5, "s": [{"c": "Add", "n": 4, "a": {}}]}, {"c": "Drop", "a": {}}]
        out = until({"steps": steps, "digest": "none"}, {"max_step": 1, "max_at": 9})
        self.assertEqual([s.get("n", 1) for s in out["steps"]], [9, 3])
        out = until({"steps": steps}, {"max_step": 0, "max_at": 4})
        self.assertEqual([s["n"] for s in out["steps"]], [5])
        self.assertEqual(steps[1]["n"], 5)

    def test_until_ends_with_the_most_expensive_call_inside_of_a_single_round(self):
        steps = [{"n": 1, "s": [{"c": "Make", "a": {}, "n": 3}, {"n": 1, "s": [{"c": "Add", "a": {}, "n": 4000}]}, {"c": "Drop", "a": {}, "n": 1}]}]
        out = until({"steps": steps}, {"max_step": 0, "max_at": 12})
        self.assertEqual(out["steps"], [{"n": 1, "s": [{"c": "Make", "a": {}, "n": 3}, {"n": 1, "s": [{"c": "Add", "a": {}, "n": 10}]}]}])
        self.assertEqual(until({"steps": steps}, {"max_step": 0, "max_at": 1})["steps"], [{"n": 1, "s": [{"c": "Make", "a": {}, "n": 2}]}])
        self.assertEqual(until({"steps": steps}, {"max_step": 0, "max_at": 4003})["steps"], steps)

    def test_search_drops_dead_ends(self):
        e = Toy(3e9)
        s = find.Search(e, 1)
        given(s, {"Add": [[{"c": "Make", "a": {"t": 0}}, {"c": "Add", "a": {"t": 0, "p": 0}}]], "Drop": [[{"c": "Drop", "a": {"ts": [0]}}]]})
        s.search()
        self.assertLessEqual(e.spent, find.SEARCH_SHARE * e.budget)
        self.assertGreater(e.spent, 0.5 * e.budget)
        for call in s.recipes:
            self.assertTrue(s.table[call])
        k = len(e.most_expensive) // 10
        self.assertGreater(sum(e.most_expensive[-k:]), 3 * sum(e.most_expensive[:k]))

    def test_search_keeps_what_is_more_expensive_than_a_share(self):
        def item(name):
            x = find.Instance([{"c": "Add", "a": {"t": 0, "p": 0}}], random.Random(1), Schema(RAW))
            x.root = name
            return (None, find.fill.ROW_ORDER, x)

        def tried(first):
            s = find.Search(Toy(3e9), 1)
            given(s, {"Add": [item("cheap")[2].steps]})
            seen, survive = [], s.survive
            s.survive = lambda job: seen.append((job[1], job[5].rsplit("/", 1)[0])) or survive(job)
            s.first = lambda level, known, money, price: level or first(s)
            s.search()
            return s, seen

        s, seen = tried(lambda s: (s.put("Add", 9e9, item("expensive"), 2e9), s.put("Add", 5000, item("cheap"), 1e4)))
        self.assertEqual({root for root, _ in seen}, {"cheap"})
        self.assertEqual(s.table["Add"]["expensive"][0], 9e9)
        self.assertGreater(s.table["Add"]["cheap"][0], 5000)
        _, seen = tried(lambda s: [s.put("Add", 5000 + i, item(str(i)), 1e4) for i in range(99)])
        self.assertEqual(len({part for _, part in seen}), sum(find.SURVIVORS_PER_LEVEL[1:]))

        s = find.Search(Toy(3e9), 1)
        given(s, {})
        s.put("Add", 7000, item("cut"), 1)
        s.journal.read()
        t = s.table["Add"].pop("cut")
        s.survive(("Add", "cut", t, 10, 1, "cut"))
        s.journal.read()
        self.assertEqual(s.table["Add"]["cut"][0], 7000)
        self.assertGreaterEqual(s.table["Add"]["cut"][3], 10)

    def test_first_tries_stay_near_their_money(self):
        e = Toy(1e12)
        e.jobs = 16
        s = find.Search(e, 1)
        expensive = [(i,) for i in range(20)]
        given(s, {}, {None: 0, **dict.fromkeys(expensive, 4e10)})
        s.inside = lambda state, order: ([], [], {})
        ran = []

        def batch(state, order, price, packs, room, cap):
            time.sleep(0.001)
            with e.lock:
                s.price[state] = 1e9 if state else 0
                cost = s.price[state] + 1e7 * len(packs)
                ran.append((state, cost))
            return {}, cost

        def spent(money, price=1e7):
            ran.clear()
            s.sums[0] = 0
            list(pool.map(lambda _: s.first(0, {"Add": [[{"c": "Add", "a": {"t": 0, "p": 0}}]]}, money, price), range(e.jobs)))
            return sum(v for _, v in ran)

        s.batch = batch
        with ThreadPoolExecutor(e.jobs) as pool:
            self.assertLess(spent(3e10), 3.6e10 + 1e9 * len(expensive))
            self.assertEqual({state for state, _ in ran}, set(s.states))
            for money in (1e9, 1e10):
                paid = spent(money)
                self.assertLess(paid, 1.2 * money)
                self.assertGreater(paid, 0.5 * money)
            self.assertEqual(spent(-1e9, -1e7), 0)

    def test_learning_goes_on_while_it_pays(self):
        def walk(r):
            e.own += x.sums["money"]
            turns.append(x.sums["money"])
            if len(turns) < 4:
                x.journal.add("recipe", "Add", [{"c": "Add", "a": {"t": 0, "p": len(turns)}}])

        e, turns = Toy(3e9), []
        x = recipes.Recipes(e, 1)
        x.walk, old = walk, len(x.out)
        x.learn(0, lambda: (1e9, 1e12))
        self.assertEqual((turns, len(x.out) - old), ([3e6, 6e6, 12e6, 24e6], 3))
        x.learn(1, lambda: (1e9, 1e12))
        self.assertEqual(turns[4:], [12e6])

    def test_programs_share_a_process_only_if_that_changes_no_count(self):
        def ask(program, cap, limit=1.0, exe="worker"):
            groups.append("group" in program)
            if groups[-1]:
                return {"ok": True, "group": [{**ask(p, cap), "steps": [{"calls": 1, "skipped": 0, "ins": 1, "cov": [[1, 1 + (left and i)]]}]} for i, p in enumerate(program["group"])]}
            e.own += 1e3
            return {"ok": True, "steps": [{"calls": 1, "skipped": 0, "ins": 1, "cov": [[1, 1]]}]}

        for left in (0, 1):
            e, groups = Toy(3e9), []
            e.ask = ask
            x = recipes.Recipes(e, 1)
            self.assertEqual(x.grouped(), not left)
            groups.clear()
            x.walk(range(4))
            self.assertEqual((any(groups), len(x.out)), (not left, len(x.known)))

    def test_an_answer_that_lacks_what_was_asked_for_is_lost(self):
        def ask(program, cap, limit=1.0, exe="worker"):
            e.own += 1e3
            if "group" in program:
                return {"ok": True, "group": [{**ask(p, cap), "steps": [step] * bool(i) + [whole]} for i, p in enumerate(program["group"])]}
            return {"ok": True, "steps": [whole]}

        whole = {"calls": 1, "skipped": 0, "ins": 1, "cov": [[1, 1]]}
        for lost in ("calls", "skipped", "ins"):
            for stopped in ({}, {"stopped": True}):
                step = {k: v for k, v in whole.items() if k != lost} | stopped
                e = Toy(3e9)
                e.ask = ask
                x = recipes.Recipes(e, 1)
                self.assertEqual([bool(a) for a in x.trace([{"steps": []}] * 3, True, stopped=True)], [True, False, False])
                self.assertFalse(x.grouped())
                x.walk(range(4))
                x.sums["apart"], x.together = 0, True
                x.walk(range(4))

    def test_objects_are_listed_once_whatever_names_them(self):
        s = Toy(1).schema
        step = lambda t, p: {"c": "Add", "a": {"t": t, "p": p}}
        moving = {"b": 0, "k": [1]}
        self.assertEqual([x for _, x in objects(s, [step(moving, 3), step(2, 3), step({"k": [1], "b": 0}, 4)])], [moving, 3, 2, 4])

    def test_new_places_and_much_more_expensive_ones_become_recipes(self):
        def ask(program, cap, limit=1.0, exe="worker"):
            if "group" in program:
                return {"ok": True, "group": [ask(p, cap) for p in program["group"]]}
            e.own += 1e3
            adds, steps = 0, []
            for s in program["steps"]:
                adds += s["c"] == "Add"
                steps.append({"calls": 1, "skipped": 0, "ins": 1000, "cov": [[1, 1 + adds]] if s["c"] == "Drop" else [[2, 1]]})
            return {"ok": True, "steps": steps, "calls": {}, "spent": 1e3}

        e = Toy(3e9)
        e.ask = ask
        x = recipes.Recipes(e, 1)

        def adds():
            return sorted({sum(s["c"] == "Add" for s in steps) for _, steps in x.out if steps[-1]["c"] == "Drop"})

        for level in range(3):
            x.learn(level, lambda: (0, 1e12))
        found = adds()
        self.assertGreaterEqual(found[-1], recipes.NEXT_COUNT_FACTOR)
        self.assertTrue(all(1 + b >= recipes.NEXT_COUNT_FACTOR * (1 + a) for a, b in zip(found, found[1:])))

    def test_an_expensive_state_is_reached_once(self):
        asked = []

        def ask(program, cap, limit=1.0, exe="worker", state=None):
            asked.append((program, cap))
            tries = [Toy.ask(e, t, 1e9) for t in program["tries"]]
            new = state not in e.keeper.there
            e.keeper.there.add(state)
            return {"ok": True, "steps": [], "calls": {}, "setup": 1e9, "tries": tries, "spent": sum(t["spent"] for t in tries) + 1e9 * new}

        e = Toy(1e12)
        e.ask = ask
        s = find.Search(e, 1)
        state, order, fills = (0,), find.fill.FILL_ORDERS[0], [{"c": "Add", "a": {}, "n": 5}]
        s.states, s.price = [None, state], {None: 0, state: 1e9}
        s.inside = lambda state, order: ([], fills if find.as_plan(order).order == find.fill.FILL_ORDERS[0] else [], {})
        packs = [[find.Instance([{"c": "Add", "a": {"t": 0, "p": 0}}], random.Random(i), s.s)] for i in range(3)]
        self.assertGreater(s.batch(state, order, 1e6, packs, 1e30, 1e9)[1], 1e9)
        self.assertEqual((s.reach(state, order), s.near(state), s.reach(state, find.fill.FILL_ORDERS[1])), (0, 0, 1e9))
        self.assertLess(s.batch(state, order, 1e6, packs, 1e30, 1e9, 1e8)[1], 1e8)
        self.assertEqual([p["steps"] for p, _ in asked], [fills] * 2)
        self.assertEqual([[t["max_ins"] for t in p["tries"]] for p, _ in asked], [[2e7] * 3, [3e8] * 3])
        self.assertEqual([cap for _, cap in asked], [2e9 + 9e6, 3e8])

    def test_what_is_there_comes_first(self):
        e = Toy(1e12)
        s = find.Search(e, 1)
        s.price = {None: 0, (0,): 1e9, (1,): 1e9, (2,): 1e3}
        jobs = [find.SurvivorJob("Add", "", find.Entry(0, 0, (state, find.Plan(order), None), 0, False), 9, 1e6, "") for state in ((0,), (1,), (2,)) for order in find.fill.FILL_ORDERS[:2]]
        s.inside = lambda state, order: ([], [state, order], {})
        e.keeper.there = {s.named((1,), find.Plan(find.fill.FILL_ORDERS[1]))}
        self.assertEqual([jobs.index(job) for job in s.queue(1, jobs)], [3, 4, 5, 0, 1, 2])

    def test_no_find_of_a_process_is_lost(self):
        class Quiet(Engine):
            def __init__(self):
                self.best = {"Add": [Find(i, 0, {"steps": [i]}) for i in (4, 3, 2, 1)]}
                self.cheap, self.journal, self.keeper = 1, Journal(), Keeper()
                self.seen = {}
                self.journal.on.update(best=self.keep, seen=self.see)
                self.jobs, self.slots, self.workers = 2, [], {}

            def start(self, exe):
                import subprocess
                return subprocess.Popen(["cat"], stdin=subprocess.PIPE, stdout=subprocess.PIPE, text=True)

        def work(k):
            for i in range(50):
                e.note("Add", Find(10 + 2 * i + k, 0, {"steps": [10 + 2 * i + k]}))

        e = Quiet()
        try:
            e.map(work, range(2))
        finally:
            e.close()
        self.assertEqual([t[0] for t in e.best["Add"]], [109, 108, 107, 106])
        for cost in (200, 300, 250):
            e.note("Add", Find(cost, 0, {"steps": ["same"]}))
        self.assertEqual([t[0] for t in e.best["Add"]], [300, 109, 108, 107])

    def test_a_find_in_a_copy_of_a_copy_names_the_state_it_ran_in(self):
        class Quiet(Engine):
            def __init__(self):
                self.schema, self.best, self.cheap, self.journal = Schema(RAW), {}, 100, Journal()
                self.seen = {}
                self.journal.on.update(best=self.keep, seen=self.see)

        def step(call, n):
            return {"c": call, "n": n, "a": {}}

        def answer(cost, spent, **more):
            return {"ok": True, "spent": spent, "calls": {"Add": {"max": cost, "max_step": 0, "max_at": 1}}, **more}

        e = Quiet()
        program = {"steps": [step("Make", 5)], "tries": [{"steps": [step("Drop", 1)], "tries": [{"steps": [step("Add", i)], "max_ins": 7} for i in range(9)]}]}
        e.record(program, {"calls": {}, "tries": [{"ok": True, "spent": 50, "calls": {}, "tries": [answer(10 * i, 5) for i in range(8)] + [answer(99, 5, stopped=True)]}]}, 1000)
        expensive = e.finds()["Add"]
        self.assertEqual([t.cost for t in expensive], [99, 70, 60, 50])
        self.assertEqual({(t.skip, t.setup) for t in expensive}, {(2, 1050)})
        self.assertEqual({t.spent for t in expensive}, {1055})
        self.assertEqual([t.program["steps"] for t in expensive[:2]], [[step("Make", 5), step("Drop", 1), step("Add", n)] for n in (2, 7)])
        for i in range(5):
            e.record({"steps": [step("Add", i)]}, answer(i + 1, 10 + i), 10 + i)
        e.record({"steps": [step("Add", 9)]}, answer(500, 9, stopped=True, cut=[0, 1]), 9)
        self.assertEqual([(t.cost, t.spent, t.skip) for t in e.finds()["Add"]], [(99, 1055, 2), (70, 1055, 2), (60, 1055, 2), (5, 14, 0)])

    def test_claims_run_in_a_new_process(self):
        asked = []

        class Fresh:
            best, new, budget, spent = {"Add": [Find(9000, 10, {"steps": [{"c": "Add"}]})]}, False, 1e12, 0
            finds = lambda self, odd=False: {} if odd else self.best
            log = lambda self, text: None

            def map(self, f, items):
                return list(map(f, items))

            def renew(self):
                self.new = True

            def ask(self, program, cap, limit=1.0):
                asked.append(self.new)
                return {"calls": {}, "tries": [{"calls": {"Add": {"max": 9000 if not self.new else 900}}}]}

        self.assertEqual(find.Finish(Fresh()).confirm(), [])
        self.assertEqual(asked, [True] * (len(find.CONFIRM_SEEDS) + 1))

    def test_a_claim_holds_with_other_random_numbers(self):
        class Seeds:
            budget, spent, runs = 1e12, 0, 0
            solid = Find(800, 10, {"steps": ["full", "solid"]}, 1, 5)
            best = {"Add": [Find(900, 10, {"steps": ["full", "lucky"]}, 1, 5), solid], "Drop": [solid._replace(cost=70)]}
            finds = lambda self, odd=False: {} if odd else self.best

            def map(self, f, items):
                return list(map(f, items))

            def renew(self):
                pass

            def ask(self, program, cap, limit=1.0):
                self.runs += 1
                cost = {"lucky": 900 if not program.get("seed") else 5, "solid": 800 + program.get("seed", 0)}
                return {"ok": True, "spent": 10, "calls": {}, "tries": [{"calls": {"Add": {"max": cost[t["steps"][0]]}, "Drop": {"max": 70}}} for t in program["tries"]]}

        e, solid = Seeds(), Seeds.solid._replace(seeds=[800, 801, 802])
        self.assertEqual(find.Finish(e).confirm(), [("Add", solid), ("Drop", solid._replace(cost=70, seeds=[70] * 3))])
        self.assertEqual(e.runs, 2)

    def test_a_find_that_needs_one_seed_does_not_count(self):
        class Luck:
            budget, spent, log = 1e12, 0, print
            cost = {"one": (9000, 10, 20), "here": (30, 30, 30), "most": (7000, 7100, 4000), "less": (3000, 100, 3000)}
            best = {"Add": [Find(9000, 10, {"steps": ["one"]}), Find(7000, 10, {"steps": ["most"]}), Find(3000, 10, {"steps": ["less"]})], "Drop": [Find(8000, 10, {"steps": ["here"]})]}
            finds = lambda self, odd=False: {} if odd else self.best
            log = lambda self, text: None

            def map(self, f, items):
                return list(map(f, items))

            def renew(self):
                pass

            def ask(self, program, cap, limit=1.0):
                value = lambda t: self.cost[t["steps"][0]][program["seed"]]
                return {"ok": True, "spent": 10, "calls": {}, "tries": [{"calls": {c: {"max": value(t)} for c in ("Add", "Drop")}} for t in program["tries"]]}

        f = find.Finish(Luck())
        self.assertEqual([(c, x.cost, x.seeds, x.program["steps"]) for c, x in f.confirm()], [("Add", 4000, [7000, 7100, 4000], ["most"])])
        self.assertEqual({c: (x["costs"], x["only"], x["program"]["steps"]) for c, x in f.once.items()}, {"Add": ([9000, 10, 20], "seed", ["one"]), "Drop": ([8000, 30, 30], "memory layout", ["here"])})

    def test_a_step_counts_with_another_most_expensive_part(self):
        runs = [{"Add": {"max": 100}, "Add+Drop": {"max": 900}}, {"Add": {"max": 100}, "Add+Make": {"max": 950}, "Drop": {"max": 7}}, {"Add": {"max": 980}}]
        self.assertEqual(find.lowest(runs, "Add+Drop"), {"max": 900, "seeds": [900, 950, 980]})
        self.assertEqual(find.lowest(runs[1:], "Add+Drop"), {"max": 950, "seeds": [950, 980]})
        self.assertEqual(find.lowest(runs, "Drop"), {"max": 0, "seeds": [0, 7, 0]})
        self.assertEqual(find.lowest([], "Drop"), {"max": 0, "seeds": []})

    def test_the_most_expensive_are_measured_as_often_as_the_money_allows(self):
        class Clock:
            budget, jobs, spent, fresh, asked, schema = 100, 1, 0, 0, (), Schema(RAW)

            def map(self, f, items, each=1):
                return list(map(f, items))

            def renew(self, exe):
                self.fresh += 1

            def ask(self, program, cap, limit, exe):
                if self.spent + cap > limit * self.budget:
                    return None
                self.spent, n = self.spent + cap, len(self.asked)
                self.asked += (exe, program["steps"][0], program["inside"]),
                cost = {"max": 50, "max_ns": (n + 1) * 1e9, "max_kins": 9 - n, "max_l2": 70 + n, "max_allocs": 3, "max_got": 96, "max_freed": 32, "max_peak": 80, "max_alloc_ins": 20 if program["inside"] else 0}
                return {"ok": True, "calls": {"Add": cost}, "whole": {"Add": {"Drop": {**cost, "max": 60}, "Make": {**cost, "max": 55, "max_ns": 7e9}}}}

        e = Clock()
        both, make, cheap = measure.measured(e, [("Add+", {"steps": ["expensive"]}, 10), ("Add+Make", {"steps": ["expensive"]}, 10), ("Add", {"steps": ["cheap"]}, 40)], 130)
        self.assertEqual([(steps, inside) for _, steps, inside in e.asked], [("expensive", False), ("cheap", False), ("expensive", True), ("expensive", False), ("expensive", False), ("expensive", False), ("expensive", False)])
        self.assertEqual((e.fresh, {exe for exe, *_ in e.asked}), (12, {"worker_full"}))
        self.assertEqual((both["time_s"], both["time_median_s"], both["runs"], both["misses"], both["allocated_bytes"], both["freed_bytes"], both["peak_bytes"], both["allocator"]), (1, 5, 5, 70, 96, 32, 80, round(20 / 60, 3)))
        self.assertEqual((make["time_s"], cheap["runs"]), (7, 1))
        self.assertEqual(measure.measured(e, [("Add", {"steps": ["expensive"]}, 10)], 0), [None])
        self.assertIn("33% of the instructions", measure.told(both))
        self.assertIn("costs 1,500 bytes, 7 tokens, -20 toll; 1 s", measure.told({**both, "price": {"bytes": 1500, "tokens": 7, "toll": -20}}))
        price = measure.parts({"steps": [{"sent": 9, "paid": {"tokens": 2}}, {"sent": 5, "paid": {"toll": -3}}], "calls": {"Add": {"max": 1, **{"max_" + k: 0 for k in measure.COST_KINDS}}}}, "Add", sent="bytes")["price"]
        self.assertEqual(price, {"bytes": 14, "tokens": 2, "toll": -3})
        self.assertIn("; Read 0.6 s, 40 misses, 2,438 times", measure.told({**both, "parts": measure.shares({"Read": {"ns": 6e8, "l2": 40, "times": 2438}, "Add": {"ns": 1e6, "l2": 3, "times": 0}})}))
        self.assertEqual(measure.loaded([{**both, "running": 40, "cpus": 96}, None]), [])
        self.assertIn("200 to 200 processes", measure.loaded([{**both, "running": 200, "cpus": 96}, None])[0])

    def test_a_run_that_a_process_could_not_do_is_known_to_the_one_that_started_it(self):
        class Few(Engine):
            def __init__(self):
                self.jobs, self.slots, self.workers, self.journal, self.keeper = 4, [], {}, Journal(), Keeper()

            def start(self, exe):
                return subprocess.Popen(["cat"], stdin=subprocess.PIPE, stdout=subprocess.PIPE, text=True)

        e = Few()

        def one(i):
            e.not_run += i

        try:
            e.not_run = 5
            self.assertEqual(e.map(lambda i: (e.map(one, (i, i)), e.not_run)[1], (0, 1), 2), [5, 7])
            self.assertEqual(e.not_run, 7)
        finally:
            e.close()

    def test_the_work_of_an_adapter_ends_with_the_limit(self):
        folder = ROOT / "example" / "out" / "idle"
        built = subprocess.run([ROOT / "build.sh", "idle", "", folder], cwd=ROOT / "example", capture_output=True, text=True)
        self.assertEqual(built.returncode, 0, built.stderr)
        e, cap = Engine(folder, 1e14, 1), 10**7
        work, one, many = ({"c": c, "a": a} for c, a in (("Work", {"n": 10**8}), ("Idle", {"n": 10**11, "parts": 1}), ("Idle", {"n": 1000, "parts": 10**8})))
        ask = lambda *steps, **more: e.ask({"steps": [{"c": "Work", "a": {"n": 1}}, *steps], "digest": "end"}, cap, **more)
        tried = lambda *steps, **more: e.ask({"steps": [{"c": "Work", "a": {"n": 1}}], "digest": "none", "tries": [{"steps": [*steps], "digest": "none", "max_ins": cap}]}, 1e12, **more)["tries"][0]
        for idle in (one, many):
            for a in (ask(idle), tried(idle), tried(idle, state="kept" * 4)):
                self.assertTrue(a["stopped"] and a["spent"] < 5 * cap and "cut" in a, a)
                self.assertEqual(a["meters"], {"done": 0})
        for a in (ask(work), tried(work), tried(work, state="kept" * 4)):
            self.assertTrue(a["stopped"] and "cut" not in a, a)
            self.assertGreater(a["calls"]["Work"]["max"], 10 * cap)
        self.assertNotIn("stopped", ask({"c": "Idle", "a": {"n": 10**6, "parts": 1}}))
        for n, parts in ((10**5, 1), (100, 10**3)):
            split = {"c": "Split", "a": {"n": n, "parts": parts}}
            a, one = e.ask({"steps": [split]}, 1e12), e.ask({"steps": [{"c": "Work", "a": {"n": 3 * n * parts}}]}, 1e12)["calls"]["Work"]["max"]
            own, part = (a["calls"][c]["max"] for c in ("Split", "Part"))
            self.assertEqual((a["whole"]["Split"]["Part"]["with"], a["calls"]["Part"]["calls"]), ({"Split": own, "Part": part}, 1))
            self.assertLess(abs(part / one - 2 / 3), 0.1)
            self.assertLess(abs((own + part) / one - 1), 0.2)
            timed = replay.run(folder / "worker_full", {"steps": [split]})["whole"]["Split"]["Part"]["parts"]
            self.assertEqual((timed["Part"]["times"], timed["Split"]["times"]), (parts, 0))
        e.close()

    def test_a_counter_that_empties_again_is_no_limit(self):
        import fill
        e = types.SimpleNamespace(schema=types.SimpleNamespace(maxima={"things": 6400, "pending": 25}))
        run = lambda n: {"spent": 10 * n, "meters": {"things": 64 * n, "pending": 64 * n % 25}}
        self.assertEqual(fill.room(e, run, 200), (100, 1000))
        self.assertEqual(fill.room(e, run, 70), (70, 700))
        full = lambda n: {"spent": 10 * n, "meters": {"things": min(64 * n, 6400), "pending": min(n, 25)}}
        self.assertEqual(fill.room(e, full, 200), (25, 250))
        self.assertEqual(fill.room(e, lambda n: None, 200), (0, 0))

    def test_an_expensive_find_leaves_money_and_turns_to_the_others(self):
        item = lambda n, cost: [Find(cost, cost, {"steps": [{"c": "Make", "n": n, "a": {}}], "digest": "none"}, at=(0, 0))]
        finds, given = {"Add": item(1, 4e11), "Look": item(2, 1e8)}, []
        e = types.SimpleNamespace(budget=1e12, spent=3e11, jobs=1, finds=lambda odd=False: {} if odd else finds, journal=types.SimpleNamespace(read=lambda: None), forget=lambda: None, log=lambda line: None, map=lambda f, items: [f(x) for x in items])
        for least in (-math.inf, find.COMBINE_SHARE):
            find.combine(e, types.SimpleNamespace(work=given.append, sums=collections.Counter()), least=least)
        self.assertLess(given[0], 0)
        self.assertEqual(given[1], find.COMBINE_SHARE * 1e12)
        for limited, drawn in ((True, {"Look"}), (False, {"Add", "Look"})):
            c = types.SimpleNamespace(sums={"paid": 1e9}, limited=limited)
            self.assertEqual({*combine.Combine.within(c, {t: l[0].cost for t, l in finds.items()}, given[1])}, drawn)

    def test_changes_end_when_nothing_is_paid_for(self):
        size = {"name": "size", "kind": "int", "lo": 0, "hi": 10**6}
        schema = Schema({"component": "still", "limits": {}, "meters": [], "calls": [{"name": n, "trigger": ["person"], "args": [{**size, "name": f"size{i}"} for i in range(9)]} for n in ("Add", "Look")]})
        free = lambda steps: {"ok": True, "spent": 0, "calls": {"Look": {"max": 5, "max_step": 0, "max_at": 0}}, "steps": [{"ins": 0} for _ in steps]}
        for answer in (lambda q: None, lambda q: {**free(q["steps"]), "tries": [free(t["steps"]) for t in q["tries"]]}):
            for cost in (10**6, 10**13):
                e, asked = Toy(1e12), []
                e.schema, e.finds = schema, lambda odd=False: {"Look": [Find(cost, 2 * cost, {"steps": [{"c": c, "a": {f"size{i}": 9 for i in range(9)}, "n": 1} for c in ("Add", "Look")]}, at=(1, 0))]}

                def ask(program, *a, **k):
                    asked.append(program)
                    self.assertLess(len(asked), 1000)
                    return answer(program)

                e.ask, c = ask, combine.Combine(e, 1)
                c.limited = True
                c.work(1e11)
                self.assertEqual(bool(asked), cost < 1e11)

    def test_changes_get_no_more_than_what_is_left(self):
        given = []
        e = types.SimpleNamespace(budget=1e12, spent=0, jobs=1, finds=lambda odd=False: {}, journal=types.SimpleNamespace(read=lambda: None), forget=lambda: None, log=lambda line: None, map=lambda f, items: [f(x) for x in items])
        for e.spent in (0, 9.9e11, 1.1e12):
            find.combine(e, types.SimpleNamespace(work=given.append, sums=collections.Counter()), least=find.COMBINE_SHARE)
        self.assertEqual(given, [find.COMBINE_SHARE * 1e12, 1e10, -1e11])

    def test_cheap_finds_of_expensive_programs_do_not_tie_up_the_money(self):
        item = lambda n, cost, spent: [Find(cost, spent, {"steps": [{"c": "Make", "n": n, "a": {}}], "digest": "none"})]
        finds = {"Add": item(1, 1e9, 1e10)}
        e = types.SimpleNamespace(budget=1e12, finds=lambda odd=False: {} if odd else finds)
        capped = lambda: find.closing(e, most=find.CLOSING_SHARE * e.budget)
        plain = capped()
        self.assertGreater(plain, 2e10)
        finds.update({f"Look{n}": item(n, 10, 3e11) for n in range(2, 6)})
        self.assertEqual(capped(), plain)
        self.assertGreater(find.closing(e), e.budget)
        finds.update({f"Seek{n}": item(n, 100, 2e10) for n in range(6, 40)})
        self.assertTrue(plain < capped() <= plain + find.CLOSING_SHARE * e.budget)
        finds["Add"] = item(1, 1e9, 2.5e11)
        self.assertGreater(capped(), 5e11)

    def test_finds_on_one_full_state_reach_it_once(self):
        full, more = {"c": "Make", "n": 9, "a": {}}, {"c": "Drop", "a": {}}
        finds = [Find(9, 1100, {"steps": [full, more, {"c": "Add", "a": {}}]}, 2, 1010), Find(8, 1050, {"steps": [full, more]}, 1, 1000),
                 Find(7, 1040, {"steps": [full, {"c": "Add", "a": {}}]}), Find(6, 30, {"steps": [more]})]
        heads, paid = find.together(finds)
        self.assertEqual(sorted(len(l) for l in heads.values()), [1, 3])
        self.assertEqual({(f.skip, f.setup) for l in heads.values() for f, _ in l.values()}, {(1, 1000), (0, 0)})
        self.assertAlmostEqual(paid, 1.1 * (1000 + 100 + 50 + 40 + 30))
        self.assertEqual([[f.cost for f, _ in l.values()] for l in find.together(finds, 1.1 * 1160)[0].values()], [[9, 8]])

    def test_programs_behind_one_long_start_are_spread_over_the_processes(self):
        group = lambda setup, costs: {f"{setup}/{c}": (find.Find(c, setup + c, {"steps": [{"c": "a", "n": c}]}, 1, setup), c) for c in costs}
        costs = lambda groups: [[f.cost for f, _ in g.values()] for g in groups]
        self.assertEqual(costs(find.spread([group(10, [5, 90, 80, 70, 60]), group(50, [20, 30, 10])], 4)), [[90, 80], [70, 60], [30, 20, 10], [5]])
        self.assertEqual(costs(find.spread([group(10, range(100, 114))], 18)), [[c] for c in range(113, 99, -1)])
        self.assertEqual(costs(find.spread([group(1000, [5, 4, 3])], 4)), [[5, 4, 3]])

    def test_the_most_expensive_program_is_confirmed_first(self):
        class Tight:
            budget, spent = 1.4e8, 0
            best = {c: [Find(v, 4e7, {"steps": [c]})] for c, v in (("Add", 100), ("Drop", 900))}
            finds = lambda self, odd=False: {} if odd else self.best

            def map(self, f, items):
                return list(map(f, items))

            def renew(self):
                pass

            def ask(self, program, cap, limit=1.0):
                self.spent += 4e7
                return {"ok": True, "spent": 4e7, "calls": {}, "tries": [{"calls": {"Add": {"max": 100}, "Drop": {"max": 900}}}]}

        tight = find.Finish(Tight())
        self.assertGreater(tight.end, 1.76e8)
        tight.end = 1.4e8
        self.assertEqual([c[0] for c in tight.confirm()], ["Drop"])
        over = Tight()
        over.budget, over.spent = 1.4e9, 2e9
        self.assertEqual([c[0] for c in find.Finish(over).confirm()], ["Drop", "Add"])

    def test_a_confirming_run_that_was_stopped_is_no_cost_of_zero(self):
        class Short:
            budget, spent = 1e9, 0

            def __init__(self, needs):
                self.needs, self.caps = needs, []

            finds = lambda self, odd=False: {} if odd else {"Add": [Find(900, 4e7, {"steps": ["Add"]})]}

            def map(self, f, items):
                return list(map(f, items))

            def renew(self):
                pass

            def ask(self, program, cap, limit=1.0):
                cap = program["tries"][0]["max_ins"]
                self.caps.append(cap)
                calls = {"Add": {"max": 900, "max_step": 0, "max_at": 0}} if cap >= self.needs else {}
                return {"ok": True, "spent": 0, "calls": {}, "tries": [{"ok": True, "stopped": True, "calls": calls}]}

        reached = Short(0)
        self.assertEqual([(c, f.cost, f.seeds) for c, f in find.Finish(reached).confirm()], [("Add", 900, [900, 900, 900])])
        self.assertEqual(len(reached.caps), 2)
        late = Short(1e8)
        self.assertEqual([(c, f.cost) for c, f in find.Finish(late).confirm()], [("Add", 900)])
        self.assertEqual(len(late.caps), 4)
        never = Short(1e12)
        self.assertEqual(find.Finish(never).confirm(), [])

    def test_a_find_from_a_run_that_was_cut_off_goes_on_once(self):
        class Growing(Engine):
            def __init__(self, budget):
                self.schema, self.best, self.cheap, self.journal, self.budget, self.paid, self.jobs = Schema(RAW), {}, 1e3, Journal(), budget, 0, 1
                self.seen = {}
                self.journal.on.update(best=self.keep, seen=self.see)
                self.log = lambda m: None

            spent = property(lambda self: self.paid)

            def renew(self):
                pass

            def map(self, f, items):
                return list(map(f, items))

            def ask(self, program, cap, limit=1.0):
                def run(q):
                    last = q["steps"][-1]["s"][0]
                    done = min(last["n"], q["max_ins"] // 100)
                    expensive = max(i for i in (0, 40, 700) if i < done)
                    self.paid += 100 * done
                    return {"ok": True, "odd": 0, "spent": 100 * done, "calls": {"Add": {"max": 1000 + 10 * expensive, "max_step": 0, "max_at": expensive}}, "steps": [{"ins": 100 * done}], **({"stopped": True} if done < last["n"] else {})}
                a = {"ok": True, "odd": 0, "calls": {}, "steps": [], "tries": [run(q) for q in program["tries"]]}
                a["spent"] = sum(t["spent"] for t in a["tries"])
                self.record(program, a, 0)
                return a

        steps = [{"n": 1, "s": [{"c": "Add", "a": {"t": 0, "p": 0}, "n": 5000}]}]
        e = Growing(1e7)
        e.ask({"steps": [], "tries": [{"steps": steps, "max_ins": 10000}]}, 1e4)
        (first,) = e.finds()["Add"]
        self.assertEqual((first.cost, first.program["steps"][0]["s"][0]["n"], json.loads(first.rest)), (1400, 41, steps[0]))
        end = find.Finish(e)
        end.longer()
        self.assertEqual([(c, f.cost, f.seeds, f.program["steps"][0]["s"][0]["n"]) for c, f in end.confirm()], [("Add", 8000, [8000] * 3, 701)])

        poor = Growing(1e4)
        poor.ask({"steps": [], "tries": [{"steps": steps, "max_ins": 10000}]}, 1e4)
        before = poor.spent
        find.Finish(poor).longer()
        self.assertEqual(poor.spent, before)

    def test_a_try_counts_with_the_calls_inside_it(self):
        from engine import Engine

        s = find.Search(Toy(1), 1)
        program = {"steps": [{"c": "Add", "a": {}, "n": 2}, {"c": "Add", "a": {}, "n": 2}]}
        a = {"steps": [{"calls": 2, "skipped": 0, "ins": 200}, {"calls": 3, "skipped": 1, "ins": 9100, "part": "Drop"}],
             "calls": {"Add": {"max": 100, "max_step": 0, "max_at": 0}, "Drop": {"max": 9000, "max_step": 1, "max_at": 0}},
             "whole": {"Add": {"Add": {"max": 100, "max_step": 0, "max_at": 0, "with": {"Add": 100}}, "Drop": {"max": 9100, "max_step": 1, "max_at": 0, "with": {"Add": 100, "Drop": 9000}}}}}
        cheap, expensive = object(), object()
        self.assertEqual({k: v for k, (v, *_) in s.score(None, program["steps"], [cheap, expensive], a).items()}, {("Add", id(cheap)): 100, ("Add+Drop", id(expensive)): 9100})

        class Quiet(Engine):
            def __init__(self):
                self.schema, self.best, self.cheap, self.journal = Schema(RAW), {}, 1e9, Journal()
                self.seen = {}
                self.journal.on.update(best=self.keep, seen=self.see)

        e = Quiet()
        e.record(program, a, 1)
        self.assertEqual({t: l[0][0] for t, l in e.finds().items()}, {"Add": 100, "Drop": 9000, "Add+Drop": 9100})

    def test_a_very_expensive_find_does_not_hide_parts_that_are_expensive_in_themselves(self):
        from engine import shown

        costs = {"Add+Make": 114 * 10**9, "Add+Drop": 19 * 10**9, "Add+a": 9 * 10**8, **{f"Add+{i}": (i + 2) * 10**9 for i in range(6)}}
        kept = {"Add+Make", "Add+Drop", "Add+5", "Add+4", "Add+3", "Add+2"}
        self.assertEqual(shown(costs), kept)
        self.assertEqual(shown({"Add+Make": 9 * 10**9, "Add+Drop": 10**9, "Add+a": 8 * 10**8}), {"Add+Make", "Add+Drop"})
        self.assertEqual(shown({"Add+Make": 9 * 10**5, "Add+Drop": 10**5, "Add+a": 8 * 10**4}), {"Add+Make", "Add+Drop"})

        class Quiet(Engine):
            def __init__(self):
                self.schema, self.cheap = Schema(RAW), 1e9
                self.best = {(t, False): [Find(c, 1, {"steps": [t]})] for t, c in {**costs, "Drop": 5}.items()}

        self.assertEqual(set(Quiet().finds()), {*kept, "Drop"})
        out = find.by_step({t: Find(c, 1, {"steps": [t]}, inner={t.split("+")[1]: c}) for t, c in costs.items()})
        self.assertEqual({t: f.cost for t, f in out.items()}, {"Add+": costs["Add+Make"], **{t: costs[t] for t in kept - {"Add+Make"}}})

    def test_further_causes_of_an_expensive_step_stay_in_the_result(self):
        from engine import Find

        def f(cost, **parts):
            return Find(cost, 1, {"steps": [cost]}, inner=parts or None)

        out = find.by_step({"Add": f(300), "Drop": f(8000), "Add+Drop": f(9100, Add=100, Drop=9000), "Add+Make": f(2000, Make=2000), "Add+Add": f(250, Add=250)})
        self.assertEqual({t: x.cost for t, x in out.items()}, {"Add": 300, "Drop": 8000, "Add+": 9100, "Add+Make": 2000})

        s = find.Search(Toy(1e9), 1)
        for t, v in (("Add+Drop", 9e6), ("Add+Make", 5e4), ("Drop", 7e4)):
            for i in range(30):
                x = find.Instance([{"c": "Add", "a": {"t": 0, "p": 0}}], random.Random(i), s.s)
                x.root = str(i)
                s.put(t, v + i, (None, find.fill.ROW_ORDER, x), 1e3)
        s.journal.read()
        s.journal.agreed["level", 0] = 9e8, 0
        money, seen = collections.Counter(), collections.defaultdict(set)
        for c, root, _, need, *_ in s.choose(1, 9e8):
            money[c] += need
            seen[c].add(root)
        self.assertAlmostEqual((money["Add+Drop"] + money["Add+Make"]) / money["Drop"], 1, 5)
        self.assertEqual((len(seen["Add+Drop"]), len(seen["Add+Make"]), len(seen["Drop"])), (14, 13, 27))

    def test_a_find_holds_without_calls_that_would_not_be_made(self):
        import engine
        from engine import Engine

        class Fake(Engine):
            def __init__(self):
                self.schema, self.best, self.cheap, self.budget, self.spent_, self.runs_ = Schema(RAW), {}, 1e9, 1e12, 0, 0
                self.lock, self.log, self.journal = threading.RLock(), lambda m: None, engine.Journal()
                self.seen = {}
                self.journal.on.update(best=self.keep, seen=self.see)

            spent, runs = property(lambda self: self.spent_), property(lambda self: self.runs_)

            def map(self, f, items):
                return list(map(f, items))

            def renew(self):
                pass

            def run(self, steps):
                bad = [s["a"].get("t") == 9 for s in steps]
                first = bad.index(True) if True in bad else len(steps)
                cost = [self.price(s, i) for i, s in enumerate(steps)]
                fair = max(cost[:first], default=0)
                call = {"max": max(cost, default=0), "max_step": len(steps) - 1, "max_at": 0}
                if any(bad):
                    call.update(fair=fair, fair_step=first - 1, fair_at=0)
                return {"ok": True, "spent": 10, "odd": sum(bad), "calls": {"Add": call}, "steps": [{"calls": 1, "skipped": 0, "ins": c, **({"odd": 1} if b else {})} for c, b in zip(cost, bad)]}

            def ask(self, program, cap, limit=1.0, exe="worker"):
                a = {"ok": True, "spent": 10, "setup": 0, "odd": 0, "calls": {}, "steps": [], "tries": [self.run(t["steps"]) for t in program["tries"]]}
                self.record(program, a, 0)
                return a

            price = staticmethod(lambda s, i: 1000 * (i + 1))

        e = Fake()
        steps = [{"c": "Add", "a": {"t": t, "p": 0}} for t in (1, 9, 2, 3, 4, 5)]
        e.record({"steps": steps}, e.run(steps), 10)
        self.assertEqual((e.finds()["Add"][0].cost, e.finds(True)["Add"][0].cost), (1000, 6000))
        self.assertEqual({t: l[0].cost for t, l in find.unrepaired(e).items()}, {"Add": 6000})
        plain = find.closing(e)
        self.assertEqual(find.closing(e, 5e9), plain + 5e9 + find.PROOF_FACTOR * 10)
        e.spent_ = e.budget - plain
        f = find.Finish(e)
        f.repair()
        self.assertEqual(f.odd, {"Add": 6000})
        e.spent_ = 0
        f = find.Finish(e)
        f.repair()
        self.assertEqual(f.odd, {})
        (target, found), = f.confirm()
        self.assertEqual((target, found.cost, [s["a"]["t"] for s in found.program["steps"]]), ("Add", 5000, [1, 2, 3, 4, 5]))

        f.shorter(out := {target: found})
        self.assertEqual([s["a"]["t"] for s in out["Add"].program["steps"]], [1, 2, 3, 4, 5])
        e.price = lambda s, i: 5000 if s["a"]["t"] == 5 else 10
        f.shorter(out)
        self.assertEqual((out["Add"].cost, [s["a"]["t"] for s in out["Add"].program["steps"]]), (5000, [5]))

        s = find.Search(Toy(1), 1)
        owner = [object() for _ in steps]
        del e.price
        got = {n: v for n, (v, *_) in s.score(None, steps, owner, e.run(steps)).items()}
        self.assertEqual([got["Add", id(x)] for x in owner], [1000, 1000, 1500, 2000, 2500, 3000])

    def test_linked_groups_grow_to_the_limit(self):
        import fill
        raw = {"component": "g", "limits": {}, "meters": [], "calls": [{"name": "Add", "trigger": ["person"], "args": [
            {"name": "x", "kind": "id", "of": "x", "lo": 0, "hi": 999}, {"name": "w", "kind": "int", "lo": 4, "hi": 64},
            {"name": "old", "kind": "list", "of": "x", "lo": 0, "hi": 999, "max_len": 50}]}]}

        class Net:
            schema, budget = Schema(raw), 1e12

            def map(self, f, items):
                return [f(x) for x in items]

            def ask(self, program, cap):
                links, room = {}, {}

                def go(steps, index):
                    for z in steps:
                        for i in range(z.get("n", 1)):
                            if "s" in z:
                                go(z["s"], index + [i])
                                continue
                            at = lambda v: v["b"] + sum(k * j for k, j in zip(v["k"], index + [i])) if isinstance(v, dict) else v
                            old = z["a"].get("old")
                            x, room[x] = at(z["a"]["x"]), z["a"]["w"]
                            links[x] = [at(old) + j * old.get("e", 1) for j in range(old["n"])] if old else []

                go(program["steps"], [])
                part = {x: x for x in links}
                for x in sorted(links):
                    for p in links[x]:
                        if p in part:
                            part = {k: part[x] if v == part[p] else v for k, v in part.items()}
                size = max(sum(v == q for v in part.values()) for q in set(part.values()))
                joined = sum(len([p for p in l if p in links]) for l in links.values() if 4 * len(l) <= room[max(links)])
                return {"ok": True, "spent": 1, "meters": {"objects": len(links) if size <= 12 else 0, "links": joined}}

        found = {f.link: f for f in fill.linkers(Net())}
        self.assertEqual(set(found), set(fill.LINKS))
        self.assertEqual({k: f.corners[0][1] for k, f in found.items()}, dict.fromkeys(fill.LINKS, 12))
        self.assertEqual(found["chain"].holds((5, 12)), {"x": (60, 12)})

    def filled(self, calls, maxima, live, budget=1e10):
        import fill
        raw = {"component": "f", "limits": {}, "meters": [{"name": n, "max": x} for n, x in maxima.items()], "calls": calls}

        class Net:
            schema, spent = Schema(raw), 0

            def map(self, f, items):
                return [f(x) for x in items]

            def run(self, program, make):
                state, out, spent = make(), {"ok": True, "steps": [], "tries": []}, 0
                most = program.get("max_ins", 1e12)

                def at(v, index):
                    x = sum(k * j for k, j in zip(v["k"], index))
                    return v["b"] + (x % v["m"] if v.get("m") else x)

                def go(steps, index, row):
                    nonlocal spent
                    for z in steps:
                        for i in range(z.get("n", 1)):
                            if spent > most:
                                return
                            if "s" in z:
                                go(z["s"], index + [i], row)
                                continue
                            done = state.call(z["c"], {k: at(v, index + [i]) if isinstance(v, dict) else v for k, v in z["a"].items()})
                            row["calls" if done else "skipped"] += 1
                            row["ins"] += 1000
                            spent += 1000

                for z in program["steps"]:
                    row = {"calls": 0, "skipped": 0, "ins": 0, "meters": {}}
                    if spent <= most:
                        go([z], [], row)
                        row["meters"] = state.meters()
                    out["steps"].append(row)
                out |= {"digest": str(vars(state)), "meters": state.meters(), "spent": spent, "setup": spent, "calls": {}, **({"stopped": True} if spent > most else {})}
                for q in program.get("tries", ()):
                    out["tries"].append(self.run(q, lambda: copy.deepcopy(state)))
                return out

            def ask(self, program, cap, state=None):
                a = self.run({"max_ins": cap, **program}, live)
                self.spent += a["spent"] + sum(t["spent"] for t in a["tries"])
                return a

        e = Net()
        e.budget = budget
        out = []
        for f in fill.solve(e):
            before, body = f.steps(f.corners[0])
            out.append((e.ask({"steps": before + body}, 1e12)["meters"], f))
        return out, e

    def test_a_call_that_is_skipped_with_every_definition_does_not_end_the_search_for_ways_to_fill(self):
        class Live:
            def __init__(self):
                self.persons, self.held = set(), set()

            def call(self, name, a):
                if name == "Show":
                    self.persons.add(a["person"])
                    return False
                if name == "Keep":
                    self.held.add(a["item"])
                return True

            def meters(self):
                return {"persons": len(self.persons), "held": len(self.held)}

        one = lambda name, of, hi: {"name": name, "kind": "id", "of": of, "lo": 0, "hi": hi}
        ways, _ = self.filled([
            {"name": "Make", "trigger": ["build"], "args": [one("t", "thing", 999), {"name": "size", "kind": "int", "lo": 1, "hi": 9}]},
            {"name": "Show", "trigger": ["person"], "args": [one("person", "person", 99), one("t", "thing", 999)]},
            {"name": "Keep", "trigger": ["person"], "args": [one("item", "item", 9999)]}], {"persons": 100, "held": 2000}, Live)
        self.assertGreaterEqual(max(m["held"] for m, _ in ways), 1500)

    def test_every_thing_from_every_supplier_fills_both_limits(self):
        class Live:
            def __init__(self):
                self.held = {}

            def call(self, _, a):
                own = self.held.setdefault(a["person"], set()) if a["person"] < 10 else None
                if own is None or a["thing"] in own or len(own) >= 40:
                    return False
                own.add(a["thing"])
                return True

            def meters(self):
                return {"held": sum(map(len, self.held.values())), "one": max(map(len, self.held.values()), default=0)}

        ids = [{"name": n, "kind": "id", "of": n, "lo": 0, "hi": hi} for n, hi in (("person", 9), ("thing", 399))]
        out, _ = self.filled([{"name": "Bring", "trigger": ["person"], "args": ids}], {"held": 400, "one": 40}, Live)
        self.assertEqual(max(m["held"] for m, _ in out), 400)
        self.assertTrue(any(m["held"] == 400 and set(f.corners[0]) == {10, 40} for m, f in out))

    def test_another_choice_that_meets_another_limit_gets_its_own_state(self):
        import fill

        class Live:
            def __init__(self):
                self.held = {}

            def call(self, _, a):
                person = a["person"], a["fast"]
                own = self.held.get(person, ())
                if a["person"] > 19 or a["thing"] in own or len(own) >= 100 or a["fast"] and not own and sum(f for _, f in self.held) >= 4:
                    return False
                self.held.setdefault(person, set()).add(a["thing"])
                return True

            def meters(self):
                return {"held": sum(map(len, self.held.values())), "one": max(map(len, self.held.values()), default=0), "fast": sum(f for _, f in self.held)}

        args = [*({"name": n, "kind": "id", "of": n, "lo": 0, "hi": hi} for n, hi in (("person", 19), ("thing", 99))), {"name": "fast", "kind": "choice", "options": ["no", "yes"]}]
        _, e = self.filled([{"name": "Bring", "trigger": ["person"], "args": args}], {"held": 2000, "one": 100, "fast": 4}, Live)
        moving = {n: {"how": how, "by": 1, "new": 1} for n, how in (("person", "inner"), ("thing", "outer"))}
        way, climb = fill.Way(e, [{"parts": [[1, "Bring", {**moving, "fast": 0}]], "inner": 20, "rounds": 100, "shape": None}], 2e6), fill.Climb(e, [None], 1e9, 1)
        way.levels = climb.levels({"held": 2000, "one": 100, "fast": 0})
        self.assertEqual([(w.levels, w.phases[0]["inner"]) for w in fill.turned(e, [way], climb, 1e9)], [({"held": 0.2, "one": 1, "fast": 1}, 4)])

    def test_of_ways_that_fill_the_same_limits_the_cheapest_stays(self):
        import fill

        def way(cost, *levels):
            return types.SimpleNamespace(cost=cost, levels=dict(zip("ab", levels)))

        ways = [way(9, 1, 0), way(3, 1, 0), way(5, 0.9, 0.04), way(20, 1, 0), way(6, 1, 0.5), way(2, 0.7, 0)]
        self.assertEqual([w.cost for w in fill.different(ways, 100)], [2, 3, 6, 20])

    def test_existing_things_are_tied_to_existing_ones_with_the_option_that_allows_it(self):
        import fill

        class Live:
            def __init__(self):
                self.open, self.held = {}, {}

            def call(self, name, a):
                if a["person"] >= 40 or name == "Open" and a["person"] in self.open:
                    return False
                self.open.setdefault(a["person"], a.get("mode", 0))
                if name == "Bring" and a["thing"] not in self.held and len(self.held) < 200:
                    self.held[a["thing"]] = {a["person"]}
                elif name == "Join" and a["thing"] in self.held and self.open[a["person"]]:
                    self.held[a["thing"]].add(a["person"])
                elif name != "Open":
                    return False
                return True

            def meters(self):
                return {"held": len(self.held), "ties": sum(map(len, self.held.values()))}

        person, thing = ({"name": n, "kind": "id", "of": n, "lo": 0, "hi": hi} for n, hi in (("person", 39), ("thing", 999)))
        calls = [{"name": "Open", "trigger": ["person"], "args": [person, {"name": "mode", "kind": "choice", "options": ["no", "yes"]}]}, *({"name": n, "trigger": ["person"], "args": [person, thing]} for n in ("Bring", "Join"))]
        out, e = self.filled(calls, {"held": 200, "ties": None}, Live)
        self.assertEqual(max(m["ties"] for m, _ in out), 40 * 200)
        self.assertEqual(max(m["ties"] for m, f in out if len(f.phases) == 1), 200)

    def test_growth_over_what_exists_ends_when_all_have_met(self):
        import fill
        climb = fill.Climb(Toy(1e12), [None], 1e9, 1, used={"unit": 50, "person": 20})
        loop = lambda t, p: {"parts": [[1, "Add", {"t": t, "p": p}]], "inner": 20, "rounds": 5}
        old, inner, new = {"how": "outer", "by": 1, "new": 0}, {"how": "inner", "by": 1, "new": 0}, {"how": "outer", "by": 1, "new": 1}
        self.assertEqual([climb.meets(p) for p in (loop(old, inner), loop(0, inner), loop(new, inner), loop({**old, "by": 5}, inner))], [50, 1, float("inf"), 10])
        points = [(n, 1000 * n, {"size": n}, n) for n in (4, 8)]
        self.assertEqual(max(n for n, *_ in climb.ends(loop(old, inner), points, True)), 50)
        self.assertEqual(max(n for n, *_ in climb.ends(loop(new, inner), points, True)), 100)

    def test_a_level_below_zero_is_compared_by_its_size(self):
        import fill
        e = types.SimpleNamespace(schema=types.SimpleNamespace(maxima={"held": 100}), map=lambda f, items: [f(x) for x in items])
        e.ask = lambda shape, cap: {"meters": {"held": 50, "debt": -5 * shape}, "setup": 1000 // shape, "ok": True, "tries": []}
        with mock.patch.object(fill, "single", lambda e, phase, shape, *_: shape), mock.patch.object(fill, "most_expensive", lambda schema, a: 7):
            self.assertEqual(fill.price(e, [None], [1, 2], []), {0: (0, 1)})

    def test_an_expensive_state_without_a_cheap_one_like_it_gets_one(self):
        import fill
        shapes = [("Make", {"size": n}) for n in (1, 9, 5)]
        way = lambda q, cost, held=1: types.SimpleNamespace(cost=cost, levels={"held": held}, phases=[{"shape": q, "parts": [], "rounds": 1, "inner": 1}])
        e = types.SimpleNamespace(schema=types.SimpleNamespace(calls={}, objects={}), map=lambda f, items: [f(x) for x in items])
        climb = types.SimpleNamespace(shapes=shapes, levels=lambda meters: meters)
        reached = {1: {"held": 0.95}, 5: {"held": 0.2}}
        with mock.patch.object(fill, "filled", lambda e, w, over: ((), {}, reached[w.phases[0]["shape"][1]["size"]], 7)):
            self.assertEqual([(w.phases[0]["shape"], w.cost) for w in fill.cheaper(e, [way(shapes[1], 100)], climb, 50)], [(shapes[0], 7)])
            self.assertEqual(fill.cheaper(e, [way(shapes[1], 100), way(shapes[0], 9)], climb, 50), [])
            self.assertEqual(fill.cheaper(e, [way(shapes[1], 40)], climb, 50), [])

    def test_objects_that_name_the_same_one_are_kept_if_a_call_gets_more_expensive(self):
        import fill

        class Net:
            schema, budget = Schema({"component": "n", "limits": {}, "meters": [{"name": "held", "max": 5000}], "calls": [
                {"name": "Make", "trigger": ["build"], "args": [{"name": "t", "kind": "id", "of": "thing", "lo": 0, "hi": 9999}, {"name": "others", "kind": "list", "of": "thing", "lo": 0, "hi": 9999, "max_len": 50}]},
                {"name": "Bring", "trigger": ["person"], "args": [{"name": "t", "kind": "id", "of": "thing", "lo": 0, "hi": 9999}]}]}), 1e12

            def map(self, f, items):
                return [f(x) for x in items]

            def ask(self, program, cap, state=None):
                same = not any(program["steps"][0]["a"]["others"]["k"])
                return {"ok": True, "setup": 1, "spent": 1, "tries": [{"calls": {"Bring": {"max": self.expensive if same else 2000}}}] * len(program["tries"])}

        e = Net()
        way = fill.Way(e, [{"parts": [[0, "Bring", {"t": {"how": "outer", "by": 1, "new": 1}}]], "inner": 1, "rounds": 500, "shape": maker_shapes(e.schema)[0]}], 1e6)
        way.levels = {"held": 0.1}
        for e.expensive, many in ((9000, 1), (3000, 0)):
            self.assertEqual([w.phases[0]["shape"][1]["others"]["k"] for w in fill.shared(e, [way])], [[0]] * many)

    def test_a_state_of_large_objects_costs_as_much_as_the_full_one(self):
        import fill

        class Net:
            schema, budget = Schema({"component": "n", "limits": {}, "meters": [{"name": "held", "max": 5000}], "calls": [
                {"name": "Make", "trigger": ["build"], "args": [{"name": "t", "kind": "id", "of": "thing", "lo": 0, "hi": 9999}, {"name": "others", "kind": "list", "of": "thing", "lo": 0, "hi": 9999, "max_len": 50}]},
                {"name": "Bring", "trigger": ["person"], "args": [{"name": "t", "kind": "id", "of": "thing", "lo": 0, "hi": 9999}, {"name": "p", "kind": "id", "of": "person", "lo": 0, "hi": 9}]}]}), 1e9

            def map(self, f, items):
                return [f(x) for x in items]

            def ask(self, program, cap, state=None):
                made = next(z for z in program["steps"] if z.get("c") == "Make")
                return {"ok": True, "setup": made["n"] * (1000 * made["a"]["others"]["n"] + 1000), "spent": 1, "meters": {"held": 0}, "tries": [{"meters": {"held": 10 * made["n"]}}]}

        e = Net()
        small, large = ([q for _, q in enumerate(maker_shapes(e.schema)) if (q[1]["others"]["n"] > 1) == many][0] for many in (False, True))
        moving = {n: {"how": how, "by": 1, "new": 1} for n, how in (("t", "outer"), ("p", "inner"))}
        full = fill.Way(e, [{"parts": [[1, "Bring", moving]], "inner": 10, "rounds": 500, "shape": small}], 1e6)
        full.levels = {"held": 1}
        climb = fill.Climb(e, [small], 1e9, 1)
        (way,) = fill.heavier(e, [full], climb, [large])
        self.assertEqual((way.corners, way.phases[0]["shape"][1]["others"]["n"]), ([(19, 10)], 50))

    def test_every_call_is_tried_alone_on_a_full_state(self):
        e, s = boxed()
        self.assertGreaterEqual(e.top["Seek"], 1e5)
        self.assertEqual(set(e.top), {"Add", "Seek", "Tick", "Look"})

    def test_small_allowances_and_places_that_collide_do_not_stop_the_filling(self):
        class Live:
            def __init__(self):
                self.places, self.left, self.time = {}, {}, 0

            def call(self, name, a):
                if name == "Wait":
                    self.time += a["s"]
                    return True
                since = self.left.get(a["person"], -1)
                if since >= self.time:
                    return True
                self.left[a["person"]] = self.time
                self.places.setdefault((a["person"] % a["spread"] % 8, a["thing"] * 7919 % 32), a["thing"])
                return True

            def meters(self):
                return {"held": len(self.places), "row": max((sum(r == q for r, _ in self.places) for q in range(8)), default=0)}

        args = [{"name": "person", "kind": "id", "of": "person", "lo": 0, "hi": 4999}, {"name": "thing", "kind": "id", "of": "thing", "lo": 0, "hi": 4999}, {"name": "spread", "kind": "int", "lo": 1, "hi": 64}]
        calls = [{"name": "Bring", "trigger": ["person"], "args": args}, {"name": "Wait", "trigger": ["clock"], "args": [{"name": "s", "kind": "int", "lo": 0, "hi": 9}]}]
        out, e = self.filled(calls, {"held": 256, "row": 32}, Live, 3e10)
        self.assertGreater(max(m["held"] for m, _ in out), 200)
        self.assertLess(e.spent, 0.15 * e.budget)

    def test_full_states_change_everywhere_and_fill_up_again(self):
        def at(v, index):
            return v if isinstance(v, int) else v["b"] + (lambda x: x % v["m"] if v.get("m") else x)(sum(k * i for k, i in zip(v["k"], index)))

        def run(program, live, late):
            live, calls, skipped = set(live), {}, 0

            def go(steps, index):
                nonlocal late, skipped
                for z in steps:
                    for i in range(z.get("n", 1)):
                        if "s" in z:
                            go(z["s"], index + [i])
                            continue
                        x = at(z["a"]["x"], index + [i]) if z["a"] else None
                        cost = 1 if z["c"] == "Look" or (x in live) == (z["c"] == "Drop") and (z["c"] == "Drop" or len(live) < 40) else 0
                        skipped += not cost
                        if cost and z["c"] == "Add":
                            live.add(x)
                        elif cost and z["c"] == "Drop":
                            live.remove(x)
                            late += 1
                        elif cost:
                            cost, late = 100 * late, 0
                        calls[z["c"]] = {"max": max(cost, calls.get(z["c"], {"max": 0})["max"])}

            go(program["steps"], [])
            tries = [run(t, live, late) for t in program.get("tries", ())]
            return {"ok": True, "spent": 1000, "setup": 1000, "calls": calls, "meters": {"size": len(live), "late": late}, "tries": tries,
                    "steps": [{"calls": 1 + skipped, "skipped": skipped, "ins": 1000}] * len(program["steps"])}

        class Late(Toy):
            def ask(self, program, cap, limit=1.0, exe="worker", state=None):
                self.spent += 1e4
                return run(program, (), 0)

        def step(call, *x):
            return {"c": call, "a": {"x": v for v in x}}

        e = Late(1e9)
        x = {"name": "x", "kind": "id", "of": "x", "lo": 0, "hi": 999}
        e.schema = Schema({"component": "late", "limits": {}, "meters": [{"name": "size", "max": 40}, {"name": "late", "max": None}], "calls": [
            {"name": n, "trigger": ["person"], "args": a} for n, a in (("Add", [x]), ("Drop", [x]), ("Look", []))]})
        s = find.Search(e, 1)
        given(s, {"Add": [[step("Add", 0)]], "Drop": [[step("Add", 0), step("Drop", 0)]], "Look": [[step("Look")]]})
        c = s.changes = change.Changes(s)
        full = {"c": "Add", "n": 40, "a": {"x": {"b": 0, "k": [1]}}}
        c.built[0] = change.State([full], {"x": change.layers(40, 1)}, {"x": 40}, ([step("Add", 0)], ("x", 0)), ({}, {}), None, 1000)
        c.work(2e5)
        self.assertTrue(any(z.meters["size"] == 0 and z.meters["late"] == 40 for z in c.built))
        self.assertTrue(any(z.meters["size"] == 40 and z.meters["late"] >= 80 for z in c.built))
        self.assertGreater(c.kept["Look"][0], 8000)
        self.assertTrue(all(s.price[k] for k in c.states()))

    def test_a_new_full_state_gets_each_plain_change_once(self):
        e = Toy(1e9)
        x = {"name": "x", "kind": "id", "of": "x", "lo": 0, "hi": 9999}
        e.schema = Schema({"component": "groups", "limits": {}, "meters": [{"name": "size", "max": 400}, {"name": "late", "max": None}], "calls": [
            {"name": "Add", "trigger": ["person"], "args": [x]}, {"name": "Drop", "trigger": ["person"], "args": [{**x, "name": "xs", "kind": "list", "max_len": 50}]}, {"name": "Look", "trigger": ["person"], "args": []}]})
        s = find.Search(e, 1)
        given(s, {})
        c = s.changes = change.Changes(s)
        c.built[0] = change.State([], {"x": change.layers(400, 4)}, {"x": 400}, None, ({}, {}), {"size": 400, "late": 0}, 1000)
        known = {n: [json.dumps([{"c": n, "a": a}])] for n, a in {"Add": {"x": 0}, "Drop": {"xs": [0]}, "Look": {}}.items()}
        r, out = random.Random(1), {}
        for z in c.plain(r, 0, known):
            call, _, (_, _, wide, last, _), _ = z.by
            out[call, wide, last] = z.steps[-1]["s"][0]
            c.moved([(z.by, float(call == "Drop" and wide))])
        self.assertEqual(set(out), {("Add", 0, 0), ("Add", 0, 1), ("Drop", 0, 0), ("Drop", 0, 1), ("Drop", 1, 0), ("Drop", 1, 1)})
        self.assertEqual([out["Add", 0, k]["a"]["x"]["b"] for k in (0, 1)], [0, 3])
        self.assertEqual((out["Drop", 0, 0]["n"], out["Drop", 0, 0]["a"]["xs"]["n"]), (100, 1))
        self.assertEqual((out["Drop", 1, 1]["n"], out["Drop", 1, 1]["a"]["xs"]["n"], out["Drop", 1, 1]["a"]["xs"]["b"]), (2, 50, 3))
        self.assertEqual(list(c.plain(r, 0, known)), [])
        c.built.append(c.built[0])
        self.assertEqual({z.by[2][2] for z in itertools.islice(c.plain(r, 1, known), 2)}, {1})
        self.assertGreater(c.weight("Drop"), c.weight("Add"))
        old = c.built[0]._replace(meters={"size": 400, "late": 100}, costs={"Look": 3000})
        few, all_gone, expensive = (c.gain(old, {"size": 396, "late": late}, {"Look": cost}) for late, cost in ((99, 3000), (0, 2000), (99, 3 * 10**6 + 1)))
        self.assertLess(few, 0.01)
        self.assertEqual((all_gone, round(expensive, 3)), (0.5, 0.5))
        self.assertGreater(c.gain(old, {}, {"Look": 3 * 10**7}), all_gone)
        steps = [c.gain(old._replace(meters={"late": x}), {"late": y}, {}) for x, y in ((0, -5), (-5, 0), (-5, -5), (-100, -99), (100, -100), (0, 5))]
        self.assertEqual([round(x, 3) for x in steps], [0.5, 0.5, 0, 0.005, 0.5, 0.5])

    def test_the_most_expensive_programs_change_at_their_beginning_and_their_end(self):
        class Modal(Toy):
            def __init__(self, budget):
                super().__init__(budget)
                number = lambda name, hi: {"name": name, "kind": "int", "lo": 0, "hi": hi}
                x = {"name": "x", "kind": "id", "of": "x", "lo": 0, "hi": 99}
                self.schema = Schema({"component": "modal", "limits": {"MANY": 20}, "meters": [], "calls": [
                    {"name": "Mode", "trigger": ["person"], "args": [number("keys", 999), {"name": "kind", "kind": "choice", "options": ["a", "b", "c"]}]},
                    {"name": "Send", "trigger": ["person"], "args": [x, number("extra", 10**6), number("size", 10**6), {"name": "flaw", "kind": "choice", "options": ["none", "late"]}]},
                    {"name": "Ask", "trigger": ["person"], "args": [x]}]})

            def ask(self, program, cap, limit=1.0, exe="worker", state=None):
                def run(steps, keys, first, sent):
                    calls, ins, sent = {}, [], set(sent)
                    for i, z in ((i, z) for i, s in enumerate(steps) for z in combine.leaves(s)):
                        a, cost = {k: combine.first(v) for k, v in z["a"].items()}, 2000 if z["c"] == "Ask" else 10
                        if z["c"] == "Mode":
                            keys = a["keys"]
                        elif z["c"] == "Send":
                            first = keys if first is None else first
                            cost = 10**4 * (1 + first) * (30 if a["extra"] >= 10**5 and a["size"] <= 10 else 1)
                            sent.add(a["x"])
                        elif a["x"] in sent:
                            cost = 5 * 10**6
                        ins.append(cost)
                        if cost > calls.get(z["c"], {"max": 0})["max"]:
                            calls[z["c"]] = {"max": cost, "max_step": i, "max_at": 0}
                    return {"ok": True, "calls": calls, "steps": [{"ins": n} for n in ins], "spent": sum(ins)}, keys, first, sent

                a, *after = run(program["steps"], 0, None, ())
                a["tries"] = [run(q["steps"], *after)[0] for q in program.get("tries", ())]
                a["spent"] += sum(t["spent"] for t in a["tries"])
                self.record(program, a, a["spent"])
                self.spent += a["spent"]
                return a

            worth, kept, extract_finds, record, note, keep, cheap = Engine.worth, Engine.kept, Engine.extract_finds, Engine.record, Engine.note, Engine.keep, 10**9

        e = Modal(1e13)
        e.best, e.finds = {}, lambda odd=False: Engine.finds(e, odd)
        e.seen = {}
        e.journal.on.update(best=e.keep, seen=e.seen.__setitem__)
        send = lambda x: {"c": "Send", "a": {"x": x, "extra": 0, "size": 500, "flaw": 0}, "n": 1}
        e.ask({"steps": [send(1), send(2)]}, 1e9)
        e.ask({"steps": [{"c": "Ask", "a": {"x": 1}, "n": 1}]}, 1e9)
        before = e.spent
        c = combine.Combine(e, 1)
        c.work(3e11)
        self.assertLessEqual(e.spent - before, 3e11)
        steps = e.finds()["Send"][0].program["steps"]
        self.assertEqual(steps[0]["c"], "Mode")
        self.assertEqual(e.finds()["Send"][0].cost, 10**4 * 1000 * 30)
        self.assertEqual(e.finds()["Ask"][0].cost, 5 * 10**6)
        flaws = {z["a"]["flaw"] for t, cost, p in c.alternatives() for z in p["steps"] if z["c"] == "Send" and cost >= 1.5 * 10**8}
        self.assertEqual(flaws | {steps[-1]["a"]["flaw"]}, {0, 1})

    def test_two_values_of_what_makes_an_object_are_tried_together(self):
        class Made(Toy):
            def __init__(self, budget):
                super().__init__(budget)
                own = lambda name, of, **more: {"name": name, "kind": "id", "of": of, "lo": 0, "hi": 9999, **more}
                self.schema = Schema({"component": "made", "limits": {}, "meters": [], "calls": [
                    {"name": "Make", "trigger": ["build"], "args": [own("x", "x"), own("parts", "part", kind="list", max_len=600), {"name": "type", "kind": "choice", "options": ["a", "b", "c", "d"]}, {"name": "keys", "kind": "int", "lo": 1, "hi": 999}]},
                    {"name": "Send", "trigger": ["person"], "args": [own("x", "x")]}]})

            def ask(self, program, cap, limit=None, exe="worker", state=None):
                tries = []
                for q in program["tries"]:
                    made = next((z["a"] for z in q["steps"] if z["c"] == "Make"), None)
                    parts = min(500, made["parts"]["n"]) if made and made["parts"] else 1
                    changed = [made["type"] == 2, made["keys"] == 999] if made else [False]
                    cost = 10**3 * parts * (999 if all(changed) else 0.5 if any(changed) else 1)
                    i = len(q["steps"]) - 1
                    t = {"ok": True, "calls": {q["steps"][i]["c"]: {"max": cost, "max_step": i, "max_at": 0}}, "steps": [{"ins": 10, "sent": 100} for _ in q["steps"]], "spent": cost + 10}
                    tries.append(t)
                    self.record(q, t, t["spent"])
                self.spent += sum(t["spent"] for t in tries)
                return {"ok": True, "tries": tries, "spent": sum(t["spent"] for t in tries)}

            worth, kept, record, extract_finds, note, keep, cheap = Engine.worth, Engine.kept, Engine.record, Engine.extract_finds, Engine.note, Engine.keep, 10**9

        e = Made(1e13)
        e.best, e.seen, e.log = {}, {}, lambda m: None
        e.journal.on.update(best=e.keep, seen=e.seen.__setitem__)
        found = combine.Combine(e, 1).begin(1e11)
        self.assertEqual(found["Send", False][0].cost, 10**3 * 500 * 999)
        self.assertEqual(e.best, {})
        self.assertLessEqual(e.spent, 1e11)

    def test_calls_without_objects_are_tried_in_front_of_all_others_from_the_start(self):
        class Modal(Toy):
            def __init__(self, budget):
                super().__init__(budget)
                x = {"name": "x", "kind": "id", "of": "x", "lo": 0, "hi": 99}
                self.schema = Schema({"component": "modal", "limits": {}, "meters": [], "calls": [
                    {"name": "Mode", "trigger": ["person"], "args": [{"name": "keys", "kind": "int", "lo": 0, "hi": 999}]},
                    {"name": "Send", "trigger": ["person"], "args": [x, {"name": "with", "kind": "list", "of": "x", "lo": 0, "hi": 99, "max_len": 600}, {"name": "type", "kind": "choice", "options": ["a", "b", "c"]}]}]})

            def ask(self, program, cap, limit=1.0, exe="worker", state=None):
                tries = []
                for q in program["tries"]:
                    keys, costs = 0, []
                    for z in q["steps"]:
                        keys = z["a"].get("keys", keys)
                        w = z["a"].get("with")
                        n = min(500, len(w) if isinstance(w, list) else w["n"]) if w else 1
                        costs.append(10 if z["c"] == "Mode" else 10**3 * n * (1 + keys if z["a"]["type"] == 2 else 1))
                    i = len(costs) - 1
                    t = {"ok": True, "calls": {q["steps"][i]["c"]: {"max": costs[i], "max_step": i, "max_at": 0}}, "steps": [{"ins": c, "sent": 100} for c in costs], "spent": sum(costs)}
                    tries.append(t)
                    if getattr(self, "record_finds", True):
                        self.record(q, t, t["spent"])
                self.spent += sum(t["spent"] for t in tries)
                return {"ok": True, "tries": tries, "spent": sum(t["spent"] for t in tries)}

            worth, kept, extract_finds, record, note, keep, cheap = Engine.worth, Engine.kept, Engine.extract_finds, Engine.record, Engine.note, Engine.keep, 10**9

        e = Modal(1e13)
        e.best, e.finds, e.log = {}, lambda odd=False: Engine.finds(e, odd), lambda m: None
        e.seen = {}
        e.journal.on.update(best=e.keep, seen=e.seen.__setitem__)
        _, initial = shapes.explore(e, 1e11, 1)
        self.assertEqual(e.finds(), {})
        self.assertEqual(initial["Send", False][0].cost, 10**3 * 500 * 1000)
        for call, fs in initial.items():
            for f in fs:
                e.note(call, f)
        e.journal.read()
        self.assertEqual(e.finds()["Send"][0].cost, 10**3 * 500 * 1000)
        self.assertLessEqual(e.spent, 1e11)

    def test_a_look_that_was_stopped_counts_with_the_cost_it_measured(self):
        class Counted(Toy):
            def __init__(self, budget):
                super().__init__(budget)
                x = {"name": "x", "kind": "id", "of": "x", "lo": 0, "hi": 99}
                self.schema = Schema({"component": "counted", "limits": {}, "meters": [], "calls": [
                    {"name": "Mode", "trigger": ["person"], "args": [{"name": "keys", "kind": "int", "lo": 0, "hi": 999}]},
                    {"name": "Send", "trigger": ["person"], "args": [x, {"name": "count", "kind": "int", "lo": 1, "hi": 2000}, {"name": "type", "kind": "choice", "options": ["plain", "first", "late", "second"]}]}]})

            def ask(self, program, cap, limit=1.0, exe="worker", state=None):
                tries = []
                for q in program["tries"]:
                    keys, costs = 0, []
                    for z in q["steps"]:
                        a = z["a"]
                        keys = a.get("keys", keys)
                        expensive = keys and {1: 10**6 * a.get("count", 0), 2: 2 * 10**6 * a.get("count", 0) - 11 * 10**5, 3: 10**6 * a.get("count", 0) - 10**3}.get(a.get("type"))
                        costs.append(10 if z["c"] == "Mode" else expensive or 10**3 * a["count"])
                    i, spent = len(costs) - 1, sum(costs)
                    t = {"ok": True, "calls": {q["steps"][i]["c"]: {"max": costs[i], "max_step": i, "max_at": 0}}, "spent": spent, **({"stopped": True} if spent > q["max_ins"] else {}),
                         "steps": [{"ins": c, "sent": 1000 * (1 + z["a"].get("count", 0))} for c, z in zip(costs, q["steps"])]}
                    tries.append(t)
                    if getattr(self, "record_finds", True):
                        self.record(q, t, spent)
                self.spent += sum(t["spent"] for t in tries)
                return {"ok": True, "tries": tries, "spent": sum(t["spent"] for t in tries)}

            worth, kept, extract_finds, record, note, keep, cheap = Engine.worth, Engine.kept, Engine.extract_finds, Engine.record, Engine.note, Engine.keep, 10**9

        e = Counted(1e13)
        e.best, e.finds = {}, lambda odd=False: Engine.finds(e, odd)
        e.seen = {}
        e.journal.on.update(best=e.keep, seen=e.seen.__setitem__)
        _, initial = shapes.explore(e, 1e11, 1)
        self.assertEqual(initial["Send", False][0].cost, 2 * 10**6 * 2000 - 11 * 10**5)
        self.assertLessEqual(e.spent, 1e11)

    def test_the_first_step_does_the_same_in_any_order_and_an_expensive_form_leaves_the_others_their_money(self):
        class Both(Toy):
            def __init__(self, budget, backwards):
                super().__init__(budget)
                self.backwards, self.asked = backwards, []
                x = {"name": "x", "kind": "id", "of": "x", "lo": 0, "hi": 9999}
                self.schema = Schema({"component": "both", "limits": {}, "meters": [], "calls": [
                    {"name": "Mode", "trigger": ["person"], "args": [{"name": "keys", "kind": "int", "lo": 0, "hi": 999}]},
                    {"name": "Huge", "trigger": ["person"], "args": [x, {"name": "count", "kind": "int", "lo": 1, "hi": 2000}, {"name": "type", "kind": "choice", "options": ["a", "b"]}]},
                    {"name": "Send", "trigger": ["person"], "args": [x, {"name": "with", "kind": "list", "of": "x", "lo": 0, "hi": 9999, "max_len": 3000}]}]})

            def map(self, f, items, each=1):
                items = list(items)
                return [f(x) for x in items[::-1]][::-1] if self.backwards else [f(x) for x in items]

            def ask(self, program, cap, limit=1.0, exe="worker", state=None):
                tries = []
                for q in program["tries"]:
                    keys, costs = 0, []
                    for z in q["steps"]:
                        a = z["a"]
                        keys = a.get("keys", keys)
                        w = a.get("with")
                        n = min(512, len(w) if isinstance(w, list) else w["n"]) if w else 1
                        costs.append(10 if z["c"] == "Mode" else 10**4 * n * (100 if keys else 1) if z["c"] == "Send" else 10**4 * a["count"] * (2000 if keys and a["type"] else 1))
                    self.asked.append(json.dumps(q["steps"]))
                    i, spent = len(costs) - 1, sum(costs)
                    t = {"ok": True, "calls": {q["steps"][i]["c"]: {"max": costs[i], "max_step": i, "max_at": 0}}, "spent": spent, **({"stopped": True} if spent > q["max_ins"] else {}),
                         "steps": [{"ins": c, "sent": 100 + z["a"].get("count", 0)} for c, z in zip(costs, q["steps"])]}
                    tries.append(t)
                    if getattr(self, "record_finds", True):
                        self.record(q, t, spent)
                self.spent += sum(t["spent"] for t in tries)
                return {"ok": True, "tries": tries, "spent": sum(t["spent"] for t in tries)}

            worth, kept, extract_finds, record, note, keep, cheap = Engine.worth, Engine.kept, Engine.extract_finds, Engine.record, Engine.note, Engine.keep, 10**9

        seen = []
        for backwards in (False, True):
            e = Both(1e13, backwards)
            e.best, e.finds = {}, lambda odd=False, e=e: Engine.finds(e, odd)
            e.seen = {}
            e.journal.on.update(best=e.keep, seen=e.seen.__setitem__)
            _, initial = shapes.explore(e, 6e10, 1)
            self.assertEqual((initial["Huge", False][0].cost, initial["Send", False][0].cost), (4 * 10**10, 10**6 * 512))
            seen.append(sorted(e.asked))
        self.assertEqual(*seen)

    def test_one_program_stands_for_all_targets_that_it_serves(self):
        a, b, d = (find.Find(cost, spent, {"steps": [name]}) for cost, spent, name in ((1000, 3, "a"), (999, 4, "b"), (900, 1, "d")))
        out = find.shared_first({"x": [a, d], "y": [b, a._replace(cost=998), d], "z": [b, d]})
        self.assertEqual({t: l[0].text for t, l in out.items()}, {"x": a.text, "y": a.text, "z": b.text})
        self.assertEqual({t: len(l) for t, l in out.items()}, {"x": 2, "y": 3, "z": 2})
        self.assertEqual(find.shared_first({"x": [a, b._replace(spent=2)]})["x"][0].text, b.text)

    def test_calls_of_the_operator_are_never_part_of_a_setup(self):
        s = Schema({**RAW, "calls": RAW["calls"] + [{"name": "Tune", "trigger": ["operator"], "args": []}]})
        self.assertEqual(s.outside, {"Tune"} | {c["name"] for c in RAW["calls"] if set(c["trigger"]) <= {"operator", "query"}})
        r = random.Random(1)
        for _ in range(50):
            self.assertFalse(set().union(*map(names, recipes.walk(s, r))) & s.outside)

    def test_a_part_that_never_ran_has_no_step_also_behind_a_setting(self):
        tune, add = {"c": "Tune", "a": {}, "n": 1}, {"c": "Add", "a": {"t": 1, "p": 1}, "n": 1}
        e = Engine.__new__(Engine)
        e.schema, e.seen, e.best, e.cheap = Schema({**RAW, "calls": RAW["calls"] + [{"name": "Tune", "trigger": ["setting"], "args": []}]}), {}, {}, 1e9
        ran, never = {"max": 5 * 10**8, "max_at": 0}, {"max": 0, "max_step": -1, "max_at": -1, "top_step": -1}
        for setting in ([], [tune]):
            n = len(setting)
            for steps in ([add], [add, add]):
                answer = {"ok": True, "odd": 0, "spent": 10**9, "steps": [{}] * (n + len(steps)), "calls": {"Add": {**ran, "max_step": n + len(steps) - 1}, "Drop": {**never}, **({"Tune": {**ran, "max_step": 0}} if n else {})}, "whole": {"Add": {"new": {**ran, "max_step": n + len(steps) - 1}, "both": {**never}}}}
                a = engine.after_setting(answer, setting)
                self.assertEqual((a["whole"]["Add"]["both"], a["calls"]["Drop"]), (never, never))
                for only_worth in (False, True):
                    found = {name: f.at for (name, _), _, f in e.extract_finds({"steps": steps}, a, a["spent"], only_worth=only_worth)}
                    self.assertEqual(found, dict.fromkeys(("Add", engine.PART_SEPARATOR.join(("Add", "new"))), (len(steps) - 1, 0)))
        inside = engine.after_setting({"calls": {"Drop": {**ran, "max_step": 0}}, "steps": [{}]}, [tune])
        self.assertEqual(e.extract_finds({"steps": []}, inside, 1), [])

    def test_a_find_with_a_setting_stands_beside_one_without(self):
        with tempfile.TemporaryDirectory() as d:
            (Path(d) / "schema.json").write_text(json.dumps({**RAW, "calls": RAW["calls"] + [{"name": "Tune", "trigger": ["setting"], "args": []}]}))
            costs, budgets = {(): {"call:Add": 9000, "call:Drop": 9000}, ("Tune",): {"call:Add": 90000, "call:Drop": 9100}}, []

            def search(folder, seed, budget, *_, setting=(), **k):
                key = tuple(z["c"] for z in setting)
                budgets.append((key, round(budget)))
                return {"spent": 1, "results": [{"target": t, "claim": v, "program": {"steps": [{"c": t[5:], "a": {}}]}, "measured": {"state": {"steps": 1}}} for t, v in costs[key].items()]}
            with mock.patch.object(find, "search", search):
                out = find.find(Path(d), 1, 1000, 1, lambda m: None)
        self.assertEqual(budgets, [((), 900), (("Tune",), 100)])
        self.assertEqual([(r["target"], r["claim"], r.get("settings"), [z["c"] for z in r["program"]["steps"]], r["measured"]["state"]["steps"]) for r in out["results"]],
                         [("call:Add", 90000, ["Tune"], ["Tune", "Add"], 2), ("call:Add", 9000, None, ["Add"], 1), ("call:Drop", 9000, None, ["Drop"], 1)])

    def test_a_step_that_is_not_listed_without_a_setting_counts_by_its_most_expensive_part(self):
        row = lambda target, claim, **parts: {"target": target, "claim": claim, **({"with": parts} if parts else {})}
        old = [row("step:Add", 90000, Read=80000, Sort=7000), row("call:Sort", 20000)]
        new = [row("step:Add+Sort", 50000, Sort=21000), row("step:Drop+Sort", 50000, Sort=30000), row("call:Look", 3000), row("call:Late", 100)]
        self.assertEqual([r["target"] for r in find.more_expensive(new, old)], ["step:Drop+Sort", "call:Look"])

    def test_a_setting_of_the_operator_is_used_and_told(self):
        from steps import names, settings
        s = Schema({**RAW, "calls": RAW["calls"] + [{"name": "Tune", "trigger": ["setting"], "args": [{"name": "size", "kind": "int", "lo": 4, "hi": 64}]}]})
        self.assertIn("Tune", s.outside)
        r = random.Random(1)
        self.assertNotIn("Tune", set().union(*(names(z) for _ in range(200) for z in recipes.walk(s, r))))
        sizes = [find.drawn(s, seed)[0]["a"]["size"] for seed in range(300)]
        self.assertTrue(min(sizes) == 4 and 50 < max(sizes) <= 64)
        self.assertEqual(settings(s, [{"c": "Add", "a": {}}, {"n": 2, "s": [{"c": "Tune", "a": {}}]}]), ["Tune"])
        self.assertEqual(settings(s, [{"c": "Add", "a": {}}]), [])

    def test_a_finishing_call_ends_each_try(self):
        raw = {**RAW, "calls": [*RAW["calls"], {"name": "One", "trigger": ["person"], "args": []}, {"name": "End", "trigger": ["person"], "finish": True, "args": []}]}
        s, steps = Schema(raw), [{"c": "One", "a": {}}]
        self.assertEqual([z["c"] for z in finished(s, steps)], ["One", "End"])
        self.assertEqual([z["c"] for z in finished(s, finished(s, steps))], ["One", "End"])
    def test_steps_without_an_object_are_repeated_until_their_meter_is_full(self):
        e, s = boxed()
        r, look = random.Random(1), s.source.by["Look"][0]
        counts = {z.get("n", 1) for _ in range(200) for x in [find.Instance(look, r, s.s)] for z in sum(x.render({}, {}, x.room({}, {}), {}), []) if z.get("c") == "Tick"}
        self.assertTrue({1, 12} < counts)
        state = s.odd[0]
        s.fill_up(state)
        s.journal.read()
        before, body, _ = s.inside(state, s.ways(state)[0])
        self.assertEqual(e.run({"steps": before + body}, {}, 0, 1e12)["meters"], {"size": 400, "level": 12})

    def test_a_definition_may_name_another_object_outside_of_a_list(self):
        schema = Schema({"component": "def", "meters": [], "calls": [
            {"name": "Make", "trigger": ["build"], "args": [{"name": "t", "kind": "id", "of": "thing", "lo": 0, "hi": 99}, {"name": "parent", "kind": "id", "of": "thing", "lo": 0, "hi": 99}]},
            {"name": "Use", "trigger": ["person"], "args": [{"name": "t", "kind": "id", "of": "thing", "lo": 0, "hi": 99}]},
        ]})
        state = pairs.ObjectNumbers(schema, [{"c": "Use", "a": {"t": 7}}])
        fs = [f for f in pairs.forms(schema, state, collections.defaultdict(set)) if f.make]
        self.assertTrue(fs)
        self.assertEqual(fs[0].make[0]["a"]["parent"], 7)

    def test_a_rare_thing_is_made_before_a_full_state(self):
        e, s = boxed()
        state = s.odd[0]
        before, body, _ = s.inside(state, s.ways(state)[0])
        self.assertEqual([z["a"]["colour"] for z in before], [1, 2])
        xs = [s.instance(random.Random(i), state, [step]) for i, step in enumerate([{"c": "Seek", "a": {"colour": 0}}] * 5)]
        self.assertEqual(sum("Add" in names(z) for z in s.program(state, s.ways(state)[0], xs, 1e6, xs[0])[0]), 3)
        things = e.run({"steps": before + body}, {}, 0, 1e12)["things"]
        self.assertEqual(sorted(collections.Counter(things.values()).values()), [1, 1, 398])
        s.fill_up(state)
        s.search()
        self.assertEqual((e.top["Seek"], e.top["Look"]), (400 * 10**5, 13000))

    def test_a_try_that_was_cut_off_runs_once_more_with_a_larger_limit(self):
        e, s = boxed(1e12)
        state = s.odd[0]
        order = s.ways(state)[0]
        x = s.instance(random.Random(1), state, [{"c": "Seek", "a": {"colour": 1}}])
        x.steps[-1].update(own=None, a={"colour": 1})
        s.price[state] = 4e5
        got = {call: (v, cut) for (call, _), (v, cut, _) in s.batch(state, order, 1e5, [[x], [x]], 1e3, 1e9, 2e6)[0].items()}
        self.assertEqual(got["Seek"], (400 * 10**5, False))
        s.price[state] = 4e5
        got = s.batch(state, order, 1e5, [[x], [x]], 1e3, 1e9)[0]
        self.assertTrue(all(cut and v < 1e7 for v, cut, _ in got.values()))

    def test_search_ends_when_nothing_runs(self):
        e = Toy(3e9)
        e.ask = lambda *a, **k: None
        s = find.Search(e, 1)
        given(s, {"Drop": [[{"c": "Drop", "a": {"ts": [0]}}]]})
        s.search()
        self.assertFalse(s.table["Drop"])

    def test_an_expensive_find_of_another_kind_stays_beside_a_more_expensive_one(self):
        class Seen(Engine):
            def __init__(self):
                self.schema, self.best, self.cheap, self.journal, self.seen = Schema(RAW), {}, 1e12, Journal(), {}
                self.journal.on.update(best=self.keep, seen=self.see)
        e = Seen()

        def ran(cost, before):
            steps = [*[{"c": before, "a": {}, "n": 1}] * bool(before), {"c": "Add", "a": {"t": cost}, "n": 1}]
            e.record({"steps": steps}, {"ok": True, "odd": 0, "steps": [{}] * len(steps), "calls": {"Add": {"max": cost, "max_step": len(steps) - 1, "max_at": 0}}}, 1)
        for cost, before in ((2e8, "Drop"), (3e8, ""), (9e9, "Drop"), (8.9e9, "Drop"), (8e9, "Drop"), (5e7, "Clear")):
            ran(cost, before)
        for cost in range(10):
            ran(2e10 + 1e9 * cost, "Drop")
        e.journal.read()
        self.assertEqual({(n, before, f.cost) for (n, before, *_), f in e.seen.items()} & {("Add", "Drop", 2e8), ("Add", "", 3e8), ("Add", "Drop", 9e9)}, {("Add", "Drop", 2e8), ("Add", "", 3e8), ("Add", "Drop", 9e9)})
        self.assertFalse(any(f.cost < 1e8 for f in e.seen.values()))

    def test_calls_with_other_lists_are_seen_apart(self):
        schema = Schema({"component": "lists", "meters": [], "calls": [{"name": "Rare", "trigger": ["batch"], "args": [{"name": n, "kind": "list", "of": "x", "lo": 0, "hi": 9, "max_len": 9} for n in ("xs", "ys")]}]})
        call = lambda **a: {"c": "Rare", "a": a, "n": 3}
        self.assertEqual([engine.lists_of(schema, last_call({"n": 2, "s": [call(), call(**a)]})) for a in ({}, {"xs": [1]}, {"xs": {"b": 0, "n": 9}, "ys": []}, {"ys": [1, 2]})], [(0, 0), (1, 0), (2, 0), (0, 2)])

    def test_pairs_run_behind_full_states_and_every_call_alone_only_without_one(self):
        e, s = boxed()
        way = s.fills[0]
        self.assertEqual(s.one_state_of_each_kind(), [])
        way.levels = {"level": 1.0}
        (kind, steps, price), = s.one_state_of_each_kind()
        self.assertEqual(kind, {"level"})
        self.assertIn((steps, price), [(sum(s.inside(state, find.fill.ROW_ORDER)[:2], []), s.price[state]) for state in s.filled])

    def test_of_what_was_seen_the_most_expensive_of_each_other_cause_is_confirmed(self):
        def seen(cost, name):
            return find.Find(cost, 10, {"steps": [name]}, at=(0, 0))
        mine, same, other, less, gone = seen(9e9, "mine"), seen(4e9, "same"), seen(3e8, "other"), seen(2e8, "less"), seen(1.5e8, "gone")
        where = {("Add+", mine.text): {"x": 1.0}, ("Add+Work", same.text): {"x": 0.9, "y": 0.1}, ("Add", other.text): {"y": 1.0}, ("Add", less.text): {"y": 0.8, "x": 0.2}, ("Add", gone.text): {"z": 1.0}}
        f = find.Finish.__new__(find.Finish)
        f.e = types.SimpleNamespace(schema=types.SimpleNamespace(outside=set()), budget=1e12, log=lambda m: None, seen={("Add+Work", "a", 1, ()): same, ("Add", "b", 2, ()): other, ("Add", "c", 3, ()): less, ("Add", "d", 4, ()): gone})
        f.again = lambda heads: {t: [{"Add": {"max": x.cost if x is not gone else 1}}] * 2 for g in heads for t, (x, _) in ((t, (next(y for y in (other, gone) if y.text == t), 0)) for t in g)}
        self.assertEqual([(t, before, x.cost, x.seeds) for t, before, x, _ in f.beside([("Add+", mine)], where)], [("Add", "b", 3e8, [3e8] * 3)])
        self.assertEqual([find.target_name(t) for t in ("Add", "Add+", "Add+Add", "Add+Work")], ["call:Add", "step:Add", "step:Add", "step:Add+Work"])

    def test_from_standalone_wake_json_seeds_best_and_initial_finds_without_keyerror(self):
        sc = Schema({"component": "wakecomp", "limits": {}, "meters": [], "calls": [
            {"name": "Prep", "trigger": ["person"], "args": []},
            {"name": "Gated", "trigger": ["person"], "args": []},
            {"name": "Eval", "trigger": ["person"], "finish": True, "args": []},
        ]})

        class WakeEngine(Engine):
            on = []

            def __init__(self, folder):
                self.schema, self.folder, self.budget, self.jobs, self.setting, self.record_finds = sc, folder, 1e9, 1, [], True
                self.sums = engine.Shared({"spent": 0, "held": 0, "runs": 0, "heap": 0, "full": 0, "lost": 0})
                self.lock = threading.RLock()
                self.best, self.seen, self.workers, self.slots, self.until, self.own, self.cheap, self.budget_ctl = {}, {}, {}, [], None, 0, 1e7, None
                self.journal = Journal()
                self.journal.on.update(best=self.keep, seen=self.see)
                self.keeper = Keeper()
                self.log = lambda *_: None
                self.places = memoryview(mmap.mmap(-1, len(sc.calls) * PLACES_PER_CALL * PLACE_BYTES)).cast("I")
                self.asks = 0

            def map(self, f, items, each=1):
                return [f(x) for x in items]

            def check_seeds(self):
                pass

            def forget(self):
                pass

            def renew(self, exe="worker"):
                pass

            def close(self):
                pass

            def told(self):
                return ""

            def _send(self, exe, program):
                self.asks += 1
                cs = [z["c"] for z in program["steps"]]
                if "tries" in program:
                    tries = []
                    for t in program["tries"]:
                        tcs = [*cs, *[z["c"] for z in t["steps"]]]
                        cost = 50000 if tcs == ["Prep", "Gated", "Eval"] else 100
                        tries.append({"ok": True, "odd": 0, "spent": cost, "calls": {"Eval": {"max": cost, "max_step": len(t["steps"]) - 1, "max_at": 0}}, "steps": [{"calls": 1, "skipped": 0, "ins": cost}] * len(t["steps"])})
                    return {"ok": True, "odd": 0, "spent": sum(x["spent"] for x in tries), "setup": 0, "calls": {}, "steps": [], "tries": tries}
                cost = 50000 if cs == ["Prep", "Gated", "Eval"] else 100
                return {"ok": True, "odd": 0, "spent": cost, "calls": {"Eval": {"max": cost, "max_step": len(cs) - 1, "max_at": 0}}, "steps": [{"calls": 1, "skipped": 0, "ins": cost}] * len(cs)}

        with tempfile.TemporaryDirectory() as d:
            folder = Path(d) / "other_dir_name"
            folder.mkdir()
            (folder / "schema.json").write_text(json.dumps(sc.raw))
            wake_json = Path(d) / "wake.json"
            wake_json.write_text(json.dumps({"component": "wakecomp", "woken": [{"call": "Gated", "cost": 50000, "program": {"steps": [{"c": "Prep", "a": {}}, {"c": "Gated", "a": {}}]}}]}))
            empty_json = Path(d) / "empty_wake.json"
            empty_json.write_text(json.dumps({"component": "wakecomp", "woken": []}))

            e0 = WakeEngine(folder)
            self.addCleanup(e0.journal.file.close)
            s0 = find.Search(e0, 1)
            s0.fills = []
            aside0 = {}
            s0.carry([str(empty_json)], aside0)
            self.assertEqual(e0.asks, 0)
            self.assertEqual(aside0, {})

            e = WakeEngine(folder)
            self.addCleanup(e.journal.file.close)
            with mock.patch.object(find, "Engine", lambda *a, **k: e), \
                 mock.patch.object(find.fill, "solve", lambda *a, **k: []):
                res = find.search(folder, 1, 1e9, 1, lambda *_: None, given=[str(wake_json)], leave=("begin", "alone", "changes", "levels", "combine"), crossing=0, timed=False)
            self.assertTrue(any(r["target"] == "call:Eval" and r["claim"] == 50000 for r in res["results"]))
            self.assertIn(("Eval", False), e.best)

            many_json = Path(d) / "many_wake.json"
            many_json.write_text(json.dumps({"component": "wakecomp", "woken": [{"call": "Gated", "cost": 50000, "program": {"steps": [{"c": "Prep", "a": {}, "n": i + 1}, {"c": "Gated", "a": {}}]}} for i in range(40)]}))
            e2 = WakeEngine(folder)
            e2.budget = 1e6
            e2.budget_ctl = engine.Budget(e2, max_ins=None, phases=("carry",))
            self.addCleanup(e2.journal.file.close)
            s2 = find.Search(e2, 1)
            s2.fills = []
            s2.carry([str(many_json)], {})
            self.assertLessEqual(e2.spent, (find.CARRY_SHARE / 2) * e2.budget)
            self.assertLess(e2.asks, 40)

    def test_kernel_instructions_have_a_price_of_their_own(self):
        a = {"calls": {"Add": {"max": 5000, "max_step": 0, "max_at": 0, "max_kins": 1000, "max_l2": 10}}}
        with mock.patch.multiple(engine, KERNEL_INSTRUCTIONS=2.5, MISS_INSTRUCTIONS=100):
            self.assertEqual(engine.with_times(a["calls"], a)["time:Add"]["max"], 8500)
            self.assertEqual(engine.estimated_time(5000, None, 0), 5000)

    def test_beside_confirmation_not_starved_after_label_when_slowest_empty(self):
        sc = Schema(RAW)
        primary = Find(int(2e8), int(1e8), {"steps": [{"c": "Add", "a": {"t": 0, "p": 0}}], "digest": "none"}, at=(0, 0))
        secondary = Find(int(1.5e8), int(1e8), {"steps": [{"c": "Drop", "a": {"ts": [0]}}, {"c": "Add", "a": {"t": 0, "p": 0}}], "digest": "none"}, at=(1, 0))

        class LabelEngine(Engine):
            on = []

            def __init__(self, folder):
                self.schema, self.folder, self.budget, self.jobs, self.setting, self.record_finds = sc, folder, 1e10, 1, [], True
                self.sums = engine.Shared({"spent": 9.5e9, "held": 0, "runs": 10, "heap": 0, "full": 0, "lost": 0})
                self.lock = threading.RLock()
                self.best = {("Add", False): [primary]}
                self.seen = {("Add", "Drop", 1, ()): secondary}
                self.workers, self.slots, self.until, self.own, self.cheap, self.budget_ctl = {}, [], None, 0, 1e7, None
                self.journal = Journal()
                self.journal.on.update(best=self.keep, seen=self.see)
                self.keeper = Keeper()
                self.log = lambda *_: None
                self.places = memoryview(mmap.mmap(-1, len(sc.calls) * PLACES_PER_CALL * PLACE_BYTES)).cast("I")

            def map(self, f, items, each=1):
                return [f(x) for x in items]

            def check_seeds(self):
                pass

            def forget(self):
                pass

            def renew(self, exe="worker"):
                pass

            def close(self):
                pass

            def told(self):
                return ""

            def slowest(self, listed):
                return {}

            def _send(self, exe, program):
                if exe == "worker_full":
                    tries = []
                    for t in program["tries"]:
                        tag = "sec" if any(z["c"] == "Drop" for z in t["steps"]) else "pri"
                        tries.append({"ok": True, "odd": 0, "spent": 2.25e9, "places": [[tag]]})
                    return {"ok": True, "odd": 0, "spent": 4.5e9, "setup": 0, "tries": tries}
                tries = []
                for t in program["tries"]:
                    is_sec = any(z["c"] == "Drop" for z in t["steps"])
                    cost = int(1.5e8) if is_sec else int(2e8)
                    tries.append({"ok": True, "odd": 0, "spent": int(1e8), "calls": {"Add": {"max": cost, "max_step": len(t["steps"]) - 1, "max_at": 0}}, "steps": [{"calls": 1, "skipped": 0, "ins": cost}] * len(t["steps"])})
                return {"ok": True, "odd": 0, "spent": sum(x["spent"] for x in tries), "setup": 0, "calls": {}, "steps": [], "tries": tries}

        with tempfile.TemporaryDirectory() as d:
            folder = Path(d)
            (folder / "schema.json").write_text(json.dumps(sc.raw))
            e = LabelEngine(folder)
            self.addCleanup(e.journal.file.close)
            with mock.patch.object(find, "Engine", lambda *a, **k: e), \
                 mock.patch.object(find.fill, "solve", lambda *a, **k: []), \
                 mock.patch.object(find.places, "shares", lambda x, exe: {"fn_sec": 1.0} if x == ["sec"] else {"fn_pri": 1.0}), \
                 mock.patch.object(find.Combine, "begin", lambda *a: {}), mock.patch.object(find.shapes, "explore", lambda *a: ([], {})):
                res = find.search(folder, 1, 1e10, 1, lambda *_: None, label=True, leave=("alone", "changes", "levels", "combine"), crossing=0, timed=False)
            self.assertTrue(any(r["target"] == "call:Add" and r.get("a") == "Drop" and r["claim"] == int(1.5e8) for r in res["results"]), res["results"])
            self.assertTrue(any(r["target"] == "call:Add" and "a" not in r and r["claim"] == int(2e8) for r in res["results"]), res["results"])


class Box:
    """Things of three colours; Seek looks at one thing after the other until one has its colour, Look costs as much as Tick was made."""

    schema = Schema({"component": "box", "limits": {}, "meters": [{"name": "size", "max": 400}, {"name": "level", "max": 12}], "calls": [
        {"name": "Add", "trigger": ["person"], "args": [{"name": "x", "kind": "id", "of": "x", "lo": 0, "hi": 9999}, {"name": "colour", "kind": "choice", "options": ["a", "b", "c"]}]},
        {"name": "Seek", "trigger": ["clock"], "args": [{"name": "colour", "kind": "choice", "options": ["a", "b", "c"]}]},
        {"name": "Tick", "trigger": ["clock"], "args": []}, {"name": "Look", "trigger": ["clock"], "args": []}]})

    def __init__(self, budget):
        self.keeper, self.budget, self.jobs, self.spent, self.own = Keeper(), budget, 1, 0, 0
        self.lock, self.log, self.journal, self.finds = threading.RLock(), lambda m: None, Journal(), lambda odd=False: {}
        self.places, self.top = memoryview(mmap.mmap(-1, len(self.schema.calls) * PLACES_PER_CALL * PLACE_BYTES)).cast("I"), collections.Counter()

    def map(self, f, items, each=1):
        return [f(x) for x in items]

    def ask(self, program, cap, limit=1.0, exe="worker", state=None):
        if self.spent + cap > limit * self.budget:
            return None
        there = state and self.keeper.has(state)
        a = self.run(program, {}, 0, 1 << 60 if there else cap)
        setup = 0 if there else a["spent"]
        tries = [self.run(t, a["things"], a["meters"]["level"], t.get("max_ins", cap)) for t in program.get("tries", ())]
        if state:
            self.keeper.there.add(state)
        a = {**a, "setup": a["spent"], "tries": tries, "spent": setup + sum(t["spent"] for t in tries)}
        self.spent += a["spent"]
        return a

    def run(self, program, things, level, cap):
        things, calls, steps, spent, cut = dict(things), {}, [], 0, None

        def at(v, index):
            x = v if isinstance(v, int) else v["b"] + sum(k * i for k, i in zip(v["k"], index))
            return x % v["m"] if isinstance(v, dict) and v.get("m") else x

        def go(z, index):
            nonlocal level, spent, cut
            for i in range(z.get("n", 1)):
                if spent > cap:
                    return
                if "s" in z:
                    for y in z["s"]:
                        go(y, index + [i])
                    continue
                args = {k: at(v, index + [i]) for k, v in z["a"].items()}
                skip, cost = z["c"] == "Add" and (args["x"] in things or len(things) >= 400), 1000
                if z["c"] == "Add" and not skip:
                    things[args["x"]] = args["colour"]
                elif z["c"] == "Tick":
                    level = min(12, level + 1)
                elif z["c"] == "Look":
                    cost = 1000 * (1 + level)
                elif z["c"] == "Seek":
                    many = sum(v == args["colour"] for v in things.values())
                    cost = 10**5 * len(things) // many if many else 1000
                whole, cost = cost, min(cost, max(1, int(cap - spent) + 1))
                step["calls"], step["skipped"], step["ins"], spent = step["calls"] + 1, step["skipped"] + skip, step["ins"] + cost, spent + cost
                if cost < whole:
                    cut = [len(steps), step["calls"] - 1]
                else:
                    self.top[z["c"]] = max(self.top[z["c"]], cost)
                if not skip and cost > calls.get(z["c"], {"max": 0})["max"]:
                    calls[z["c"]] = {"max": cost, "max_step": len(steps), "max_at": step["calls"] - 1}

        for z in program["steps"]:
            step, late = {"calls": 0, "skipped": 0, "ins": 0}, spent > cap
            go(z, [])
            step["meters"] = {} if late else {"size": len(things), "level": level}
            steps.append(step)
        return {"ok": True, "things": things, "steps": steps, "calls": calls, "spent": spent, "odd": 0, "shape": len(things), "meters": {"size": len(things), "level": level},
                **({"stopped": True} if spent > cap else {}), **({"cut": cut} if cut else {})}


def boxed(budget=3e9):
    def step(call, **a):
        return {"c": call, "a": a}

    e = Box(budget)
    s = find.Search(e, 1)
    way = find.fill.Way(e, [{"parts": [[0, "Add", {"x": {"how": "outer", "by": 1, "new": 1}, "colour": 0}]], "inner": 1, "rounds": 400, "shape": None}], 4e5)
    way.levels = {}
    with mock.patch.object(find.fill, "solve", lambda *_: [way]):
        s.prepare()
    pairs.cross_states(e, s.fallback_states(), find.PLAIN_SHARE * e.budget, e.log, include_pairs=False)
    known = {"Add": [[step("Add", x=0, colour=0)]], "Seek": [[step("Add", x=0, colour=0), step("Seek", colour=0)]], "Tick": [[step("Tick")]], "Look": [[step("Tick"), step("Look")]]}
    s.source.out = [(call, steps) for call, l in known.items() for steps in l]
    s.source.by.clear()
    s.source.by.update(known)
    s.source.learn, s.source.raising = lambda level, share: None, {"level": known["Tick"][0]}
    return e, s


def given(s, known, price=None):
    s.source.out = [(call, steps) for call, l in known.items() for steps in l]
    s.recipes = s.source.by = known
    s.source.learn = lambda level, share: None
    s.enter(price or {None: 0})
    s.states = s.plain = list(price or [None])


class Keeper:
    def __init__(self):
        self.there = set()

    def ask(self):
        pass

    def has(self, state):
        return state in self.there

    def close(self):
        pass


class Toy:
    def __init__(self, budget):
        self.keeper = Keeper()
        self.schema, self.budget, self.jobs, self.spent = Schema(RAW), budget, 1, 0
        self.lock, self.log, self.most_expensive = threading.RLock(), lambda m: None, []
        self.best, self.finds, self.own, self.journal = {}, lambda odd=False: {}, 0, Journal()
        self.places = memoryview(mmap.mmap(-1, len(self.schema.calls) * PLACES_PER_CALL * PLACE_BYTES)).cast("I")

    def map(self, f, items):
        return [f(x) for x in items]

    def ask(self, program, cap, limit=1.0, exe="worker"):
        if self.spent + cap > limit * self.budget:
            return None
        steps, calls, total = [], {}, 0
        for i, s in enumerate(program["steps"]):
            n, own = last_call(s)["c"], count(s)
            steps.append({"calls": own, "skipped": 0, "ins": own * 3000})
            total += own * 3000
            if 3000 + own > calls.get(n, {"max": 0})["max"]:
                calls[n] = {"max": 3000 + own, "max_step": i, "max_at": own - 1}
            if total > cap:
                break
        self.spent += total
        self.most_expensive.append(total)
        return {"ok": True, "steps": steps, "calls": calls, "spent": total, "stopped": total > cap}


if __name__ == "__main__":
    unittest.main()
