import contextlib
import copy
import io
import itertools
import json
import shutil
import subprocess
import sys
import tempfile
import time
import types
import unittest
import unittest.mock
from concurrent.futures import Future
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / "search"))

import engine
import heap_search
import rounds

THING = {"name": "thing", "kind": "id", "of": "thing", "lo": 0, "hi": 9999}


def raw(*calls):
    return {"component": "c", "sent": {"name": "bytes", "speed": 10**7}, "prices": [], "triggers": {"person": 0}, "waits": [60], "limits": {}, "meters": [], "calls": [{"name": n, "trigger": ["person"], "args": args} for n, args in calls]}


def value(v, at, r):
    if not isinstance(v, dict):
        return v
    x = v.get("b", 0) + v.get("r", 0) * r + sum(k * i for k, i in zip(v.get("k", ()), at))
    return [x + v.get("e", 0) * i for i in range(v["n"])] if "n" in v else x


class TooSoon(Exception):
    pass


class Toy:
    jobs, budget, not_run, spent, runs = 1, 1, 0, 0, 0

    def __init__(self, calls, marks=True):
        self.marks = marks
        self.made, self.sums = {n: f for n, (_, f) in calls.items()}, engine.Shared({"heap": 0, "unread": 0})
        self.schema, self.folder, self.asked, self.journal = engine.Schema(raw(*((n, args) for n, (args, _) in calls.items()))), Path("/none"), [], engine.Journal()

    def log(self, line):
        pass

    def map(self, f, items, each=1):
        return [f(x) for x in items]

    def step(self, c, s, at, r, out):
        for i in range(s.get("n", 1)):
            for inner in s.get("s", ()):
                self.step(c, inner, (*at, i), r, out)
            if "c" in s:
                call, before = out["calls"].setdefault(s["c"], {"calls": 0, "skipped": 0}), sum(c["heap"].values())
                high = self.made[s["c"]](c, {n: value(v, (*at, i), r) for n, v in s["a"].items()})
                call["calls" if high is not None else "skipped"] += 1
                if high is not None:
                    out["sent"] += 100
                    high = max(high, sum(c["heap"].values()) - before)
                    if high > call.get("top_peak", 0):
                        call.update(top_peak=high, top_step=out["at"], top_at=call["calls"] + call["skipped"] - 1, top_ins=50)

    def one(self, c, p):
        c["pass"] = p.get("loop", {}).get("pass", 0)
        try:
            return self.ran(c, p)
        except RuntimeError:
            return {"ok": False}

    def ran(self, c, p):
        begun, full = sum(c["heap"].values()), False
        loop, steps, calls, rows = p.get("loop"), [], {}, {"ins": [], "skipped": [], "sent": [], "held": [], "made": {"component": [], "returned": [], "outside": []}, "meters": []}
        for at, s in enumerate(p["steps"]):
            steps.append({"sent": 0})
            if loop and loop["from"] < at <= loop["to"]:
                continue
            for r in range(loop["rounds"] if loop and at == loop["from"] else 1):
                sent, before = 0, sum(x["skipped"] for x in calls.values())
                for k in range(at, loop["to"] + 1) if loop and at == loop["from"] else (at,):
                    out = {"calls": calls, "sent": 0, "at": k}
                    try:
                        self.step(c, p["steps"][k], (), r, out)
                    except TooSoon:
                        return {"ok": True, "spent": 1, "steps": steps, "calls": calls, "odd": 1, "stopped": True, **({"loop": rows} if loop else {})}
                    sent += out["sent"]
                steps[-1]["sent"] += sent
                if loop and at == loop["from"]:
                    for k, v in (("ins", 50), ("skipped", sum(x["skipped"] for x in calls.values()) - before), ("sent", sent), ("held", sum(c["heap"].values())), ("meters", [])):
                        rows[k].append(v)
                    for k in rows["made"]:
                        rows["made"][k].append(c["heap"].get(k, 0))
                full = sum(c["heap"].values()) - begun > p["max_heap"]
                if full:
                    break
        return {"ok": True, "spent": 1, "steps": steps, "calls": calls, **({"loop": rows} if loop else {}), **({"stopped": True, "heap_limit": True} if full else {})}

    def ask(self, p, cap, limit=None, exe="worker", state=None):
        assert "max_heap" in p and all("max_heap" in t for t in p.get("tries", ()))
        c = {"heap": {"component": 0, "outside": 0}, "there": {}}
        a, known = self.one(c, p), not p["steps"] or exe == "worker_full" and self.marks and {"made", "own_peak", "top_own"} & {*p.get("only", ())}
        self.asked += [json.dumps([exe, p["steps"], t["steps"], t.get("loop")]) for t in p.get("tries", ())]
        tries = [self.one(copy.deepcopy(c), t) for t in p.get("tries", ())]
        for x, t in zip(tries, p.get("tries", ())):
            if not known and "loop" in x:
                del x["loop"]["made"]
            if "steps" not in t.get("only", p.get("only", ["steps"])):
                x.pop("steps", None)
        return {**a, **({"tries": tries} if tries else {})}


class Apart(Toy):
    def map(self, f, items, each=1):
        return [f(x) for x in copy.deepcopy(items)]


def leaves(component, outside=0, high=0):
    def f(c, a):
        c["heap"]["component"] += component
        c["heap"]["outside"] += outside
        return high
    return [], f


def add(c, a):
    there = c["there"]
    if a["thing"] not in there:
        there[a["thing"]] = 500
        c["heap"]["component"] += 500
        if len(there) > 200:
            c["heap"]["component"] -= there.pop(next(iter(there)))
    return 0


def store_of(n, size=4000):
    def f(c, a):
        name = f"store {n} {size}"
        c["there"][name] = c["there"].get(name, 0) + 1
        return leaves(size * (c["there"][name] <= n))[1](c, a)
    return [], f


def quiet(line):
    pass


def sweep(calls, known=None, states=(), sharing=None, seconds=600, toy=Toy, **how):
    e = toy(calls)
    found = json.loads(json.dumps(heap_search.Sweep(e, "c", states, sharing, known, seconds, quiet).search(**how)))
    told = heap_search.report(found, "bytes", "byte")
    if any("DOESN'T COME OUT" in line or "can't be told" in line for line in told):
        raise AssertionError("\n".join(told))
    return e, found


def names(rows):
    return [d["call"] for d in rows]


def bytes_of(rows):
    return {d["call"]: d["heap"] for d in rows}


def ended(found, kind="programs"):
    return {state: sum(x[0] for x in l.values()) for state, l in found["ends"].get(kind, {}).items()}


def option(n):
    return {"name": "way", "kind": "choice", "options": [*"abcdef"][:n], "lo": 0, "hi": n - 1}


def state(*steps, n=7):
    return {"what": "state", "n": n, "program": {"steps": [{"c": c, "a": {}} for c in steps]}, "spent": 5}


class SweepTest(unittest.TestCase):
    def test_a_cheap_call_that_keeps_much_is_found_by_its_own_name(self):
        _, found = sweep({"Keep": leaves(65544), "Look": leaves(0), "High": leaves(0, high=5e6)})
        self.assertEqual((names(found["stays"]), names(found["peaks"]), found["outside"]), (["Keep"], ["High"], []))
        keep, high = found["stays"][0], found["peaks"][0]
        self.assertEqual((keep["heap"], keep["sent"], keep["rate"], keep["word"]), (65544, 100, 655.4, "grows"))
        self.assertEqual((high["heap"], high["sent"], high["rate"], high["confirmed"]), (5e6, 100, 50000, False))
        self.assertEqual((found["left"], found["waiting"], found["never"]), (0, [0, 0], []))

    def test_a_call_whose_store_gets_full_does_not_explain_a_pair_that_forgets_as_much(self):
        def remove(c, a):
            return 0 if c["there"].pop(a["thing"], 0) else None
        _, found = sweep({"Add": ([THING], add), "Remove": ([THING], remove)})
        self.assertEqual(names(found["stays"]), ["Add, Remove"])
        self.assertEqual((found["stays"][0]["heap"], found["stays"][0]["word"]), (500, "grows"))

    def test_forms_that_leave_alike_at_first_all_get_a_look(self):
        def remove(c, a):
            if a["way"] == 4:
                c["there"].pop(a["thing"], 0)
            return 0

        def store(c, a):
            k = c["there"][a["way"]] = c["there"].get(a["way"], 0) + 1
            return leaves(1000 * (a["way"] == 1 or k <= 200))[1](c, a)

        def hold(c, a):
            return leaves(3000 * (a["way"] == 1), 3000 * (a["way"] == 0))[1](c, a)
        _, found = sweep({"Add": ([THING], add), "Remove": ([THING, option(6)], remove)})
        self.assertEqual(bytes_of(found["stays"]), {"Add, Remove": 500})
        _, found = sweep({"Store": ([option(2)], store), "Hold": ([option(2)], hold)})
        self.assertEqual((bytes_of(found["stays"]), bytes_of(found["outside"])), ({"Hold": 3000, "Store": 1000}, {"Hold": 3000}))

    def test_what_leaves_clearly_different_has_a_line_of_its_own_and_the_rest_is_named(self):
        def keep(c, a):
            return leaves([1000, 2000, 50000][a["way"]])[1](c, a)
        _, found = sweep({"Keep": ([option(3)], keep)})
        self.assertEqual([d["heap"] for d in found["stays"]], [50000, 2000])
        self.assertIn(1000, [size for _, size, _ in found["stays"][1]["forms"]])
        self.assertIn("Keep 1,000 in the first 60 rounds (not looked at)", "\n".join(heap_search.report(found, "bytes", "byte")))

    def test_the_largest_form_that_was_looked_at_heads_the_line(self):
        s = heap_search.Sweep(Toy({"Keep": leaves(0)}), "c", log=quiet)
        for n, (size, calls) in enumerate(((480, 1), (960, 1), (30, 32)), 1):
            way = heap_search.Way(["Keep"], f"form {n}", 0, [], [{"c": "Keep", "a": {}}], [["Keep", "{}"]], calls)
            g = {"id": n, "names": ["Keep"], "ways": [way], "bytes": size, "sent": 100, "ins": 1, "rise": size * calls, "list": "stays", "who": "component", "case": str(n)}
            s.groups[n] = g
            s.told(s.place_of(g), {**s.row(g), "heap": size * calls, "rounds": 3000, "word": "grows", "on": True})
        heads = [(d["how"], d["heap"], d.get("forms")) for d in s.lines["stays"]]
        self.assertEqual(heads, [("form 2", 960, [["form 1", 480, True], ["form 3", 960, True]])])

    def test_pairs_that_leave_no_more_than_their_calls_are_one_line(self):
        for list_, how in (("stays", leaves(500)), ("outside", leaves(0, 500))):
            _, found = sweep({"Keep": how, "Look": leaves(0), "See": leaves(0)})
            self.assertEqual((names(found[list_]), len(found[list_][0]["also"])), (["Keep"], 5))
            self.assertEqual(names(found["outside" if list_ == "stays" else "stays"]), [])

    def test_what_a_pair_leaves_beyond_its_calls_has_a_number(self):
        def hook(size):
            def f(c, a):
                return leaves(size * c["there"].pop("big", 0))[1](c, a)
            return [], f

        def big(size):
            def f(c, a):
                c["there"]["big"] = 1
                return leaves(size)[1](c, a)
            return [], f
        _, found = sweep({"Big": big(5 * 10**6), "Side": hook(45000)})
        pair = next(d for d in found["stays"] if d["call"] == "Big, Side")
        self.assertEqual((pair["heap"], pair["beyond"], pair["alone"]), (5045000, 45000, {"Big": 5000000, "Side": 0}))
        _, found = sweep({"Fill": ([option(2)], lambda c, a: leaves(8000)[1](c, a) if a["way"] else big(1000)[1](c, a)), "Hook": hook(5000)})
        self.assertIn(("Fill, Hook", 6000), [(d["call"], d["heap"]) for d in found["stays"]])

    def test_what_is_left_after_giving_back_is_a_line_of_its_own(self):
        for left in (200, 60000):
            def close(c, a):
                if c["there"].pop("open", 0):
                    c["heap"]["component"] -= 100000 - left
                    return 0

            def begin(c, a):
                c["there"]["open"] = 1
                c["heap"]["component"] += 100000
                return 0
            _, found = sweep({"Open": ([], begin), "Close": ([], close)})
            self.assertEqual({k: v for k, v in bytes_of(found["stays"]).items() if k != "Close, Open"}, {"Open": 100000, "Open, Close": left})

    def test_a_pair_with_jumps_is_told_under_the_call_that_leaves_as_much(self):
        def cache(c, a):
            c["there"]["cache"] = c["there"].get("cache", 0) + 1
            c["heap"]["component"] += 1000 if c["there"]["cache"] % 300 else -299000
            return 0

        def keep(c, a):
            n = c["there"]["n"] = c["there"].get("n", 0) + 1
            c["heap"]["component"] += 160 * n if n & (n - 1) == 0 else 0
            return 0
        _, found = sweep({"Cache": ([], cache), "Keep": ([], keep)})
        self.assertEqual({*names(found["stays"])} & {"Cache", "Keep"}, {"Keep"})

    def test_leaks_that_fill_the_memory_or_come_now_and_then_are_found(self):
        def now_and_then(size, every):
            def f(c, a):
                k = c["there"][size] = c["there"].get(size, 0) + 1
                return leaves(size * (k % every == 0))[1](c, a)
            return [], f
        _, found = sweep({"Much": leaves(4 * 10**7), "Second": now_and_then(5 * 10**7, 2), "Third": now_and_then(45 * 10**6, 3), "Hold": leaves(0, 3 * 10**7), "Little": leaves(300), "Look": leaves(0)})
        self.assertEqual({k: v for k, v in bytes_of(found["stays"]).items() if "," not in k}, {"Much": 4 * 10**7, "Second": 25 * 10**6, "Third": 15 * 10**6, "Little": 300})
        self.assertEqual({d["word"] for d in found["stays"] if d["call"] in ("Much", "Second", "Third")}, {"grows so far"})
        self.assertEqual(bytes_of(found["outside"]), {"Hold": 3 * 10**7})
        _, found = sweep({"More": leaves(10**12), "Look": leaves(0)})
        self.assertEqual([(d["call"], d["word"], d["at_least"]) for d in found["stays"]], [("More", "large", True)])
        self.assertIn("More                         leaves at least", "\n".join(heap_search.report(found, "bytes", "byte")))

    def test_a_large_pair_is_compared_over_the_same_rounds(self):
        def shelf(c, a):
            k = c["there"]["shelf"] = c["there"].get("shelf", 0) + 1
            return leaves(10**7 * (k <= 10))[1](c, a)
        for room in (1.5e8, 3e8, 1e9):
            with unittest.mock.patch.object(heap_search, "LOOK_HEAP", room):
                _, found = sweep({"Ten": leaves(10**7), "Shelf": ([], shelf)})
            self.assertEqual({k: v for k, v in bytes_of(found["stays"]).items() if k != "Shelf"}, {"Ten": 10**7}, room)

    def test_rounds_that_send_nothing_have_a_list_of_their_own(self):
        class Silent(Toy):
            def step(self, c, s, at, r, out):
                super().step(c, s, at, r, out)
                out["sent"] = 0
        _, found = sweep({"Tick": leaves(4 * 10**7), "Keep": leaves(700)}, toy=Silent)
        self.assertEqual((found["stays"], {k: v for k, v in bytes_of(found["free"]).items() if "," not in k}), ([], {"Tick": 4 * 10**7, "Keep": 700}))

    def test_a_call_that_ends_the_process_is_named_and_hides_no_other(self):
        def crash(c, a):
            raise RuntimeError
        e, found = sweep({"Crash": ([], crash), "Leak": leaves(5000)})
        self.assertEqual((bytes_of(found["stays"]), found["never"]), ({"Leak": 5000}, ["Crash"]))
        self.assertIn("Crash", found["ends"]["programs"]["no answer: the process ended"])
        self.assertTrue(heap_search.Sweep(Toy({"Look": leaves(0)}), "c", log=quiet).has_fields())

    def test_calls_that_nobody_outside_can_bring_about_are_left_out(self):
        class Kept(Toy):
            def __init__(self, calls):
                super().__init__(calls)
                self.schema.outside = {"Tell"}
        e, found = sweep({"Keep": leaves(700), "Tell": leaves(900)}, toy=Kept)
        self.assertEqual((names(found["stays"]), found["turns"]["pairs"], any("Tell" in x for x in e.asked)), (["Keep"], [1, 1], False))
        self.assertIn("1 calls that nobody outside can bring about are left out", heap_search.report(found, "bytes", "byte"))

    def test_objects_that_stay_by_themselves_are_told_apart(self):
        def make(c, a):
            c["heap"]["outside"] += 400
            return 0

        class Makes(Toy):
            def __init__(self, calls):
                super().__init__(calls)
                self.schema.build, self.schema.owned = ["Make"], {"thing"}
        _, found = sweep({"Make": ([THING], make), "Use": ([THING], lambda c, a: 0), "Keep": ([THING], leaves(0, 9000)[1])}, toy=Makes)
        self.assertEqual({d["call"]: (d["heap"], d.get("objects")) for d in found["outside"]}, {"Use": (400, 400), "Keep": (9000, None)})
        self.assertIn("says nothing about the component: Use 400 bytes", "\n".join(heap_search.report(found, "bytes", "byte")))

    def test_what_a_state_had_is_no_growth_when_it_is_made_anew(self):
        def fill(c, a):
            c["there"]["piece"] = 90000
            c["heap"]["component"] += 90000
            return 0

        def renew(c, a):
            return c["there"].get("piece")

        def keep(c, a):
            if "piece" in c["there"]:
                c["heap"]["component"] += 900
                return 0
        for marks in (True, False):
            _, found = sweep({"Fill": ([], fill), "Renew": ([], renew), "Keep": ([], keep)}, states=[state("Fill")], toy=lambda calls: Toy(calls, marks))
            self.assertEqual(({d["call"]: d["heap"] for d in found["stays"] if "," not in d["call"]}, found["outside"], found["left"]), ({"Fill": 90000, "Keep": 900}, [], 0))

    def test_what_grows_behind_a_setting_and_without_it_are_lines_of_their_own(self):
        def choose(c, a):
            c["there"]["set"] = 1
            return 0

        class Chosen(Toy):
            def __init__(self, calls):
                super().__init__(calls)
                self.schema.outside = self.schema.settings = {"Choose"}
        for plain, behind in ((900, 5000), (5000, 900)):
            def keep(c, a):
                c["heap"]["component"] += behind if "set" in c["there"] else plain
                return (4 if "set" in c["there"] else 8) * 1e6 * plain / 900
            _, found = sweep({"Choose": ([], choose), "Keep": ([], keep)}, states=[state("Choose")], toy=Chosen)
            self.assertEqual({(d["call"], d["behind"]): d["heap"] for d in found["stays"]}, {("Keep", 0): plain, ("Keep", 7): behind})
            self.assertEqual({(d["call"], d["behind"]) for d in found["peaks"]}, {("Keep", 0), ("Keep", 7)})

    def test_what_is_not_decided_hides_nothing_that_grows(self):
        def jump(c, a):
            k = c["there"][a["way"]] = c["there"].get(a["way"], 0) + 1
            c["heap"]["component"] += 10**7 * (k == 5) if a["way"] else 200
            return 0
        _, found = sweep({"Add": ([option(2)], jump)})
        self.assertEqual({d["word"]: d["heap_jump"] or d["heap"] for d in found["stays"] if d["call"] == "Add" and d["word"] in ("grows", "open")}, {"grows": 200, "open": 10**7})

    def test_the_peak_is_the_smaller_one_of_the_same_execution(self):
        call = {"top_peak": 50, "top_step": 1, "top_at": 0, "top_own": 20, "own_peak": 90, "own_step": 2, "own_at": 0, "own_ins": 7}
        steps = [{"calls": 1, "peak": 5}, {"calls": 1, "peak": 50}, {"calls": 1, "peak": 40}]
        peak = lambda c, s=steps: [heap_search.peak_of({"calls": {"Add": c}, "steps": s}, "Add")[k] for k in ("heap", "step", "confirmed")]
        self.assertEqual(peak(call), [40, 2, True])
        self.assertEqual(peak(call, [*steps[:2], {"calls": 3, "peak": 95}]), [50, 2, True])
        self.assertEqual(peak({**call, "own_step": 1}), [50, 1, True])
        self.assertEqual(peak({k: v for k, v in call.items() if "own" not in k}), [50, 1, False])

    def test_the_component_s_own_peak_isn_t_hidden_by_higher_ones_of_the_adapter(self):
        sizes = [9 * 10**7, 7 * 10**7, 6 * 10**7]

        class Peaks(Toy):
            def ran(self, c, p):
                a = super().ran(c, p)
                for call in a["calls"].values():
                    if "top_peak" in call:
                        own = call["top_peak"] if call["top_peak"] == sizes[2] else 0
                        call.update(top_own=own, own_peak=own, own_step=call["top_step"], own_at=call["top_at"], own_ins=50)
                return a
        _, found = sweep({"Peaks": ([option(3)], lambda c, a: sizes[a["way"]])}, toy=Peaks)
        self.assertEqual([(d["call"], d["heap"], d["confirmed"]) for d in found["peaks"]], [("Peaks", sizes[2], True)])
        self.assertGreater(ended(found, "peaks")["mostly the adapter's or below the bar by who made it"], 0)

    def test_a_later_job_asks_nothing_twice_and_ends_what_the_first_one_left(self):
        calls, states = {"Keep": leaves(700), "Look": leaves(0)}, [state("Look")]
        with tempfile.TemporaryDirectory() as folder:
            file, known = Path(folder) / "heap" / "c.jsonl", {}
            self.assertTrue(heap_search.due({}, False, [7], False))
            e, first = sweep(calls, states=states, first=True)
            self.assertEqual((names(first["stays"]), first["turns"]["pairs"], all(json.loads(x)[1] == [] for x in e.asked)), (["Keep"], [4, 4], True))
            heap_search.write(file, "k", first)
            known, same = heap_search.read(file, "k")
            self.assertTrue(same and heap_search.due(known, same, [7], False) and not heap_search.own_part_done(known, same))
            again, whole = sweep(calls, {**known, **known["lines"]}, states)
            self.assertEqual((whole["left"], whole["waiting"], [x for x in again.asked if x in e.asked and '"worker"' in x]), (0, [0, 0], []))
            heap_search.write(file, "k", whole)
            known, same = heap_search.read(file, "k")
            self.assertFalse(heap_search.due(known, same, [7], False))
            self.assertTrue(heap_search.due(known, same, [7, 8], False) and heap_search.own_part_done(known, same))
            third, found = sweep(calls, {**known, **known["lines"]}, states)
            self.assertEqual((third.asked, found["stays"]), ([], whole["stays"]))
            self.assertFalse(heap_search.read(file, "another")[1])

    def test_what_waits_behind_a_state_that_is_gone_is_told(self):
        calls = {"Keep": leaves(700)}
        _, first = sweep(calls, states=[state("Keep")], first=True)
        way = ["Keep"], "", 7, [], [{"c": "Keep", "a": {}}], [["Keep", "{}"]], 1, 0
        first["counts"].update(programs=first["counts"]["programs"] + 1, rising=first["counts"]["rising"] + 1)
        book = heap_search.Book()
        first["groups"] = [{"id": 99, "names": ["Keep"], "who": "component", "bytes": 700, "sent": 100, "ways": [book.write(heap_search.Way(*way))], "from": 7, "size": 1, "standing": [[], False], "list": "stays", "state": "new"}]
        first["book"] = book.entries
        _, found = sweep(calls, first)
        self.assertEqual(ended(found)["behind a state that is gone"], 1)

    def test_programs_are_made_one_at_a_time_and_the_clock_is_looked_at(self):
        many = [{"name": f"n{i}", "kind": "int", "of": "", "lo": 0, "hi": 10**6} for i in range(8)]
        calls = {f"C{i}": ([THING, *many], lambda c, a: 0) for i in range(30)}
        seconds, begun, look, through = 3, time.time(), heap_search.Sweep.first_look, []

        def counted(*a):
            through.append(look(*a))
            return through[-1]
        with unittest.mock.patch.object(heap_search.Sweep, "first_look", counted):
            e, found = sweep(calls, seconds=seconds)
        self.assertLess(time.time() - begun, 3 * seconds)
        self.assertGreater(found["left"], 0)
        again, _ = sweep(calls, found, seconds=seconds)
        self.assertGreater(len(again.asked), 0)
        self.assertLessEqual(len({*again.asked} & {*e.asked}), heap_search.WAYS_PER_LOT * through.count(False))

    def test_the_sum_comes_out_over_many_short_jobs(self):
        calls, found, asked = {"Add": ([THING, option(3)], add), "Keep": leaves(700), "Much": leaves(4 * 10**7), "Look": leaves(0)}, None, 0
        for turn in range(60):
            e, found = sweep(calls, found, seconds=0.25 + turn / 20)
            asked += sum(json.loads(x)[0] == "worker" for x in e.asked)
            if not (found["left"] or any(found["waiting"])):
                break
        self.assertEqual((found["left"], found["waiting"]), (0, [0, 0]))
        self.assertGreaterEqual(asked, found["counts"]["programs"])
        self.assertEqual({k: v for k, v in bytes_of(found["stays"]).items() if "," not in k}, {"Keep": 700, "Much": 4 * 10**7})

    def test_what_waits_stays_the_same_program_whatever_is_learned_since(self):
        box = {"name": "box", "kind": "id", "of": "box", "lo": 0, "hi": 9999}
        size, count = ({"name": n, "kind": "int", "of": "", "lo": 0, "hi": 10**6} for n in ("size", "count"))
        calls = {"Make": ([box, size], lambda c, a: leaves(0)[1](c, a)), "Add": ([THING, count], add), "Put": ([box], leaves(300)[1]), "C1": leaves(200)}
        states = [state("C1", "C1")]

        class Learned(Toy):
            def __init__(self, known, limits):
                super().__init__(calls)
                raw = copy.deepcopy(self.schema.raw)
                next(c for c in raw["calls"] if c["name"] == "Make")["trigger"] = ["build"]
                raw["limits"] = limits
                self.schema = engine.Schema(raw)
                self.schema.learn(known)
        few, more = [["Add", "count", 77]], [["Add", "count", v] for v in (500, 77, 3)] + [["Make", "size", v] for v in (9, 900)] + [["Add", "count", 1234]]
        program = lambda w: text([w.names, w.state, w.life, w.size, w.labels, w.before, w.tail])

        def turned(*a, real=heap_search.pairs.forms, **k):
            return real(*a, **k)[::-1]

        def job(known, learned, limits, cut=None, forms=heap_search.pairs.forms):
            made, e, s = {}, Learned(learned, limits), None
            looks = iter(range(10**9))
            look = heap_search.Sweep.first_look

            def first_look(self, *a):
                return cut is None or next(looks) < cut and look(self, *a) if cut is not None else look(self, *a)
            with unittest.mock.patch.object(heap_search.Sweep, "jobs_now", lambda self: []), unittest.mock.patch.object(heap_search.Sweep, "first_look", first_look), unittest.mock.patch.object(heap_search.pairs, "forms", forms):
                s = heap_search.Sweep(e, "c", states, None, known, log=quiet)
                before = {n: [program(w if isinstance(w, heap_search.Way) else s.book.read(w)) for w in g["ways"]] for n, g in s.groups.items()}
                found = json.loads(json.dumps(s.search()))
                made = {n: [program(w if isinstance(w, heap_search.Way) else s.book.read(w)) for w in g["ways"]] for n, g in s.groups.items()}
            return found, before, made, [x for x in e.asked if x.startswith('["worker"')]
        text = heap_search.text
        for forms in (heap_search.pairs.forms, turned):
            first, _, waiting, asked = job(None, few, {}, cut=9)
            self.assertGreater(len(first["groups"]), 20)
            self.assertGreater(first["left"], 0)
            second, before, _, again = job(first, more, {"most": 4321}, forms=forms)
            self.assertEqual(before, waiting)
            self.assertFalse({*asked} & {*again})
            _, _, _, whole = job(None, more, {"most": 4321}, forms=forms)
            self.assertLessEqual({*whole}, {*asked} | {*again})
            self.assertEqual(len(again), len({*again}))
            third, _, _, nothing = job(second, more, {"most": 4321}, forms=forms)
            self.assertEqual((second["left"], third["left"], nothing), (0, 0, []))
            _, _, _, new = job(third, [*more, ["Add", "count", 4444]], {"most": 4321}, forms=forms)
            self.assertTrue(new)
            self.assertTrue(all("4444" in x for x in new))

    def test_a_second_job_ends_from_the_file_what_the_first_one_left(self):
        def turn(c, a):
            k = c["there"]["turn"] = c["there"].get("turn", 0) + 1
            return leaves(700 * (k > 100), 20000 * (k <= 100))[1](c, a)
        calls = {"Much": leaves(4 * 10**7), "Hand": leaves(0, 4 * 10**7), "Turn": ([], turn), "Keep": leaves(700)}
        states = [state("Keep", "Keep")]
        _, whole = sweep(calls, states=states)
        with unittest.mock.patch.object(heap_search.Sweep, "jobs_now", lambda self: []):
            _, first = sweep(calls, states=states)
        alone = {(g["names"][0], g["few"]) for g in first["groups"] if len(g["names"]) == 1}
        self.assertLessEqual({("Much", True), ("Hand", True), ("Turn", False)}, alone)
        self.assertEqual(first["left"], 0)
        with tempfile.TemporaryDirectory() as folder:
            heap_search.write(Path(folder) / "c.jsonl", "k", first)
            known, _ = heap_search.read(Path(folder) / "c.jsonl", "k")
            brief, _ = heap_search.read(Path(folder) / "c.jsonl", "k", False)
            self.assertTrue((Path(folder) / "c.jsonl").read_text().splitlines()[-1].startswith('{"what":"waiting"'))
        self.assertEqual(known["groups"], first["groups"])
        self.assertEqual((known["cases"], known["looked"]), (first["cases"], first["looked"]))
        self.assertEqual((brief["counts"], "groups" in brief), (first["counts"], False))
        e, second = sweep(calls, known, states=states, toy=Apart)
        looked = {(", ".join(names), who): n for names, who, _ in [json.loads(x) for x in second["looked"]] for n in [second["looked"][heap_search.text([names, who, _])]]}
        self.assertTrue(looked["Much", "component"] and looked["Hand", "outside"] and looked["Turn", "outside"] and looked["Turn", "component"], looked)
        self.assertFalse([x for x in e.asked if x.startswith('["worker"')])
        self.assertEqual(second["waiting"], [0, 0])
        singles = lambda found: {k: {d["call"]: d["heap"] for d in found[k] if "," not in d["call"]} for k in heap_search.LISTS}
        self.assertEqual(singles(second), singles(whole))
        self.assertEqual((singles(second)["stays"], singles(second)["outside"]), ({"Much": 4 * 10**7, "Keep": 700, "Turn": 700}, {"Hand": 4 * 10**7}))

    def test_a_call_that_comes_too_soon_gets_its_wait_and_one_that_never_runs_is_named(self):
        def waits(c, a):
            if c["pass"] < 60:
                raise TooSoon
            return leaves(700)[1](c, a)

        def never(c, a):
            raise TooSoon
        _, found = sweep({"Late": ([], waits), "Never": ([], never), "Look": leaves(0)})
        late = next(d for d in found["stays"] if d["call"] == "Late")
        self.assertEqual((late["heap"], late["pass_s"], late["program"]["loop"]["pass"]), (700, 60, 60))
        self.assertEqual((found["unheard"], found["turns"]["calls"]), (["Never"], [2, 3]))
        self.assertIn("no answer: a call that isn't made in the state it meets, also not after a wait", found["ends"]["programs"])
        self.assertNotIn(heap_search.DEAR, found["ends"]["programs"])

    def test_a_call_that_is_only_valid_after_a_wait_is_searched_and_others_are_asked_no_more(self):
        def after_a_wait(size, rounds=10**9):
            def f(c, a):
                there = c["there"]
                there["round"] = there.get("round", -1) + 1
                return leaves(size * (there["round"] <= rounds))[1](c, a) if c["pass"] >= 60 and there["round"] else None
            return [], f

        calls = {"Late": after_a_wait(700), "Idle": after_a_wait(0), "Full": after_a_wait(700, 90), "Never": ([], lambda c, a: None), "Keep": leaves(300), "Look": leaves(0)}
        e, found = sweep(calls)
        late = next(d for d in found["stays"] if d["call"] == "Late")
        self.assertEqual((late["heap"], late["pass_s"], late["program"]["loop"]["pass"]), (700, 60, 60))
        self.assertEqual({d["call"] for d in found["stays"] if "," not in d["call"]}, {"Late", "Keep"})
        self.assertEqual((found["never"], found["unheard"], found["turns"]["calls"]), (["Never"], ["Never"], [5, 6]))
        self.assertFalse([state for state in found["ends"]["programs"] if "isn't made" in state])
        waited = [steps for exe, _, steps, loop in map(json.loads, e.asked) if exe == "worker" and loop["pass"]]
        self.assertTrue(waited)
        for steps in waited:
            self.assertFalse(engine.names(steps[-1]) <= {"Keep", "Look"}, steps)

    def test_what_the_memory_ends_is_never_said_to_end(self):
        for size, every in ((6 * 10**7, 4), (6 * 10**7, 11), (9 * 10**7, 3)):
            def now_and_then(c, a):
                k = c["there"]["k"] = c["there"].get("k", 0) + 1
                return leaves(size * (k % every == 0))[1](c, a)
            for room in (1e8, 3e8, 1e9):
                with unittest.mock.patch.object(heap_search, "LOOK_HEAP", room):
                    _, found = sweep({"Keep": ([], now_and_then)})
                self.assertIn("Keep", names(found["stays"]), (size, every, room))
                if max(d["rounds"] for d in found["stays"]) >= heap_search.LEAST_ROUNDS:
                    self.assertEqual(found["unheard"], [], (size, every, room))
                self.assertFalse([state for state in found["ends"]["programs"] if state.startswith("ends") or "instructions" in state], (size, every, room))

    def test_a_pair_that_leaves_less_than_both_is_not_said_to_leave_no_more(self):
        def ping(c, a):
            c["there"]["ping"] = 1
            return leaves(30000)[1](c, a)

        def log(c, a):
            return leaves(20000 - 5000 * c["there"].pop("ping", 0))[1](c, a)
        _, found = sweep({"Ping": ([], ping), "Log": ([], log)})
        self.assertIn("Ping, Log", found["ends"]["programs"]["less than both its calls leave alone together"])
        self.assertTrue(any("less than both together, by 5,000 at most" in line for line in heap_search.report(found, "bytes", "byte")))

    def test_a_store_that_fills_is_one_line_and_hides_no_leak_beside_it(self):
        def store(c, a):
            k = c["there"]["k"] = c["there"].get("k", 0) + 1
            return leaves(1000 * (k <= 2500))[1](c, a)
        _, found = sweep({"Store": ([], store), "Look": leaves(0), "See": leaves(0), "Leak": leaves(400)})
        self.assertEqual({d["call"] for d in found["stays"] if d["word"].startswith("grows")} & {"Leak", "Store"}, {"Leak"})
        self.assertLessEqual(len(found["stays"]), 3)

        def hook(c, a):
            return leaves(300 * ("k" in c["there"]))[1](c, a)
        _, found = sweep({"Store": ([], store), "Hook": ([], hook)})
        self.assertIn(("Store, Hook", 300), [(d["call"], d["heap"]) for d in found["stays"] if d["word"].startswith("grows")])

    def test_few_rounds_show_growth_but_no_end_and_no_period(self):
        said = lambda values, filled=False: heap_search.in_few_rounds(values, filled)
        self.assertEqual([said([5000 * r for r in range(n)])[0] for n in (1, 2, 3, 5, 9)], ["unknown", "open", "grows", "grows", "grows"])
        self.assertEqual([said([7] * n)[0] for n in (1, 2, 5, 7, 8, 9)], ["unknown"] * 4 + ["ends"] * 2)
        self.assertEqual(said([0] * 6 + [9000] * 3), ("open", 9000 / 4))
        self.assertEqual(said([0] * 8 + [9000]), ("open", 9000 / 4))
        self.assertEqual((said([5000 * min(r, 4) for r in range(26)] + [20064])[0], said([0, 50000] + [90000 + 200 * r for r in range(9)])), ("ends", ("grows", 200)))
        self.assertEqual((said([0, 9000, 9000, 9000, 9000, 9000, 9000, 9000, 9000])[0], said([0, 9000, 9000, 9000])[0]), ("ends", "open"))
        self.assertEqual([said([0, 0, 9, 9, 9, 9, 9, 9, 9, 9], filled)[0] for filled in (False, True)], ["ends", "unknown"])

    def test_a_look_whose_rounds_all_fitted_is_judged_like_any_other(self):
        s = heap_search.Sweep(Toy({"A": leaves(0)}), "c", log=quiet)
        s.time_for_looks = 100
        n = heap_search.LATER_ROUNDS
        full = [50000 * min(r, 93) + 64 * (r > 290) for r in range(n)]
        for values, cut, state in ((full, False, "ends"), ([700 * r for r in range(n)], False, "on"), (full[:50], True, "told in a line of its own")):
            way = heap_search.Way(["A"], "A", 0, [], [{"c": "A", "a": {}}], [["A", "{}"]])
            s.enter({"names": ["A"], "ways": [way], "bytes": 50000, "sent": 100, "ins": 50, "rise": 50000, "who": "component", "few": True, "sure": False})
            g, m = next(iter(s.groups.values())), len(values)
            x = {"n": m, "full": cut, "component": values, "outside": [0] * m, "returned": [0] * m, "loop": {"made": {"component": values, "outside": [0] * m, "returned": [0] * m}, "sent": [100] * m}}
            with unittest.mock.patch.object(s, "measured", lambda ways, most=None: [x]):
                s.answered(("few", g), s.few(g), False)
            if state == "on":
                self.assertEqual((g["state"], g["few"], g["seen"]), ("on", False, n))
                s.ended(g, n)
            else:
                self.assertIn(state, s.ends["programs"])
        self.assertEqual([d["word"] for d in s.lines["stays"]], ["grows so far"])

    def test_programs_so_dear_that_2_5_or_9_rounds_fit_have_both_parts_and_no_end(self):
        class Dear(Toy):
            fit = 9

            def one(self, c, p):
                l = p.get("loop")
                if not l or l["rounds"] <= self.fit:
                    return super().one(c, p)
                a = super().one(c, {**p, "loop": {**l, "rounds": self.fit + 1}})
                return {**a, "stopped": True}

        def period(c, a):
            k = c["there"]["k"] = c["there"].get("k", 0) + 1
            return leaves(50000 * (k % 7 == 0))[1](c, a)
        for fit in (2, 5, 9):
            toy = type("Dear", (Dear,), {"fit": fit})
            _, found = sweep({"Both": leaves(7000, 11000), "Hand": leaves(0, 13000)}, toy=toy, first=True)
            states = found["ends"]["programs"]
            self.assertFalse([x for s, l in states.items() if s.startswith("ends") for x in l], fit)
            self.assertEqual(({d["call"]: d["heap"] for d in found["stays"] if "," not in d["call"]}, {d["call"]: d["heap"] for d in found["outside"] if "," not in d["call"]}), ({"Both": 7000}, {"Both": 11000, "Hand": 13000}), fit)
            self.assertEqual({d["word"] for k in ("stays", "outside") for d in found[k]} <= {"large", "grows so far"}, True)
            pairs = {n: l["Both, Hand" + side] for side in ("", " (outside)") for n, l in states.items() if "Both, Hand" + side in l}
            self.assertEqual(sum(x[0] for x in pairs.values()) > 0 and any("Both, Hand (outside)" in l for l in states.values()) and any("Both, Hand" in l for l in states.values()), True, (fit, pairs))
            self.assertFalse([x for l in states.values() for x in l if "known" in x], fit)
            _, found = sweep({"Seven": ([], period)}, toy=toy, first=True)
            self.assertFalse([s for s in found["ends"]["programs"] if s.startswith("ends")], fit)
        with unittest.mock.patch.object(heap_search.Sweep, "jobs_now", lambda self: []):
            _, found = sweep({"Both": leaves(7000, 11000)}, toy=type("Dear", (Dear,), {"fit": 5}), first=True)
        self.assertIn("Both (by whom isn't known)", "\n".join(heap_search.report(found, "bytes", "byte")))

    def test_of_forms_that_share_a_state_only_the_one_that_was_asked_has_a_maker(self):
        for known, said in ((False, {"A, B (outside)": [1, 400], "A, B (by whom isn't known)": [2, 900]}), (True, {"A, B (outside)": [3, 400]})):
            for state in ("explained by its calls alone", "behind a state that is gone"):
                s = heap_search.Sweep(Toy({"A": leaves(0), "B": leaves(0)}), "c", log=quiet)
                ways = [heap_search.Way(["A", "B"], str(n), 0, [], [{"c": "A", "a": {}}, {"c": "B", "a": {"n": n}}], [["A", "{}"], ["B", "{}"]]) for n in range(3)]
                s.enter({"names": ["A", "B"], "ways": ways, "bytes": 900, "sent": 100, "ins": 1, "rise": 900, "who": "outside", "few": True, "sure": False, **({"maker": "asked at first"} if known else {})})
                g = next(iter(s.groups.values()))
                s.made_by(g, "outside")
                if state.startswith("explained"):
                    g |= {"state": "behind", "by": [], "told": ["A"], "more": 0, "less": 0, "measured": 400}
                    s.settle()
                else:
                    s.final(state, g, 3, 400)
                self.assertEqual({n: x[:2] for n, x in s.ends["programs"][state].items()}, said)

    def test_what_the_time_ended_has_no_invented_bytes(self):
        s = heap_search.Sweep(Toy({"Keep": leaves(0)}), "c", log=quiet)
        g = s.place_of({"names": ["Keep"], "ways": [heap_search.Way(["Keep"], "Keep", 0, [], [{"c": "Keep", "a": {}}], [["Keep", "{}"]])], "who": "component", "sure": False, "sent": 100, "ins": 50, "rounds": 0})
        s.time_for_looks = 100
        for full, made, n in ((False, 5000, 1), (True, 9 * 10**8, 1), (False, 5000, 2)):
            x = {"n": n, "full": full, "component": [made] * n, "outside": [0] * n, "loop": {"sent": [100] * n}}
            with unittest.mock.patch.object(s, "measured", lambda ways, most=None: [x]):
                r = s.few(g)
            self.assertEqual((bool(r.get("why")), bool(r.get("large"))), (not full, full), (full, n))

    def test_what_is_made_outside_has_a_line_and_an_end_of_its_own(self):
        def both(c, a):
            k = c["there"]["both"] = c["there"].get("both", 0) + 1
            return leaves(4000 * (k <= 200), 20000)[1](c, a)

        def open_it(c, a):
            k = c["there"]["open"] = c["there"].get("open", 0) + 1
            c["there"]["opened"] = 1
            return leaves(4000 * (k <= 200))[1](c, a)

        def handed(own):
            return lambda c, a: leaves(own * c["there"].get("opened", 0), 20000 * c["there"].pop("opened", 0))[1](c, a)

        def turn(c, a):
            k = c["there"]["turn"] = c["there"].get("turn", 0) + 1
            return leaves(700 * (k > 100), 20000 * (k <= 100))[1](c, a)
        _, found = sweep({"Both": ([], both), "Open": ([], open_it), "Pass": ([], handed(0)), "Fill": store_of(200)})
        outside = bytes_of(found["outside"])
        self.assertEqual({n: outside.get(n) for n in ("Both", "Open, Pass", "Fill")}, {"Both": 20000, "Open, Pass": 20000, "Fill": None})
        self.assertEqual([d["call"] for d in found["stays"]], [])

        def drip(c, a):
            c["there"]["opened"] = 1
            return leaves(300)[1](c, a)
        _, found = sweep({"Drip": ([], drip), "Take": ([], handed(0)), "Late": ([], handed(500)), "Turn": ([], turn)})
        own, outside = bytes_of(found["stays"]), bytes_of(found["outside"])
        self.assertEqual((own["Drip"], own["Drip, Late"], own["Turn"]), (300, 800, 700))
        self.assertEqual((outside["Drip, Take"], outside["Drip, Late"], "Turn" in outside), (20000, 20000, False))
        states = found["ends"]["programs"]
        self.assertIn("Drip, Take", states["explained by its calls alone"])
        self.assertNotIn("Drip, Take (outside)", states.get("explained by its calls alone", {}))
        self.assertIn("Turn (outside)", states["ends"])
        self.assertTrue(any("in two parts" in line for line in heap_search.report(found, "bytes", "byte")))

    def test_of_forms_that_leave_as_much_at_first_the_one_that_goes_on_is_told(self):
        mode = {"name": "mode", "kind": "int", "of": "", "lo": 0, "hi": 1000}

        def until(n, size, goes_on, part=0):
            def f(c, a):
                k = c["there"][size] = c["there"].get(size, 0) + 1
                left = size * (k <= n or goes_on(a["mode"]))
                return leaves(*(0, left)[::1 if part else -1])[1](c, a)
            return [mode], f
        used = lambda d: {z["a"]["mode"] for z in d["program"]["steps"] if "c" in z}
        for calls in ({"Add": until(400, 1000, lambda m: m >= 900), "Hand": until(400, 2000, lambda m: m >= 900, 1)}, {"Late": until(400, 1500, lambda m: m == 0), "Fill": until(400, 1200, lambda m: False)}):
            _, found = sweep(calls)
            told = {(k, d["call"]): used(d) for k in ("stays", "outside") for d in found[k] if "," not in d["call"]}
            if "Add" in calls:
                self.assertEqual(sorted(told), [("outside", "Hand"), ("stays", "Add")])
                self.assertGreaterEqual(min(min(x) for x in told.values()), 900)
            else:
                self.assertEqual(told, {("stays", "Late"): {0}})

    def test_one_form_that_ends_says_nothing_of_the_others_and_every_pair_comes_first(self):
        s = heap_search.Sweep(Toy({"A": leaves(0)}), "c", log=quiet)

        def enter(call, how, label, size):
            way = heap_search.Way([call], how, 0, [], [{"c": "A", "a": {"how": how}}], [[call, label]])
            s.enter({"names": [call], "ways": [way], "bytes": size, "sent": 100, "ins": 1, "rise": size, "who": "component", "few": False, "sure": False, **maker})
        maker = {"maker": "asked at first"}
        for how, label in (("1", "x"), ("2", "x"), ("3", "x")):
            enter("A", how, label, 50000)
        enter("A", "4", "y", 49990)
        enter("B", "1", "x", 300)
        line = lambda: [(g["names"][0], self_form(g).how, len(g["ways"])) for g in s.by_turns(s.groups.values())]
        self_form = s.form
        self.assertEqual(line(), [("A", "1", 3), ("B", "1", 1), ("A", "4", 1)])
        s.ended(next(g for g in s.groups.values() if s.form(g).how == "1" and g["names"] == ["A"]), 300)
        self.assertEqual(line(), [("B", "1", 1), ("A", "4", 1), ("A", "2", 2)])
        self.assertEqual({k: v["A"][0] for k, v in s.ends["programs"].items()}, {"ends": 1})
        g = next(g for g in s.groups.values() if s.form(g).how == "2")
        s.told(g, {**s.row(g), "heap": 50000, "rounds": 3000, "word": "grows", "on": True})
        self.assertEqual({k: v["A"][0] for k, v in s.ends["programs"].items()}, {"ends": 1, "told in a line of its own": 1, heap_search.MERGED: 1})
        enter("A", "5", "x", 50000)
        self.assertEqual((s.ends["programs"][heap_search.MERGED]["A"][0], len(s.groups)), (2, 2))
        maker = {}
        for how in "67":
            enter("C", how, "x", 800)
        g = next(g for g in s.groups.values() if g["names"] == ["C"])
        s.made_by(g, "outside")
        s.told(g, {**s.row(g), "heap": 800, "rounds": 3000, "word": "grows", "on": True})
        self.assertNotIn("C", s.ends["programs"][heap_search.MERGED])
        self.assertEqual([(s.title_of(g), len(g["ways"])) for g in s.groups.values() if g["names"] == ["C"]], [("C" + heap_search.UNKNOWN_MAKER, 1)])

    def test_each_part_of_a_program_is_entered_once_and_the_sum_would_notice_a_second_time(self):
        s = heap_search.Sweep(Toy({"A": leaves(0)}), "c", log=quiet)
        way = lambda how: heap_search.Way(["A"], how, 0, [], [{"c": "A", "a": {"how": how}}], [["A", "{}"]])
        item = lambda how, who, sole: {"names": ["A"], "ways": [way(how)], "who": who, "sole": sole, "bytes": {"component": 1000, "outside": 2000}[who], "marked": 0, "sure": True, "few": False, "sent": 100, "ins": 1, "rise": 3000}
        s.counts.update(programs=3, rising=3)
        s.take_items([item("one part", "component", True), item("two parts", "component", False), item("two parts", "outside", False), item("later two", "component", True)])
        own = lambda: next(g for g in s.groups.values() if g["who"] == "component")
        for _ in range(3):
            g = own()
            s.other_part(g, 0 if s.form(g).how == "one part" else 2000)
            s.other_part(g, 0 if s.form(g).how == "one part" else 2000)
            s.ended(g, 300)
        outside = [w.how for g in s.groups.values() for w in g["ways"]]
        self.assertEqual(sorted(outside), ["later two", "two parts"])
        wrong = lambda: [line for line in heap_search.report(json.loads(json.dumps(s.result(False, False))), "bytes", "byte") if "DOESN'T COME OUT" in line]
        self.assertEqual(wrong(), [])
        s.enter({k: v for k, v in item("two parts", "outside", False).items() if k != "sole"})
        self.assertEqual(len(wrong()), 1)

    def test_all_lists_have_the_same_words_and_a_step_in_the_last_round_is_no_growth(self):
        s = heap_search.Sweep(Toy({"A": leaves(0)}), "c", log=quiet)
        flat, n = [5000] * 300, 300
        x = lambda values: {"n": n, "full": False, "loop": {"made": {"component": [0] * n, "outside": values, "returned": [0] * n}, "sent": [100] * n}}
        for values, on, word in (([*flat[1:], 50000], False, "open"), ([50 * 1000 * (r > 100) for r in range(n)], True, "open"), ([700 * r for r in range(n)], True, "grows so far"), (flat, False, "ended")):
            d = heap_search.judged(x(values), "outside", s.s)
            self.assertEqual((d["on"], d["word"], heap_search.growth(x(values), "outside", s.s) > 0), (on, word, on))
        g = s.place_of({"names": ["A"], "ways": [heap_search.Way(["A"], "A", 0, [], [{"c": "A", "a": {}}], [["A", "{}"]])], "who": "outside", "bytes": 700, "sent": 100, "ins": 50, "rise": 700})
        line = heap_search.line_told({**s.row(g), **heap_search.judged(x([700 * r for r in range(n)]), "outside", s.s), "heap": 700, "rate": 7, "rounds": n}, "bytes", "byte")
        self.assertIn("grows so far by 700 bytes a round made outside the measured calls, for 100 bytes, seen for 300 rounds: A", line)

    def test_a_small_leak_behind_a_table_that_gets_full_comes_before_the_rest_of_its_kind(self):
        calls = {n: store_of(150, 50000) for n in ("A", "B")}
        s = heap_search.Sweep(Toy(calls), "c", log=quiet)
        way = lambda a, b: heap_search.Way([a, b], f"{a}, then {b}", 0, [], [{"c": a, "a": {}}, {"c": b, "a": {}}], [[a, "{}"], [b, "{}"]])
        alone = {"names": ["A"], "ways": [heap_search.Way(["A"], "A", 0, [], [{"c": "A", "a": {}}], [["A", "{}"]])], "bytes": 50000, "sent": 100, "ins": 50, "rise": 50000, "who": "component", "few": False, "sure": True, "sole": True}
        s.enter(alone)
        for a, b, more in (("A", "B", 30), ("A", "C", 90)):
            s.enter({**{k: alone[k] for k in ("sent", "ins", "rise", "who", "few", "sure", "sole")}, "names": [a, b], "ways": [way(a, b)], "bytes": 50000 + more})
        self.assertEqual([g["state"] for g in s.groups.values()], ["new", "behind", "behind"])
        s.ended(alone, 300)
        s.settle()
        self.assertEqual([(g["names"][1], g["rank"], g["rounds"]) for g in s.by_turns(s.groups.values())], [("C", 90, 300), ("B", 30, 300)])

    def test_what_needs_many_rounds_is_asked_alone(self):
        s = heap_search.Sweep(Toy({"Keep": leaves(0)}), "c", log=quiet)
        for n, rounds in enumerate((0, 300, 3000, 0, 1200)):
            s.new({"names": [f"C{n}"], "ways": [heap_search.Way([f"C{n}"], "", 0, [], [{"c": "Keep", "a": {}}], [["Keep", "{}"]])], "bytes": 500, "sent": 100, "who": "component", "few": False}, rounds)
        self.assertEqual(sorted([g["rounds"] for g in job[1]] for job in s.jobs_now() if job[0] == "later"), [[0, 300, 0], [1200], [3000]])

    def test_components_with_the_same_calls_share_every_pair(self):
        sharing = {"a": ["A", "B", "C"], "b": ["A", "B", "C"], "c": ["B", "C"]}
        self.assertEqual({heap_search.owner(x, y, sharing) for x, y in itertools.product("ABC", repeat=2)}, {"a", "b", "c"})
        asked = []
        for name in sharing:
            e = Toy({n: leaves(0) for n in sharing[name]})
            heap_search.Sweep(e, name, (), sharing, None, 600, quiet).search()
            asked += [tuple(s["c"] for s in steps) for _, _, steps, loop in map(json.loads, e.asked) if loop and len(steps) == 2 and "c" in steps[1] and loop["from"] == 0]
        self.assertEqual(sorted(asked), sorted(itertools.product("ABC", repeat=2)))


PURE = r"""
#include <worker_main.h>
namespace {
using padloper::i64;
struct Pure final : padloper::Component {
    std::vector<char*> kept;
    static padloper::Schema schema()
    {
        padloper::Schema s; s.component = "pure"; s.sent = "bytes"; s.triggers = {{"client", 0}};
        for (const char* c : {"Bomb", "Echo"}) s.calls.push_back({c, {"client"}, {{"n", "int", "", 1, 8}}});
        return s;
    }
    ~Pure() override { for (char* p : kept) delete[] p; }
    bool exec(int call, const padloper::Values&, padloper::Meter& m, i64& ret) override
    {
        sent = 100; if (kept.capacity() < 1 << 20) kept.reserve(1 << 20);
        m.run([&] { if (!call) { char* p = new char[65536]; asm volatile("" : : "r"(p) : "memory"); kept.push_back(p); } });
        ret = 0; return true;
    }
    void meters(std::vector<i64>& out) override { out = {}; }
    void digest(padloper::u64& e, padloper::u64& s) override { e = s = kept.size(); }
};
}
PADLOPER_MAIN(Pure)
"""
WRAP = "-Wl,--wrap=malloc,--wrap=free,--wrap=calloc,--wrap=realloc"


@unittest.skipUnless(shutil.which("clang++"), "needs a compiler")
class WholePlanTest(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        folder = tempfile.TemporaryDirectory()
        cls.addClassCleanup(folder.cleanup)
        cls.pure = at = Path(folder.name) / "pure"
        at.mkdir()
        (at / "pure.cpp").write_text(PURE)
        for name, *how in (("worker",), ("worker_full", "-DPADLOPER_FULL")):
            subprocess.run(["clang++", "-std=c++20", "-O1", "-w", f"-I{ROOT / 'worker'}", *how, str(at / "pure.cpp"), str(ROOT / "worker" / "cov.cpp"), "-no-pie", WRAP, "-lm", "-o", str(at / name)], check=True)
        (at / "key").write_text("k")
        (at / "schema.json").write_text(subprocess.run([str(at / "worker"), "--schema"], capture_output=True, text=True, check=True).stdout)
        if b'"ok":true' not in subprocess.run([str(at / "worker")], input=b'{"steps":[]}\n', capture_output=True).stdout:
            raise unittest.SkipTest("needs the counters of the processor")

    def run_plan(self, folder, names, search, *more):
        call, kinds, out = rounds.Component.call, [], io.StringIO()

        def instead(self, program, *args, out):
            kinds.append((self.name, program, *(x for x in ("--first", "--others") if x in args)))
            if program == "find":
                search(self)
            return call(self, program, *args, out=out) if program == "heap_search" else [] if program == "loops" else {"forms": []}
        command = ["rounds.py", *(f"{n}={self.pure}" for n in names), "--memory", f"{folder}/memory", "--log", f"{folder}/log.jsonl", "--hours", "0.1", "--jobs", "2", "--processes", "8", *more]
        with unittest.mock.patch.multiple(rounds, SEARCH_PATIENCE_S=-1, USUAL_PATIENCE_S=-1, WATCH_EVERY_S=0.05), unittest.mock.patch.object(rounds.Component, "call", instead), unittest.mock.patch.object(sys, "argv", command), contextlib.redirect_stdout(out):
            rounds.main()
        self.assertIn("nothing is left to do", out.getvalue())
        return kinds

    def found(self, folder, name):
        known, same = heap_search.read(rounds.heap_file(f"{folder}/memory", name), "k")
        return [d["call"] for d in known["lines"]["stays"]] if same else []

    def test_a_component_whose_searches_find_nothing_is_swept_too(self):
        with tempfile.TemporaryDirectory() as folder, unittest.mock.patch.object(rounds, "FIRST_HEAP_SHARE", 0):
            kinds = self.run_plan(folder, ["pure"], lambda c: None)
            self.assertEqual((self.found(folder, "pure"), [k for _, k, *_ in kinds].count("heap_search"), ("pure", "loops") in kinds), (["Bomb"], 1, False))

    def test_every_component_has_a_first_sweep_beside_the_first_searches(self):
        with tempfile.TemporaryDirectory() as folder:
            there = {}

            def long_search(c):
                end = time.time() + 120
                while "long" == c.name and c.name not in there and time.time() < end:
                    time.sleep(0.1)
                    if self.found(folder, "pure"):
                        there[c.name] = self.found(folder, "pure")
            kinds = self.run_plan(folder, ["long", "pure"], long_search)
            self.assertEqual((there, self.found(folder, "long")), ({"long": ["Bomb"]}, ["Bomb"]))
            self.assertEqual([k for k in kinds if k[1] == "heap_search"][:2], [(n, "heap_search", "--first") for n in ("long", "pure")])
            self.assertEqual(sorted(k[2:] for k in kinds if k[1] == "heap_search"), [(), (), ("--first",), ("--first",), ("--others",), ("--others",)])

    def test_an_ordinary_job_begins_before_the_second_first_sweep(self):
        with tempfile.TemporaryDirectory() as folder:
            kinds = self.run_plan(folder, ["a", "b", "c"], lambda c: None, "--jobs", "8", "--hours", "0.5")
            first = [k[1:] == ("heap_search", "--first") for k in kinds]
            self.assertEqual((first[:5], sum(first)), ([True, False, True, False, True], 3))

    def test_without_the_kind_there_is_no_sweep(self):
        with tempfile.TemporaryDirectory() as folder:
            self.assertEqual({k for _, k in self.run_plan(folder, ["pure"], lambda c: None, "--kinds", "forms", "search")}, {"shapes", "find"})


class PlanTest(unittest.TestCase):
    def test_the_overview_has_a_word_for_every_component(self):
        _, found = sweep({"Keep": leaves(700), "Look": leaves(0)})
        with tempfile.TemporaryDirectory() as folder:
            heap_search.write(rounds.heap_file(folder, "swept"), "k", found)
            heap_search.write(rounds.heap_file(folder, "silent"), "k", {"without": "this worker doesn't say what its heap holds"})
            heap_search.write(rounds.heap_file(folder, "old"), "before", found)
            lines = rounds.swept_overview(folder, dict.fromkeys(("swept", "silent", "old", "new"), "k"), {"new": "it broke"})
        self.assertIn("1 told", lines[1])
        self.assertFalse("DOESN'T COME OUT" in lines[1])
        self.assertIn("DOESN'T COME OUT", heap_search.in_short({**found, "counts": {**found["counts"], "rising": found["counts"]["rising"] + 1}}))
        self.assertIn("doesn't say", lines[2])
        self.assertIn("another worker", lines[3])
        self.assertEqual(lines[4], "  new: never swept; the last job FAILED: it broke")
        self.assertTrue(any("swept Keep" in line and "700 bytes" in line for line in lines))

    def test_the_overview_reads_a_file_with_something_waiting(self):
        calls = {"Keep": leaves(700, 900), "Look": leaves(0), "High": leaves(0, high=5e6), "Ping": leaves(300)}
        _, done = sweep(calls)
        with unittest.mock.patch.object(heap_search.Sweep, "jobs_now", lambda self: []):
            _, found = sweep(calls)
        for found in (found, {**found, "ends": done["ends"], "counts": {**done["counts"], "rising": done["counts"]["rising"] + found["waiting"][0], "programs": done["counts"]["programs"] + found["waiting"][0], "peaks": done["counts"]["peaks"] + found["waiting"][1]}}):
            self.assertTrue(all(found["waiting"]))
            with tempfile.TemporaryDirectory() as folder:
                heap_search.write(rounds.heap_file(folder, "c"), "k", found)
                known, _ = heap_search.read(rounds.heap_file(folder, "c"), "k", False)
                lines = rounds.swept_overview(folder, {"c": "k"})
            self.assertNotIn("groups", known)
            short = lambda lines: [line.split(" (the largest")[0] for line in lines]
            self.assertEqual(short(heap_search.accounts(known)), short(heap_search.accounts(found)))
            self.assertFalse([line for line in (*lines, *heap_search.accounts(known)) if "DOESN'T COME OUT" in line or "can't be told" in line])
            self.assertIn(f"{found['waiting'][0]:,} waiting", lines[1])

    def test_the_search_for_heap_gets_no_more_than_its_share(self):
        rows = [{"kind": "search", "seconds": 1000, "jobs": 16}]
        job = types.SimpleNamespace(kind="heap", jobs=8, what=(False, 100), seconds=lambda: 1)
        left = lambda rows, *running: round(rounds.seconds_for_heap(rows, running, 0.05, 8), 1)
        self.assertEqual((left([]), left(rows), left(rows * 2), left(rows * 2, job)), (0, 100, 200, 105))
        self.assertEqual(left([*rows, {"kind": "heap", "seconds": 100, "jobs": 8}]), 5)

    def test_first_sweeps_leave_room_for_the_first_job_and_keep_to_a_tenth_of_the_first_hour(self):
        begun = {}
        for processes, hours in ((96, 10), (64, 10), (32, 10), (20, 10), (16, 10), (8, 10), (96, 0.5)):
            rows, (jobs, turn) = [], rounds.first_heap(processes, 16, hours, 22)
            while len(rows) < 22 and rounds.room_for_first_heap(rows, processes, hours, jobs, turn):
                rows.append({"seconds": turn, "jobs": jobs})
            begun[processes, hours] = jobs, turn, len(rows)
            self.assertLessEqual(sum(r["seconds"] * r["jobs"] for r in rows), 0.1 * 3600 * min(1, hours) * processes)
        self.assertEqual(begun, {(96, 10): (16, 60, 22), (64, 10): (16, 60, 22), (32, 10): (16, 32, 22), (20, 10): (4, 60, 22), (16, 10): (16, 30, 12), (8, 10): (8, 60, 6), (96, 0.5): (16, 49, 22)})

    def plan(self, processes, heap=True, short=()):
        clock, plan, ends, turns = [1e6], [], {}, itertools.count(1)

        class Pool(contextlib.nullcontext):
            def submit(self, whole):
                job, f = whole.__self__, Future()
                seconds = job.what[1] if job.kind == "heap" else 60 + 47 * (len(plan) % 11)
                plan.append((clock[0] - 1e6, seconds, job.name, job.kind, job.jobs))
                ends[f] = clock[0] + seconds, whole
                return f

        def wait(running, timeout, when):
            f = min(running, key=lambda f: ends[f][0])
            clock[0] = max(clock[0], ends[f][0])
            f.set_result(ends[f][1]())
            return {f}, {*running} - {f}

        def run(job, kind, what, out):
            if kind == "heap":
                heap_search.write(job.heap_file, job.key, {"left": 1, "waiting": (0, 0), "first": len(what) > 2, "others": what[0], "states": [], "counts": {}, "ends": {}, "never": [], "unheard": []})
                return []
            return [{"what": "find", "target": "call:Add", "who": "person", "instructions": 10**6 * 2**next(turns), "program": {"steps": [{"c": "Add", "a": {}}]}}]
        with tempfile.TemporaryDirectory() as folder, contextlib.redirect_stdout(io.StringIO()):
            (Path(folder) / "schema.json").write_text(json.dumps(raw(("Add", []))))
            (Path(folder) / "key").write_text("k")
            (Path(folder) / "worker").write_text(f"#!/bin/sh\ncat '{folder}/schema.json'\n")
            (Path(folder) / "worker").chmod(0o755)
            command = ["rounds.py", *(f"c{i}={folder}" for i in range(12)), "--memory", f"{folder}/memory", "--log", f"{folder}/log.jsonl", "--hours", "2", "--jobs", "16", "--processes", str(processes), "--gb", "1000", "--kinds", "search", "loops", *["heap"] * heap]
            instead = {"run": run, "causes": lambda job, gains, known: [], "states": lambda job, lines: [], "short_of_memory": lambda job: job.kind == "heap" and job.name in short}
            with unittest.mock.patch.multiple(rounds, time=types.SimpleNamespace(time=lambda: clock[0], sleep=lambda seconds: None), ThreadPoolExecutor=lambda n: Pool(Pool()), wait=wait, memory_left=lambda: 1e12, memory_used=lambda jobs: None), unittest.mock.patch.multiple(rounds.Component, **instead), unittest.mock.patch.object(sys, "argv", command):
                rounds.main()
        return plan

    def test_ordinary_jobs_are_as_wide_beside_sweeps_as_without_them(self):
        for processes, short in ((96, ()), (64, ()), (96, ("c1", "c4", "c7"))):
            with self.subTest(processes=processes, short=short):
                plan = self.plan(processes, short=short)
                widths = {heap: {jobs for *_, kind, jobs in plan if (kind == "heap") == heap} for heap in (True, False)}
                self.assertEqual((widths[False], max(widths[True]), min(widths[True]) < 16), ({16}, 16, bool(short)))
                self.assertEqual({name for _, _, name, kind, _ in plan if kind == "heap"}, {f"c{i}" for i in range(12)})
                self.assertLessEqual(max(sum(jobs for begun, seconds, *_, jobs in plan if begun <= at < begun + seconds) for at, *_ in plan), processes)


if __name__ == "__main__":
    unittest.main()
