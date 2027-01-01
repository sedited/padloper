import collections
import itertools
import sys
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / "search"))

import between
import engine
import pairs

OWNER, ITEM = ({"name": n, "kind": "id", "of": n, "lo": 0, "hi": 999} for n in ("owner", "item"))
ITEMS = {"name": "items", "kind": "list", "of": "item", "lo": 0, "hi": 999, "max_len": 500}
WAY = {"name": "way", "kind": "choice", "options": ["no", "yes"]}


def schema(*calls):
    return engine.Schema({"component": "toy", "sent": {"name": "bytes", "speed": 1}, "prices": [], "triggers": {"person": 0}, "waits": [60], "limits": {}, "meters": [], "calls": [{"name": n, "trigger": ["person"], "args": list(args)} for n, *args in calls]})


def each(steps, at=()):
    for z in steps:
        for i in range(z.get("n", 1)):
            if "s" in z:
                yield from each(z["s"], (*at, i))
            else:
                value = lambda v, i=i: v["b"] + sum(k * x for k, x in zip(v.get("k", ()), (*at, i))) if isinstance(v, dict) else v
                yield z["c"], {k: [value(v) + v["e"] * j for j in range(v["n"])] if isinstance(v, dict) and "n" in v else value(v) for k, v in z["a"].items()}


class Shared:
    """Items have owners. Whoever gives up the last open claim on an item pays for all claims that were ever made on it."""

    def __init__(self, s, pays=True):
        self.schema, self.pays, self.budget, self.spent, self.own, self.asked, self.best = s, pays, 1e12, 0, 0, [], {}

    def map(self, f, items):
        return [f(x) for x in items]

    def go(self, steps, state):
        claims, out, most = state, [], collections.defaultdict(int)
        for z in steps:
            total = 0
            for call, a in each([z]):
                cost = 100
                if call == "Claim":
                    claims[a["item"]][a["owner"]] = True
                elif call in ("Answer", "Answers"):
                    for x in a.get("items", [a.get("item")]):
                        cost += 10
                        if a.get("way", 1) and a["owner"] in claims.get(x, ()):
                            claims[x][a["owner"]] = False
                elif call == "Leave":
                    for x, l in list(claims.items()):
                        if a["owner"] in l:
                            l[a["owner"]] = False
                            cost += 10 if any(l.values()) or not self.pays else 10 * len(l)
                            del l[a["owner"]]
                            if not any(l.values()):
                                del claims[x]
                most[call], total = max(most[call], cost), total + cost
            out.append({"calls": 1, "skipped": 0, "ins": total})
        return claims, {"ok": True, "steps": out, "calls": {c: {"max": v, "max_step": 0, "max_at": 0} for c, v in most.items()}, "spent": sum(z["ins"] for z in out)}

    def ask(self, program, cap, state=None):
        copied = lambda claims: collections.defaultdict(dict, {k: dict(v) for k, v in claims.items()})
        claims, a = self.go(program["steps"], collections.defaultdict(dict))
        spent, a["tries"] = a["spent"], []
        for t in program["tries"]:
            after, b = self.go(t["steps"], copied(claims))
            b["tries"] = [self.go(u["steps"], copied(after))[1] for u in t["tries"]]
            spent += b["spent"] + sum(x["spent"] for x in b["tries"])
            a["tries"].append(b)
        self.asked.append((program["steps"], a["tries"], spent))
        self.spent, self.own = self.spent + spent, self.own + spent
        return a


class BetweenTest(unittest.TestCase):
    def dearest_leave(self, s, pays=True, state=None, money=1e10):
        e, said = Shared(s, pays), []
        b = between.Between(e, said.append)
        state = state or [{"n": 60, "s": [{"c": "Claim", "a": {"owner": {"b": 0, "k": [1]}, "item": {"b": 0, "k": [0, 1]}}, "n": 100}]}]
        b.run([between.Head(s, state, 1e6)], money)
        return max([u["calls"]["Leave"]["max"] for _, tries, _ in e.asked for t in tries for u in t["tries"] if "Leave" in u["calls"]], default=0), e, said

    def test_the_last_owner_pays_once_all_others_have_answered(self):
        s = schema(("Claim", OWNER, ITEM), ("Answer", OWNER, ITEM), ("Leave", OWNER))
        cost, e, said = self.dearest_leave(s)
        self.assertEqual(cost, 100 + 10 * 60 * 100)
        self.assertNotIn(" 0 of them at full size", said[0])

    def test_an_answer_that_changes_nothing_is_not_tried_at_full_size(self):
        s = schema(("Claim", OWNER, ITEM), ("Answer", OWNER, ITEM), ("Leave", OWNER))
        cost, e, said = self.dearest_leave(s, pays=False)
        self.assertEqual(cost, 100 + 10 * 64)
        self.assertIn(" 0 of them at full size", said[0])

    def test_one_list_can_answer_for_all_and_every_choice_is_tried(self):
        s = schema(("Claim", OWNER, ITEM), ("Answers", OWNER, ITEMS, WAY), ("Leave", OWNER))
        self.assertEqual(self.dearest_leave(s)[0], 100 + 10 * 60 * 100)

    def test_what_is_too_much_for_the_money_is_made_smaller(self):
        s = schema(("Claim", OWNER, ITEM), ("Answer", OWNER, ITEM), ("Leave", OWNER))
        cost, e, _ = self.dearest_leave(s, money=3e6)
        self.assertTrue(100 + 10 * 32 * 100 <= cost < 100 + 10 * 60 * 100, cost)
        self.assertLess(e.spent, 3e6)

    def test_nothing_is_asked_where_no_object_repeats(self):
        s = schema(("Claim", OWNER, ITEM), ("Answer", OWNER, ITEM), ("Leave", OWNER))
        self.assertEqual(self.dearest_leave(s, state=[{"c": "Claim", "a": {"owner": 1, "item": 2}, "n": 5}])[1].asked, [])

    def test_all_but_one(self):
        s = schema(("Claim", OWNER, ITEM), ("Answers", OWNER, ITEMS, WAY))
        steps = [{"n": 9, "s": [{"c": "Claim", "a": {"owner": {"b": 5, "k": [3]}, "item": {"b": 0, "k": [0, 1]}}, "n": 7}]}, {"c": "Claim", "a": {"owner": 900, "item": 700}}]
        along, rows = between.lines(s, steps, 9)
        self.assertEqual((along, rows), ({"owner": (5, 3, 9)}, {"owner": (5, 3, 9), "item": (0, 1, 7)}))
        self.assertEqual(between.over_all_but_one(s, rows, "Claim", {}, "owner", True), [{"n": 8, "s": [{"c": "Claim", "a": {"owner": {"b": 5, "k": [3]}, "item": {"b": 0, "k": [0, 1]}}, "n": 7}]}])
        self.assertEqual(between.over_all_but_one(s, rows, "Answers", {"way": 1}, "owner", True), [{"c": "Answers", "a": {"owner": {"b": 5, "k": [3]}, "items": {"b": 0, "k": [0], "n": 7, "e": 1}, "way": 1}, "n": 8}])
        self.assertEqual(between.over_all_but_one(s, rows, "Answers", {}, "item", True)[0]["a"]["items"]["n"], 6)

    def test_a_row_that_leaves_the_range_or_belongs_to_another_count_is_not_the_one(self):
        s = schema(("Claim", OWNER, ITEM), ("Look", OWNER))
        steps = [{"n": 16, "s": [{"c": "Look", "a": {"owner": {"b": 0, "k": [0, 1]}}, "n": 64}, {"c": "Claim", "a": {"owner": {"b": 0, "k": [500, 1]}, "item": 0}, "n": 64}, {"c": "Claim", "a": {"owner": {"b": 0, "k": [1, 0]}, "item": {"b": 0, "k": [0, 1]}}, "n": 64}]}]
        self.assertEqual(between.lines(s, steps, 16), ({"owner": (0, 1, 16)}, {"owner": (0, 1, 16), "item": (0, 1, 64)}))


if __name__ == "__main__":
    unittest.main()
