import json
import shutil
import subprocess
import tempfile
import unittest
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

WORKER = Path(__file__).resolve().parents[1] / "worker"
BOX = r"""
#include <worker_main.h>
#include <memory>
#include <part.h>
namespace {
using padloper::i64;
struct Box final : padloper::Component {
    std::vector<std::unique_ptr<char[]>> kept, noted, own; volatile char sink{0};
    static padloper::Schema schema()
    {
        padloper::Schema s; s.component = "box";
        for (const char* n : {"Keep", "Look", "Hand", "Tell", "Outer", "Fail", "Inner", "Split", "Many"}) s.calls.push_back({n, {"client"}, {{"bytes", "int", "", 0, 1 << 24}, {"work", "int", "", 0, 1 << 24}}, !strcmp(n, "Inner")});
        s.meters = {{"kept", -1}}; s.sent = "requests"; s.triggers = {{"client", 0}}; return s;
    }
    std::unique_ptr<char[]> piece(i64 n) { std::unique_ptr<char[]> p{new char[n + 1]}; p[0] = 1; sink = p[0]; return p; }
    void work(i64 n) { for (i64 i = 0; i < n; ++i) sink = sink + 1; }
    bool exec(int call, const padloper::Values& a, padloper::Meter& m, i64&) override
    {
        const i64 n = a.v[0], w = a.v[1]; sent = 1;
        if (call == 0) m.run([&] { kept.push_back(piece(n)); work(w); });
        if (call == 1) { m.run([&] { piece(n); work(w); }); noted.push_back(piece(100)); }
        if (call == 2) { auto p = piece(n); m.run([&] { p.reset(); work(w); }); }
        if (call == 3) m.run([&] { work(w); padloper::OwnWork mine; own.push_back(piece(n)); });
        if (call == 4) { m.run([&] { const auto p = piece(n); work(w); { Part part{6}; const auto q = piece(2 * n); work(3 * w); } }); m.run_as(6, [&] { piece(n / 2); work(w); }); }
        if (call == 5) { m.run_as(6, [&] { piece(n); work(w); }); return false; }
        if (call == 7) { m.run([&] { piece(n); work(5 * w); }); m.run_as(6, [&] { piece(2 * n); work(w); }); m.run([&] { work(w); }); }
        if (call == 8) for (i64 i = 0; i < n; ++i) m.run([&] { Part part{6}; work(w); });
        return call != 6;
    }
    void meters(std::vector<i64>& out) override { out = {i64(kept.size())}; }
    void digest(padloper::u64& e, padloper::u64& s) override { e = s = kept.size(); }
};
}
PADLOPER_MAIN(Box)
"""
WRAP = "-Wl,--wrap=malloc,--wrap=free,--wrap=calloc,--wrap=realloc"


def step(call, size=0, work=100, **more):
    return {"c": call, "a": {"bytes": size, "work": work}, **more}


def grown(values):
    return values[-1] - values[9]


@unittest.skipUnless(shutil.which("clang++"), "needs a compiler")
class WorkerTest(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        folder = tempfile.TemporaryDirectory()
        cls.addClassCleanup(folder.cleanup)
        cls.at = Path(folder.name)
        (cls.at / "box.cpp").write_text(BOX)

        def build(name, *how):
            subprocess.run(["clang++", "-std=c++20", "-O1", "-w", f"-I{WORKER}", *how, str(cls.at / "box.cpp"), str(WORKER / "cov.cpp"), "-no-pie", WRAP, "-lm", "-o", str(cls.at / name)], check=True)
        with ThreadPoolExecutor() as pool:
            list(pool.map(lambda x: build(*x), [("worker",), ("worker_full", "-DPADLOPER_FULL")]))
        if not cls.ask({"steps": []}).get("ok"):
            raise unittest.SkipTest("needs the counters of the processor")

    @classmethod
    def ask(cls, program, exe="worker"):
        got = subprocess.run([str(cls.at / exe)], input=json.dumps({"digest": "none", **program}, separators=(",", ":")) + "\n", capture_output=True, text=True).stdout
        return json.loads(got) if got else {}

    def loop(self, *steps, rounds=40, exe="worker", **more):
        return self.ask({"steps": list(steps), "loop": {"from": 0, "to": len(steps) - 1, "rounds": rounds}, **more}, exe)

    def test_the_heap_at_the_end_of_each_round(self):
        for exe in ("worker", "worker_full"):
            self.assertLess(abs(grown(self.loop(step("Hand", 5000), exe=exe)["loop"]["held"])), 100)
            held = self.loop(step("Keep", 5000), exe=exe)["loop"]["held"]
            self.assertEqual(len(held), 40)
            self.assertAlmostEqual(grown(held) / 30, 5016, delta=40)
        a = self.ask({"steps": [step("Keep", 5000)], "loop": {"from": 0, "to": 0, "rounds": 40, "looks": [9, 39]}})["loop"]
        self.assertEqual((a["looks"], len(a["held"])), ([9, 39], 2))
        self.assertNotIn("held", self.loop(step("Keep"), only=["loop", "ins"])["loop"])

    def test_the_largest_peak_has_its_own_execution(self):
        calls = self.ask({"steps": [step("Look", 90000), step("Look", 500, 9000), step("Look", 70000, n=3)]})["calls"]["Look"]
        self.assertEqual((calls["max_step"], calls["top_step"], calls["top_at"]), (1, 0, 0))
        self.assertLess(calls["max_peak"], 600)
        self.assertGreaterEqual(calls["top_peak"], 90000)
        self.assertLess(calls["top_ins"], calls["max"])

    def test_a_peak_has_its_parts_and_what_they_cost(self):
        for exe in ("worker", "worker_full"):
            a = self.ask({"steps": [step("Outer", 50000, 5000)]}, exe)
            outer, inner = a["calls"]["Outer"], a["calls"]["Inner"]
            self.assertAlmostEqual(outer["top_peak"], 150000, delta=300)
            self.assertAlmostEqual(outer["top_ins"], a["steps"][0]["ins"], delta=3)
            self.assertAlmostEqual(inner["top_peak"], 100000, delta=300)
            self.assertAlmostEqual(inner["top_ins"], inner["max"], delta=3)

    def test_a_call_in_two_pieces_has_both_and_the_one_between_them(self):
        for exe in ("worker", "worker_full"):
            a = self.ask({"steps": [step("Split", 50000, 5000)]}, exe)
            split, inner = a["calls"]["Split"], a["calls"]["Inner"]
            self.assertAlmostEqual(split["top_ins"], split["max"] + inner["max"], delta=3)
            self.assertAlmostEqual(inner["top_ins"], inner["max"], delta=3)
            self.assertGreater(split["top_ins"], 6 * inner["top_ins"])
            self.assertAlmostEqual(split["top_peak"], 100000, delta=300)

    def test_what_the_worker_notes_is_not_in_the_peak(self):
        for exe in ("worker", "worker_full"):
            for many in (40, 20000):
                a = self.ask({"steps": [step("Many", many, 1)]}, exe)
                self.assertEqual([a["calls"][k]["top_peak"] for k in ("Many", "Inner")], [0, 0])

    def test_a_program_stops_when_the_heap_has_grown_too_much(self):
        steps = [step("Keep", 10000, n=100)]
        a, b = self.ask({"steps": steps}), self.ask({"steps": steps, "max_heap": 200000})
        self.assertNotIn("stopped", a)
        self.assertTrue(b["stopped"] and b["heap_limit"])
        self.assertIn(b["calls"]["Keep"]["calls"], range(19, 23))
        tries = self.ask({"steps": steps, "tries": [{"steps": steps, "digest": "none", "max_heap": 200000}, {"steps": steps[:1], "digest": "none"}]})["tries"]
        self.assertEqual([t.get("heap_limit", False) for t in tries], [True, False])
        self.assertFalse(self.loop(step("Hand", 1000), rounds=3000, max_heap=50000).get("stopped"))

    def test_who_made_what_the_heap_holds(self):
        a = self.loop(step("Keep", 1000), step("Look", 9000), step("Hand", 3000), step("Tell", 400), exe="worker_full")["loop"]
        made = a["made"]
        self.assertEqual([sum(x) for x in zip(*made.values())], a["held"])
        for name, size in (("component", 1016), ("returned", 424), ("outside", 120)):
            self.assertAlmostEqual(grown(made[name]) / 30, size, delta=30)
        self.assertNotIn("made", self.loop(step("Keep"))["loop"])

    def test_who_made_what_is_not_left_on_for_the_programs_after_it(self):
        loop = {"steps": [step("Keep", 1000), step("Look", 9000), step("Hand", 3000)], "loop": {"from": 0, "to": 2, "rounds": 40}, "digest": "none"}
        plain = {"steps": [step("Look", 9000, n=50)], "digest": "none"}
        fields = ["loop", "ins", "held", "calls", "max"]
        without = self.ask({**loop, "only": fields, "tries": [plain]}, "worker_full")["tries"][0]["calls"]["Look"]["ins"]
        after = self.ask({**loop, "only": [*fields, "made"], "tries": [plain]}, "worker_full")["tries"][0]["calls"]["Look"]["ins"]
        self.assertAlmostEqual(after / without, 1, delta=.08)
        _, b, c = self.ask({**loop, "tries": [plain, loop, {**loop, "only": ["loop", "held"]}]}, "worker_full")["tries"]
        self.assertAlmostEqual(grown(b["loop"]["made"]["component"]) / 30, 1016, delta=60)
        self.assertLess(b["loop"]["made"]["component"][-1], 45000)
        self.assertNotIn("made", c["loop"])

    def test_the_rounds_have_what_a_skipped_call_had_set_off(self):
        a = self.loop(step("Fail", 1000, 5000), step("Look"), exe="worker_full")
        self.assertEqual(a["loop"]["skipped"], [1] * 40)
        self.assertEqual([r["ins"] for r in a["rounds"]], a["loop"]["ins"])
        self.assertGreaterEqual(a["rounds"][5]["peak"], 1000)


if __name__ == "__main__":
    unittest.main()
