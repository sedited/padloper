// The example: a component that needs nothing else. It works as long as it is told to, for the tests.
#include <worker_main.h>

namespace {
struct Idle final : padloper::Component {
    using i64 = padloper::i64;
    volatile padloper::u64 sum{1}; i64 done{0};
    static padloper::Schema schema()
    {
        const i64 most = i64{1} << 40; // of work that is not measured: that ends with the limit of a run, a measured call goes on to its end
        padloper::Schema s; s.component = "idle";
        s.calls = {{"Work", {"client"}, {{"n", "int", "", 0, 1 << 27}}}, {"Idle", {"client"}, {{"n", "int", "", 0, most}, {"parts", "int", "", 1, most}}},
                   {"Split", {"client"}, {{"n", "int", "", 0, 1 << 17}, {"parts", "int", "", 1, 1 << 10}}}, {"Part", {"client"}, {}, true}};
        s.meters = {{"done", -1}}; s.sent = "requests"; s.prices = {{"credits"}}; s.triggers = {{"client", 0}};
        return s;
    }
    void turn(i64 n) { for (i64 i = 0; i < n; ++i) sum = sum + 1; }
    bool exec(int call, const padloper::Values& a, padloper::Meter& m, i64& ret) override
    {
        sent = paid[0] = 1; // a request and a credit for every call
        if (call == 2) { m.run([&] { for (i64 i = 0; i < a.v[1]; ++i) { turn(a.v[0]); Part part{3}; turn(2 * a.v[0]); } }); ++done; return true; } // two thirds in the part
        if (!call) m.run([&] { turn(a.v[0]); });
        for (i64 i = 0; call && i < a.v[1]; ++i) { m.run_as(0, [&] { turn(1); }); turn(a.v[0]); } // Idle: as much outside of what is measured
        ++done; return true;
    }
    void meters(std::vector<i64>& out) override { out = {done}; }
    void digest(padloper::u64& exact, padloper::u64& shape) override { exact = shape = done; }
};
} // namespace

PADLOPER_MAIN(Idle)
