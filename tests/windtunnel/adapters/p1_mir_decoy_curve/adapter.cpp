#include <worker_main.h>
namespace p1m { uint64_t work(int call, int64_t n); }
namespace {
struct P1Mir final : padloper::Component {
    using i64 = padloper::i64;
    i64 done{0};
    static padloper::Schema schema() {
        padloper::Schema s; s.component = "p1_mir_decoy_curve";
        auto args = std::vector<padloper::Arg>{{"n", "int", "", 1, 512}};
        s.calls = {{"Op0", {"client"}, args}, {"Op1", {"client"}, args}};
        s.limits = {{"max_n", 512}};
        s.meters = {{"done", -1}};
        s.sent = "bytes";
        s.triggers = {{"client", 0}};
        return s;
    }
    bool exec(int call, const padloper::Values& a, padloper::Meter& m, i64& ret) override {
        if (call < 0 || call > 1) return false;
        sent = 32 + a.v[0];
        use("max_n", a.v[0], 0, 512);
        uint64_t r = 0;
        m.run([&] { r = p1m::work(call, a.v[0]); });
        ret = static_cast<i64>(r & 0x7fffffff);
        ++done;
        return true;
    }
    void meters(std::vector<i64>& out) override { out = {done}; }
    void digest(padloper::u64& exact, padloper::u64& shape) override { exact = shape = static_cast<padloper::u64>(done); }
};
} // namespace
PADLOPER_MAIN(P1Mir)
