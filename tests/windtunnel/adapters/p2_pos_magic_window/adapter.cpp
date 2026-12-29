#include <worker_main.h>
namespace p2p { uint64_t work(int64_t n); }
namespace {
struct P2Pos final : padloper::Component {
    using i64 = padloper::i64;
    i64 done{0};
    static padloper::Schema schema() {
        padloper::Schema s; s.component = "p2_pos_magic_window";
        s.calls = {{"Run", {"client"}, {{"n", "int", "", 1, 100000}}}};
        // Deliberately NO s.limits — threshold is undeclared.
        s.meters = {{"done", -1}};
        s.sent = "bytes";
        s.triggers = {{"client", 0}};
        return s;
    }
    bool exec(int call, const padloper::Values& a, padloper::Meter& m, i64& ret) override {
        if (call != 0) return false;
        sent = 32;
        uint64_t r = 0;
        m.run([&] { r = p2p::work(a.v[0]); });
        ret = static_cast<i64>(r & 0x7fffffff);
        ++done;
        return true;
    }
    void meters(std::vector<i64>& out) override { out = {done}; }
    void digest(padloper::u64& exact, padloper::u64& shape) override { exact = shape = static_cast<padloper::u64>(done); }
};
} // namespace
PADLOPER_MAIN(P2Pos)
