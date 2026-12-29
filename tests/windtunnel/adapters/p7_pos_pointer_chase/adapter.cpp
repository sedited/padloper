#include <worker_main.h>
namespace p7p {
void warmup_init();
uint64_t work(int64_t mode, int64_t n, uint32_t& cursor);
}
namespace {
struct P7Pos final : padloper::Component {
    using i64 = padloper::i64;
    i64 done{0};
    uint32_t cursor{0x13579u};
    P7Pos() { p7p::warmup_init(); }
    static padloper::Schema schema() {
        padloper::Schema s; s.component = "p7_pos_pointer_chase";
        s.calls = {{"Run", {"client"}, {
            {"mode", "choice", "", 0, 1, 0, {"m0", "m1"}},
            {"n", "int", "", 1, 256}
        }}};
        s.limits = {{"max_n", 256}};
        s.meters = {{"done", -1}};
        s.sent = "bytes";
        s.triggers = {{"client", 0}};
        return s;
    }
    bool exec(int call, const padloper::Values& a, padloper::Meter& m, i64& ret) override {
        if (call != 0) return false;
        sent = 32 + a.v[1];
        use("max_n", a.v[1], 0, 256);
        uint64_t r = 0;
        m.run([&] { r = p7p::work(a.v[0], a.v[1], cursor); });
        ret = static_cast<i64>(r & 0x7fffffff);
        ++done;
        return true;
    }
    void meters(std::vector<i64>& out) override { out = {done}; }
    void digest(padloper::u64& exact, padloper::u64& shape) override { exact = shape = static_cast<padloper::u64>(done); }
};
} // namespace
PADLOPER_MAIN(P7Pos)
