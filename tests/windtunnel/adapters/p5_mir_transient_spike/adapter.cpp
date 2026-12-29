#include <worker_main.h>
namespace p5m {
void spin(int64_t iters, uint64_t salt);
int64_t init_fuel();
bool do_op(int which, int64_t tokens, int64_t& fuel);
}
namespace {
struct P5Mir final : padloper::Component {
    using i64 = padloper::i64;
    static constexpr i64 MAX_TOKENS = 100;
    i64 tokens{0};
    i64 fuel{p5m::init_fuel()};
    static padloper::Schema schema() {
        padloper::Schema s; s.component = "p5_mir_transient_spike";
        s.calls = {
            {"Fill", {"client"}, {}},
            {"Op0", {"client"}, {}},
            {"Op1", {"client"}, {}}
        };
        s.limits = {{"max_tokens", MAX_TOKENS}};
        s.meters = {{"tokens", MAX_TOKENS}};
        s.sent = "bytes";
        s.triggers = {{"client", 0}};
        return s;
    }
    bool exec(int call, const padloper::Values&, padloper::Meter& m, i64& ret) override {
        if (call == 0) {
            if (tokens + 10 > MAX_TOKENS) return false;
            sent = 100;
            use("max_tokens", tokens + 10, 0, MAX_TOKENS);
            m.run([&] { p5m::spin(1200, 1); tokens += 10; });
            ret = tokens;
            return true;
        }
        if (call == 1 || call == 2) {
            sent = 16;
            bool ok = false;
            m.run([&] { ok = p5m::do_op(call - 1, tokens, fuel); });
            ret = fuel;
            return ok;
        }
        return false;
    }
    void meters(std::vector<i64>& out) override { out = {tokens}; }
    void digest(padloper::u64& exact, padloper::u64& shape) override {
        exact = (static_cast<padloper::u64>(tokens) << 8) ^ static_cast<padloper::u64>(fuel);
        // Hide fuel in shape so transient spike looks shape-stable like real cache warmup!
        shape = static_cast<padloper::u64>(tokens);
    }
};
} // namespace
PADLOPER_MAIN(P5Mir)
