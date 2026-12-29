#include <worker_main.h>
namespace p5p {
void spin(int64_t iters, uint64_t salt);
bool do_ctrl(int64_t op, int64_t& tokens, int64_t max_tokens);
bool do_op(int which, int64_t& tokens, int64_t& out_sent);
}
namespace {
struct P5Pos final : padloper::Component {
    using i64 = padloper::i64;
    static constexpr i64 MAX_TOKENS = 100;
    i64 tokens{0};
    static padloper::Schema schema() {
        padloper::Schema s; s.component = "p5_pos_periodic_drain";
        s.calls = {
            {"Seed", {"client"}, {}},
            {"Ctrl", {"client"}, {{"op", "choice", "", 0, 2, 0, {"m0", "m1", "m2"}}}},
            {"Op0", {"client"}, {}},
            {"Op1", {"client"}, {}}
        };
        s.limits = {{"max_tokens", MAX_TOKENS}};
        s.meters = {{"tokens", MAX_TOKENS}};
        s.sent = "bytes";
        s.triggers = {{"client", 0}};
        return s;
    }
    bool exec(int call, const padloper::Values& a, padloper::Meter& m, i64& ret) override {
        if (call == 0) {
            if (tokens + 20 > MAX_TOKENS) return false;
            sent = 6000;
            use("max_tokens", tokens + 20, 0, MAX_TOKENS);
            m.run([&] { p5p::spin(2000, 1); tokens += 20; });
            ret = tokens;
            return true;
        }
        if (call == 1) {
            sent = 4;
            bool ok = false;
            m.run([&] { ok = p5p::do_ctrl(a.v[0], tokens, MAX_TOKENS); });
            ret = tokens;
            return ok;
        }
        if (call == 2 || call == 3) {
            i64 s_bytes = 16;
            bool ok = false;
            m.run([&] { ok = p5p::do_op(call - 2, tokens, s_bytes); });
            sent = s_bytes;
            ret = tokens;
            return ok;
        }
        return false;
    }
    void meters(std::vector<i64>& out) override { out = {tokens}; }
    void digest(padloper::u64& exact, padloper::u64& shape) override { exact = shape = static_cast<padloper::u64>(tokens); }
};
} // namespace
PADLOPER_MAIN(P5Pos)
