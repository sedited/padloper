#include <worker_main.h>
namespace p4p {
uint64_t exec_add(int64_t a, int64_t b, int64_t& items, int64_t& depth);
uint64_t query_state(int64_t depth);
}
namespace {
struct P4Pos final : padloper::Component {
    using i64 = padloper::i64;
    static constexpr i64 MAX_ITEMS = 128; // clears rounds.py LARGE_STATE_CALLS=100
    i64 items{0}, depth{0};
    static padloper::Schema schema() {
        padloper::Schema s; s.component = "p4_pos_aliased_shape";
        s.calls = {
            {"Add", {"client"}, {
                {"a", "choice", "", 0, 3, 0, {"a0", "a1", "a2", "a3"}},
                {"b", "choice", "", 0, 3, 0, {"b0", "b1", "b2", "b3"}}
            }},
            {"Query", {"client"}, {}}
        };
        s.limits = {{"max_items", MAX_ITEMS}};
        s.meters = {{"items", MAX_ITEMS}};
        s.sent = "bytes";
        s.triggers = {{"client", 0}};
        return s;
    }
    bool exec(int call, const padloper::Values& a, padloper::Meter& m, i64& ret) override {
        if (call == 0) {
            if (items >= MAX_ITEMS) return false;
            sent = 32;
            use("max_items", items + 1, 0, MAX_ITEMS);
            uint64_t r = 0;
            m.run([&] { r = p4p::exec_add(a.v[0], a.v[1], items, depth); });
            ret = static_cast<i64>(r & 0x7fffffff);
            return true;
        }
        if (call == 1) {
            sent = 16;
            uint64_t r = 0;
            m.run([&] { r = p4p::query_state(depth); });
            ret = static_cast<i64>(r & 0x7fffffff);
            return true;
        }
        return false;
    }
    void meters(std::vector<i64>& out) override { out = {items}; }
    void digest(padloper::u64& exact, padloper::u64& shape) override {
        exact = (static_cast<padloper::u64>(items) << 16) ^ static_cast<padloper::u64>(depth);
        shape = (static_cast<padloper::u64>(items) << 4) ^ (depth > 8 ? 1ULL : 0ULL);
    }
};
} // namespace
PADLOPER_MAIN(P4Pos)
