#include <worker_main.h>
#include <unordered_set>
namespace p11m {
void warmup_init();
uint64_t do_insert(int64_t id, std::unordered_set<int64_t>& items);
uint64_t do_op(int64_t mode, const std::unordered_set<int64_t>& items, bool& cold_done, uint32_t& cursor);
}
namespace {
struct P11Mir final : padloper::Component {
    using i64 = padloper::i64;
    static constexpr i64 MAX_ITEMS = 64;
    std::unordered_set<i64> items;
    bool cold_done{false};
    uint32_t cursor{0x6789au};
    P11Mir() { p11m::warmup_init(); }
    static padloper::Schema schema() {
        padloper::Schema s; s.component = "p11_mir_unscaled_cold_spike";
        s.calls = {
            {"Insert", {"client"}, {{"id", "id", "item", 0, 255}}},
            {"Op", {"client"}, {{"mode", "choice", "", 0, 1, 0, {"m0", "m1"}}}}
        };
        s.limits = {{"max_items", MAX_ITEMS}};
        s.meters = {{"items", MAX_ITEMS}};
        s.sent = "bytes";
        s.triggers = {{"client", 0}};
        return s;
    }
    bool exec(int call, const padloper::Values& a, padloper::Meter& m, i64& ret) override {
        if (call == 0) {
            if (static_cast<i64>(items.size()) >= MAX_ITEMS || items.count(a.v[0])) return false;
            sent = 32;
            use("max_items", static_cast<i64>(items.size()) + 1, 0, MAX_ITEMS);
            uint64_t r = 0;
            m.run([&] { r = p11m::do_insert(a.v[0], items); });
            ret = static_cast<i64>(r & 0x7fffffff);
            return true;
        }
        if (call == 1) {
            sent = 16;
            uint64_t r = 0;
            m.run([&] { r = p11m::do_op(a.v[0], items, cold_done, cursor); });
            ret = static_cast<i64>(r & 0x7fffffff);
            return true;
        }
        return false;
    }
    void meters(std::vector<i64>& out) override { out = {static_cast<i64>(items.size())}; }
    void digest(padloper::u64& exact, padloper::u64& shape) override {
        exact = (static_cast<padloper::u64>(items.size()) << 1) ^ (cold_done ? 1ULL : 0ULL);
        shape = static_cast<padloper::u64>(items.size());
    }
};
} // namespace
PADLOPER_MAIN(P11Mir)
