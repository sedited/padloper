#include <worker_main.h>
#include <vector>
namespace p3m { uint64_t exec_op(int op, const std::vector<int64_t>& items, bool& flag); }
namespace {
struct P3Mir final : padloper::Component {
    using i64 = padloper::i64;
    static constexpr i64 MAX_ITEMS = 60;
    std::vector<i64> items;
    bool flag{false};
    static padloper::Schema schema() {
        padloper::Schema s; s.component = "p3_mir_disjoint_state_pair";
        s.calls.push_back({"Build", {"client"}, {{"id", "id", "item", 0, 999}}});
        for (int k = 0; k < 6; ++k) s.calls.push_back({"Op" + std::to_string(k), {"client"}, {}});
        s.limits = {{"max_items", MAX_ITEMS}};
        s.meters = {{"items", MAX_ITEMS}};
        s.sent = "bytes";
        s.triggers = {{"client", 0}};
        return s;
    }
    bool exec(int call, const padloper::Values& a, padloper::Meter& m, i64& ret) override {
        if (call == 0) {
            if (static_cast<i64>(items.size()) >= MAX_ITEMS) return false;
            sent = 160;
            i64 add = std::min<i64>(10, MAX_ITEMS - static_cast<i64>(items.size()));
            use("max_items", static_cast<i64>(items.size()) + add, 0, MAX_ITEMS);
            m.run([&] {
                for (i64 i = 0; i < add; ++i) items.push_back(a.v[0] * 17 + i);
            });
            ret = static_cast<i64>(items.size());
            return true;
        }
        if (call >= 1 && call <= 6) {
            sent = 16;
            uint64_t r = 0;
            m.run([&] { r = p3m::exec_op(call - 1, items, flag); });
            ret = static_cast<i64>(r & 0x7fffffff);
            return true;
        }
        return false;
    }
    void meters(std::vector<i64>& out) override { out = {static_cast<i64>(items.size())}; }
    void digest(padloper::u64& exact, padloper::u64& shape) override {
        exact = shape = (static_cast<padloper::u64>(items.size()) << 4) ^ (flag ? 1ULL : 0ULL);
    }
};
} // namespace
PADLOPER_MAIN(P3Mir)
