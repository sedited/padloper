#include <worker_main.h>
namespace p8p { uint64_t work(int op, int64_t items, int64_t mode, int64_t n); }
namespace {
struct P8Pos final : padloper::Component {
    using i64 = padloper::i64;
    static constexpr i64 MAX_ITEMS = 64;
    i64 items{0};
    static padloper::Schema schema() {
        padloper::Schema s; s.component = "p8_pos_needle_in_haystack";
        s.calls.push_back({"Build", {"client"}, {}});
        for (int k = 0; k < 47; ++k) {
            s.calls.push_back({"Op" + std::to_string(k), {"client"}, {
                {"mode", "choice", "", 0, 3, 0, {"m0", "m1", "m2", "m3"}},
                {"n", "int", "", 1, 256}
            }});
        }
        // No max_n limit — 48 stateful calls competing for budget
        s.limits = {{"max_items", MAX_ITEMS}};
        s.meters = {{"items", MAX_ITEMS}};
        s.sent = "bytes";
        s.triggers = {{"client", 0}};
        return s;
    }
    bool exec(int call, const padloper::Values& a, padloper::Meter& m, i64& ret) override {
        if (call == 0) {
            if (items >= MAX_ITEMS) return false;
            sent = 64;
            i64 add = std::min<i64>(8, MAX_ITEMS - items);
            use("max_items", items + add, 0, MAX_ITEMS);
            m.run([&] { items += add; });
            ret = items;
            return true;
        }
        if (call >= 1 && call <= 47) {
            sent = 32 + a.v[1];
            uint64_t r = 0;
            m.run([&] { r = p8p::work(call - 1, items, a.v[0], a.v[1]); });
            ret = static_cast<i64>(r & 0x7fffffff);
            return true;
        }
        return false;
    }
    void meters(std::vector<i64>& out) override { out = {items}; }
    void digest(padloper::u64& exact, padloper::u64& shape) override { exact = shape = static_cast<padloper::u64>(items); }
};
} // namespace
PADLOPER_MAIN(P8Pos)
