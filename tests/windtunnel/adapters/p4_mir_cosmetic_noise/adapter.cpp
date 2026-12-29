#include <worker_main.h>
namespace p4m {
uint64_t add_tagged(int64_t tag, int64_t& items, uint64_t& cosmetic);
uint64_t query_depth_only(int64_t items, uint64_t cosmetic);
}
namespace {
struct P4Mir final : padloper::Component {
    using i64 = padloper::i64;
    static constexpr i64 MAX_ITEMS = 128;
    i64 items{0};
    padloper::u64 cosmetic{1};
    static padloper::Schema schema() {
        padloper::Schema s; s.component = "p4_mir_cosmetic_noise";
        s.calls = {
            {"Add", {"client"}, {{"tag", "int", "", 0, 15}}},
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
            m.run([&] { r = p4m::add_tagged(a.v[0], items, cosmetic); });
            ret = static_cast<i64>(r & 0x7fffffff);
            return true;
        }
        if (call == 1) {
            sent = 16;
            uint64_t r = 0;
            m.run([&] { r = p4m::query_depth_only(items, cosmetic); });
            ret = static_cast<i64>(r & 0x7fffffff);
            return true;
        }
        return false;
    }
    void meters(std::vector<i64>& out) override { out = {items}; }
    void digest(padloper::u64& exact, padloper::u64& shape) override {
        exact = cosmetic;
        // Distinct cosmetic shapes for different tags, even though cost only depends on `items`!
        shape = (static_cast<padloper::u64>(items) << 16) ^ (cosmetic & 0xffffULL);
    }
};
} // namespace
PADLOPER_MAIN(P4Mir)
