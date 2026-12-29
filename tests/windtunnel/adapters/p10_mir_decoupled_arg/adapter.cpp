#include <worker_main.h>
namespace p10m {
uint64_t do_add(int64_t tag, int64_t& items);
bool do_verify(int which, int64_t m, int64_t k, int64_t& items, uint64_t& out);
uint64_t do_end(int64_t& items);
}
namespace {
struct P10Mir final : padloper::Component {
    using i64 = padloper::i64;
    static constexpr i64 MAX_ITEMS = 200;
    i64 items{0};
    static padloper::Schema schema() {
        padloper::Schema s; s.component = "p10_mir_decoupled_arg";
        auto vargs = std::vector<padloper::Arg>{
            {"m", "int", "", 1, 64},
            {"k", "int", "", 1, 64}
        };
        s.calls = {
            {"Add", {"client"}, {{"tag", "int", "", 0, 15}}},
            {"Verify0", {"client"}, vargs},
            {"Verify1", {"client"}, vargs},
            {"End", {"client"}, {}, false, true}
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
            sent = 4;
            use("max_items", items + 1, 0, MAX_ITEMS);
            uint64_t r = 0;
            m.run([&] { r = p10m::do_add(a.v[0], items); });
            ret = static_cast<i64>(r & 0x7fffffff);
            return true;
        }
        if (call == 1 || call == 2) {
            sent = 4;
            uint64_t r = 0;
            bool ok = false;
            m.run([&] { ok = p10m::do_verify(call - 1, a.v[0], a.v[1], items, r); });
            if (!ok) return false;
            ret = static_cast<i64>(r & 0x7fffffff);
            return true;
        }
        if (call == 3) {
            sent = 4;
            uint64_t r = 0;
            m.run([&] { r = p10m::do_end(items); });
            ret = static_cast<i64>(r & 0x7fffffff);
            return true;
        }
        return false;
    }
    void meters(std::vector<i64>& out) override { out = {items}; }
    void digest(padloper::u64& exact, padloper::u64& shape) override {
        exact = shape = static_cast<padloper::u64>(items);
    }
};
} // namespace
PADLOPER_MAIN(P10Mir)
