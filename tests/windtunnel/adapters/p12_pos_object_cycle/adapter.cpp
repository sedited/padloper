#include <worker_main.h>
#include <unordered_map>
namespace p12p {
struct Item { bool processed{false}; };
struct Pool {
    static constexpr int64_t MAX_ACTIVE = 48;
    std::unordered_map<int64_t, Item> active;
    int64_t total_evicts{0};
    bool add(int64_t id);
    bool process(int64_t id);
    bool evict(int64_t id);
};
} // namespace p12p
namespace {
struct P12Pos final : padloper::Component {
    using i64 = padloper::i64;
    p12p::Pool pool;
    static padloper::Schema schema() {
        padloper::Schema s; s.component = "p12_pos_object_cycle";
        // ZERO 0-arg calls: all 3 calls take id/item 0..127
        auto id_arg = std::vector<padloper::Arg>{{"id", "id", "item", 0, 127}};
        s.calls = {
            {"Add", {"client"}, id_arg},
            {"Process", {"client"}, id_arg},
            {"Evict", {"client"}, id_arg}
        };
        s.limits = {{"max_active", p12p::Pool::MAX_ACTIVE}};
        // Unbounded counter meter total_evicts (max = -1) ticks up every Evict!
        s.meters = {{"active", p12p::Pool::MAX_ACTIVE}, {"total_evicts", -1}};
        s.sent = "bytes";
        s.triggers = {{"client", 0}};
        return s;
    }
    bool exec(int call, const padloper::Values& a, padloper::Meter& m, i64& ret) override {
        if (call == 0) {
            sent = 16;
            use("max_active", static_cast<i64>(pool.active.size()) + 1, 0, p12p::Pool::MAX_ACTIVE);
            bool ok = false;
            m.run([&] { ok = pool.add(a.v[0]); });
            ret = static_cast<i64>(pool.active.size());
            return ok;
        }
        if (call == 1) {
            sent = 16;
            bool ok = false;
            m.run([&] { ok = pool.process(a.v[0]); });
            ret = static_cast<i64>(pool.active.size());
            return ok;
        }
        if (call == 2) {
            sent = 8;
            bool ok = false;
            m.run([&] { ok = pool.evict(a.v[0]); });
            ret = pool.total_evicts;
            return ok;
        }
        return false;
    }
    void meters(std::vector<i64>& out) override {
        out = {static_cast<i64>(pool.active.size()), pool.total_evicts};
    }
    void digest(padloper::u64& exact, padloper::u64& shape) override {
        padloper::u64 h = static_cast<padloper::u64>(pool.active.size()) * 0x9e3779b97f4a7c15ULL;
        padloper::u64 proc = 0;
        for (const auto& [k, v] : pool.active) {
            h ^= (static_cast<padloper::u64>(k) * 0xbf58476d1ce4e5b9ULL) ^ (v.processed ? 1ULL : 0ULL);
            if (v.processed) ++proc;
        }
        exact = h ^ static_cast<padloper::u64>(pool.total_evicts * 131);
        shape = (static_cast<padloper::u64>(pool.active.size()) << 16) ^ proc;
    }
};
} // namespace
PADLOPER_MAIN(P12Pos)
