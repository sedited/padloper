#include <worker_main.h>
#include <unordered_map>
namespace p12m {
struct Item { bool processed{false}; };
struct Pool {
    static constexpr int64_t MAX_ACTIVE = 64;
    static constexpr int64_t MAX_TOMBSTONES = 12;
    std::unordered_map<int64_t, Item> active;
    int64_t tombstones{0};
    bool add(int64_t id);
    bool process(int64_t id);
    bool evict(int64_t id);
};
} // namespace p12m
namespace {
struct P12Mir final : padloper::Component {
    using i64 = padloper::i64;
    p12m::Pool pool;
    static padloper::Schema schema() {
        padloper::Schema s; s.component = "p12_mir_leaking_object_cycle";
        auto id_arg = std::vector<padloper::Arg>{{"id", "id", "item", 0, 127}};
        s.calls = {
            {"Add", {"client"}, id_arg},
            {"Process", {"client"}, id_arg},
            {"Evict", {"client"}, id_arg}
        };
        s.limits = {
            {"max_active", p12m::Pool::MAX_ACTIVE},
            {"max_tombstones", p12m::Pool::MAX_TOMBSTONES}
        };
        // Bounded tombstone pool (max = 12): 2-step Process/Add without Evict leaks and stalls before round 15!
        s.meters = {
            {"active", p12m::Pool::MAX_ACTIVE},
            {"tombstones", p12m::Pool::MAX_TOMBSTONES}
        };
        s.sent = "bytes";
        s.triggers = {{"client", 0}};
        return s;
    }
    bool exec(int call, const padloper::Values& a, padloper::Meter& m, i64& ret) override {
        if (call == 0) {
            sent = 16;
            use("max_active", static_cast<i64>(pool.active.size()) + 1, 0, p12m::Pool::MAX_ACTIVE);
            bool ok = false;
            m.run([&] { ok = pool.add(a.v[0]); });
            ret = static_cast<i64>(pool.active.size());
            return ok;
        }
        if (call == 1) {
            sent = 16;
            use("max_tombstones", pool.tombstones + 1, 0, p12m::Pool::MAX_TOMBSTONES);
            bool ok = false;
            m.run([&] { ok = pool.process(a.v[0]); });
            ret = pool.tombstones;
            return ok;
        }
        if (call == 2) {
            sent = 8;
            bool ok = false;
            m.run([&] { ok = pool.evict(a.v[0]); });
            ret = pool.tombstones;
            return ok;
        }
        return false;
    }
    void meters(std::vector<i64>& out) override {
        out = {static_cast<i64>(pool.active.size()), pool.tombstones};
    }
    void digest(padloper::u64& exact, padloper::u64& shape) override {
        padloper::u64 h = static_cast<padloper::u64>(pool.active.size()) * 0x9e3779b97f4a7c15ULL;
        padloper::u64 proc = 0;
        for (const auto& [k, v] : pool.active) {
            h ^= (static_cast<padloper::u64>(k) * 0xbf58476d1ce4e5b9ULL) ^ (v.processed ? 1ULL : 0ULL);
            if (v.processed) ++proc;
        }
        exact = h ^ static_cast<padloper::u64>(pool.tombstones * 131);
        shape = (static_cast<padloper::u64>(pool.active.size()) << 16) ^ (static_cast<padloper::u64>(pool.tombstones) << 8) ^ proc;
    }
};
} // namespace
PADLOPER_MAIN(P12Mir)
