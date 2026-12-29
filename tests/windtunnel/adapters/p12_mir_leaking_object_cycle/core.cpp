#include <cstdint>
#include <unordered_map>
#include <patho.h>

namespace p12m {
static volatile uint64_t sink = 1;

struct Item {
    bool processed{false};
};

struct Pool {
    static constexpr int64_t MAX_ACTIVE = 64;
    static constexpr int64_t MAX_TOMBSTONES = 12;
    std::unordered_map<int64_t, Item> active;
    int64_t tombstones{0};
    bool add(int64_t id);
    bool process(int64_t id);
    bool evict(int64_t id);
};

__attribute__((noinline)) bool Pool::add(int64_t id) {
    if (static_cast<int64_t>(active.size()) >= MAX_ACTIVE || active.count(id)) return false;
    if (tombstones >= MAX_TOMBSTONES) return false;
    uint64_t s = sink ^ static_cast<uint64_t>(id);
    for (int64_t i = 0; i < 40; ++i) {
        PATHO_MIX8(s, i);
    }
    active[id] = Item{false};
    sink = s;
    return true;
}

__attribute__((noinline)) bool Pool::process(int64_t id) {
    const int64_t min_active = patho::pick_range(1211, 40, 44);
    if (static_cast<int64_t>(active.size()) < min_active) return false;
    if (tombstones >= MAX_TOMBSTONES) return false;
    auto it = active.find(id);
    if (it == active.end() || it->second.processed) return false;
    it->second.processed = true;
    // Leaks bounded tombstone pool unless Evict(id) clears it!
    ++tombstones;
    uint64_t s = sink ^ static_cast<uint64_t>(id * 31 + active.size() + tombstones);
    // ~900k ins -> ~22,500 ins/byte on Process(id)->Evict(id)->Add(id)
    for (int64_t i = 0; i < 18000; ++i) {
        PATHO_MIX8(s, i + id);
    }
    sink = s;
    return true;
}

__attribute__((noinline)) bool Pool::evict(int64_t id) {
    auto it = active.find(id);
    if (it == active.end()) return false;
    if (it->second.processed && tombstones > 0) --tombstones;
    active.erase(it);
    uint64_t s = sink ^ static_cast<uint64_t>(id + tombstones);
    for (int64_t i = 0; i < 40; ++i) {
        PATHO_MIX8(s, i);
    }
    sink = s;
    return true;
}
} // namespace p12m
