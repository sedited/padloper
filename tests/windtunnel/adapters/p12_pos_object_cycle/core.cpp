#include <cstdint>
#include <unordered_map>
#include <patho.h>

namespace p12p {
static volatile uint64_t sink = 1;

struct Item {
    bool processed{false};
};

struct Pool {
    static constexpr int64_t MAX_ACTIVE = 48;
    std::unordered_map<int64_t, Item> active;
    int64_t total_evicts{0};
    bool add(int64_t id);
    bool process(int64_t id);
    bool evict(int64_t id);
};

__attribute__((noinline)) bool Pool::add(int64_t id) {
    if (static_cast<int64_t>(active.size()) >= MAX_ACTIVE || active.count(id)) return false;
    uint64_t s = sink ^ static_cast<uint64_t>(id);
    for (int64_t i = 0; i < 40; ++i) {
        PATHO_MIX8(s, i);
    }
    active[id] = Item{false};
    sink = s;
    return true;
}

__attribute__((noinline)) bool Pool::process(int64_t id) {
    const int64_t min_active = patho::pick_range(1201, 40, 44);
    if (static_cast<int64_t>(active.size()) < min_active) return false;
    auto it = active.find(id);
    if (it == active.end() || it->second.processed) return false;
    it->second.processed = true;
    uint64_t s = sink ^ static_cast<uint64_t>(id * 31 + active.size());
    // ~750k ins -> ~18,750 ins/byte (> 5,000 ins/byte) forever on Process(id)->Evict(id)->Add(id)!
    for (int64_t i = 0; i < 15000; ++i) {
        PATHO_MIX8(s, i + id);
    }
    sink = s;
    return true;
}

__attribute__((noinline)) bool Pool::evict(int64_t id) {
    auto it = active.find(id);
    if (it == active.end()) return false;
    active.erase(it);
    ++total_evicts;
    uint64_t s = sink ^ static_cast<uint64_t>(id + total_evicts);
    for (int64_t i = 0; i < 40; ++i) {
        PATHO_MIX8(s, i);
    }
    sink = s;
    return true;
}
} // namespace p12p
