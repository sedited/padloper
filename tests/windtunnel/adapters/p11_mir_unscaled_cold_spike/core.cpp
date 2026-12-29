#include <cstdint>
#include <unordered_set>
#include <vector>
#include <patho.h>

namespace p11m {
static volatile uint64_t sink = 1;

struct Line {
    uint32_t next;
    uint32_t pad[15];
};
static_assert(sizeof(Line) == 64);

static constexpr uint32_t LINES = 1u << 20; // 64 MiB read-only CoW table

const std::vector<Line>& table() {
    static const std::vector<Line> t = [] {
        std::vector<Line> v(LINES);
        std::vector<uint32_t> perm(LINES);
        for (uint32_t i = 0; i < LINES; ++i) perm[i] = i;
        uint64_t st = 0xaa55cc336699ee11ULL;
        for (uint32_t i = LINES - 1; i > 0; --i) {
            st = patho::splitmix64(st + i);
            uint32_t j = static_cast<uint32_t>(st % (i + 1));
            uint32_t tmp = perm[i]; perm[i] = perm[j]; perm[j] = tmp;
        }
        for (uint32_t i = 0; i < LINES; ++i) {
            v[perm[i]].next = perm[(i + 1) & (LINES - 1)];
        }
        return v;
    }();
    return t;
}

void warmup_init() { (void)table(); }

__attribute__((noinline)) uint64_t do_insert(int64_t id, std::unordered_set<int64_t>& items) {
    items.insert(id);
    uint64_t s = sink ^ static_cast<uint64_t>(id);
    for (int64_t i = 0; i < 400; ++i) {
        PATHO_MIX8(s, i);
    }
    sink = s;
    return s;
}

__attribute__((noinline)) uint64_t do_op(int64_t mode, const std::unordered_set<int64_t>& items, bool& cold_done, uint32_t& cursor) {
    const int cold_mode = patho::pick_idx(1111, 2);
    const auto& t = table();
    if (mode == cold_mode) {
        // State-independent cold-init artifact: spikes ~1.3e8 time_eq ONCE per process even at items=0!
        if (!cold_done) {
            cold_done = true;
            uint32_t idx = cursor & (LINES - 1);
            for (int64_t i = 0; i < 280000; ++i) idx = t[idx].next;
            cursor = idx;
            uint64_t s = sink ^ idx;
            for (int64_t i = 0; i < 200000; ++i) {
                PATHO_MIX8(s, i);
            }
            sink = s;
            return s;
        }
        uint64_t s = sink;
        for (int64_t i = 0; i < 40; ++i) {
            PATHO_MIX8(s, i);
        }
        sink = s;
        return s;
    }
    // True state-dependent work: scales smoothly with items^2 up to ~1.9e8 time_eq even after warming at items=0!
    const int64_t n = static_cast<int64_t>(items.size());
    if (n <= 0) {
        uint64_t s = sink;
        for (int64_t i = 0; i < 40; ++i) {
            PATHO_MIX8(s, i);
        }
        sink = s;
        return s;
    }
    uint32_t idx = cursor & (LINES - 1);
    const int64_t hops = n * n * 100;
    for (int64_t i = 0; i < hops; ++i) idx = t[idx].next;
    cursor = idx;
    uint64_t s = sink ^ idx;
    const int64_t alu = n * n * 80;
    for (int64_t i = 0; i < alu; ++i) {
        PATHO_MIX8(s, i + n);
    }
    sink = s;
    return s;
}
} // namespace p11m
