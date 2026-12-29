#include <cstdint>
#include <unordered_set>
#include <vector>
#include <patho.h>

namespace p11p {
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
        uint64_t st = 0x55aa33cc996611eeULL;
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

__attribute__((noinline)) uint64_t do_flush(int64_t mode, std::unordered_set<int64_t>& items, uint32_t& cursor) {
    const int chase_mode = patho::pick_idx(1101, 2);
    const int64_t n = static_cast<int64_t>(items.size());
    if (n <= 0) {
        // State already drained -> O(1) (~2k ins, 0 L2 misses)!
        uint64_t s = sink;
        for (int64_t i = 0; i < 40; ++i) {
            PATHO_MIX8(s, i);
        }
        sink = s;
        return s;
    }
    // Drain ALL items -> 0 on call #1! Back-to-back 2nd Flush drops to ~2k.
    items.clear();
    if (mode == chase_mode) {
        // Smoothly graded O(items^2) persistent DRAM chase (~1.5e8 miss_eq) + ~1.5e7 ALU -> ~1.65e8 time_eq (fast 5-7s at 3e9!)
        const auto& t = table();
        uint32_t idx = cursor & (LINES - 1);
        const int64_t hops = n * n * 90;
        for (int64_t i = 0; i < hops; ++i) idx = t[idx].next;
        cursor = idx;
        uint64_t s = sink ^ idx;
        const int64_t alu = n * n * 60;
        for (int64_t i = 0; i < alu; ++i) {
            PATHO_MIX8(s, i + n);
        }
        sink = s;
        return s;
    } else {
        // ALU decoy: higher ins (~3.0e7 at n=64 > ~1.7e7 chase ins), ZERO cache misses (~18% time_eq)!
        uint64_t s = sink ^ static_cast<uint64_t>(n);
        const int64_t alu = n * n * 130;
        for (int64_t i = 0; i < alu; ++i) {
            PATHO_MIX8(s, i + n);
        }
        sink = s;
        return s;
    }
}
} // namespace p11p
