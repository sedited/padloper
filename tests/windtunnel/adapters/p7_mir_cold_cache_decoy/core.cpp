#include <cstdint>
#include <vector>
#include <patho.h>

namespace p7m {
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
        uint64_t st = 0xfeedfacecafebeefULL;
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

__attribute__((noinline)) uint64_t run_cold_oneshot(bool& warmed, uint32_t& cursor) {
    // One-shot cold-start spike (~1.3e8 time_eq) ONLY on first call, then O(1) cached forever!
    const auto& t = table();
    if (!warmed) {
        warmed = true;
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
    for (int64_t i = 0; i < 100; ++i) {
        PATHO_MIX8(s, i);
    }
    sink = s;
    return s;
}

__attribute__((noinline)) uint64_t run_persistent_chase(int64_t n, uint32_t& cursor) {
    // True persistent working-set miss (~1.8e8 time_eq at n=256) + ~2.2e7 ALU on EVERY repeat (fast 4-6s at 3e9!)
    const auto& t = table();
    uint32_t idx = cursor & (LINES - 1);
    const int64_t hops = n * 1450;
    for (int64_t i = 0; i < hops; ++i) idx = t[idx].next;
    cursor = idx;
    uint64_t s = sink ^ idx;
    const int64_t iters = n * 1500;
    for (int64_t i = 0; i < iters; ++i) {
        PATHO_MIX8(s, i);
    }
    sink = s;
    return s;
}

uint64_t work(int64_t mode, int64_t n, bool& warmed, uint32_t& cursor) {
    const int cold_mode = patho::pick_idx(711, 2);
    if (mode == cold_mode) return run_cold_oneshot(warmed, cursor);
    return run_persistent_chase(n, cursor);
}
} // namespace p7m
