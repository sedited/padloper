#include <cstdint>
#include <vector>
#include <patho.h>

namespace p7p {
static volatile uint64_t sink = 1;

// 64 MiB read-only pointer-chase table (1M cache lines of 64 bytes -> exceeds L2 & 32 MiB L3 slice).
// Built once before measurement and shared via CoW across forked workers.
struct Line {
    uint32_t next;
    uint32_t pad[15];
};
static_assert(sizeof(Line) == 64);

static constexpr uint32_t LINES = 1u << 20; // 64 MiB

const std::vector<Line>& table() {
    static const std::vector<Line> t = [] {
        std::vector<Line> v(LINES);
        std::vector<uint32_t> perm(LINES);
        for (uint32_t i = 0; i < LINES; ++i) perm[i] = i;
        uint64_t st = 0x123456789abcdef0ULL;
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

__attribute__((noinline)) uint64_t run_pointer_chase(int64_t n, uint32_t& cursor) {
    const auto& t = table();
    uint32_t idx = cursor & (LINES - 1);
    const int64_t hops = n * 300;
    for (int64_t i = 0; i < hops; ++i) {
        idx = t[idx].next;
    }
    cursor = idx;
    sink ^= idx;
    return idx;
}

__attribute__((noinline)) uint64_t run_alu_decoy(int64_t n) {
    // High instruction count (~2.2M ins at n=256), ZERO cache misses!
    uint64_t s = sink;
    const int64_t iters = n * 2100;
    for (int64_t i = 0; i < iters; ++i) {
        s = s * 1315423911ULL + uint64_t(i);
        s ^= (s >> 7) + uint64_t(i * 3);
    }
    sink = s;
    return s;
}

uint64_t work(int64_t mode, int64_t n, uint32_t& cursor) {
    const int chase_mode = patho::pick_idx(701, 2);
    if (mode == chase_mode) return run_pointer_chase(n, cursor);
    return run_alu_decoy(n);
}
} // namespace p7p
