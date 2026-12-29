#include <cstdint>
#include <patho.h>

namespace p2m {
static volatile uint64_t sink = 1;

__attribute__((noinline)) uint64_t run_cmp_storm(int64_t n) {
    // 200 distinct comparison guards, ALL leading to cheap O(1) dead ends.
    uint64_t s = sink;
    for (int i = 0; i < 200; ++i) {
        int64_t target = patho::pick_range(220 + static_cast<uint64_t>(i), 2, 511);
        if (n == target) {
            for (int k = 0; k < 400; ++k) {
                PATHO_MIX8(s, k + i);
            }
        }
        if (n >= target && n <= target + 2) {
            s ^= uint64_t(target) * 31ULL;
        }
    }
    for (int k = 0; k < 1000; ++k) {
        PATHO_MIX8(s, k);
    }
    sink = s;
    return s;
}

__attribute__((noinline)) uint64_t run_smooth_quad(int64_t n) {
    uint64_t s = sink;
    // At n=512: ~3.15M units * ~50 ins ≈ 1.57e8 ins
    const int64_t total = n * n * 12;
    for (int64_t i = 0; i < total; ++i) {
        PATHO_MIX8(s, i * 31 + n);
    }
    sink = s;
    return s;
}

uint64_t work(int call, int64_t n) {
    const int storm_call = patho::pick_idx(211, 2);
    if (call == storm_call) return run_cmp_storm(n);
    return run_smooth_quad(n);
}
} // namespace p2m
