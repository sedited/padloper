#include <algorithm>
#include <cstdint>
#include <patho.h>

namespace p1m {
static volatile uint64_t sink = 1;

__attribute__((noinline)) uint64_t run_decoy_capped(int64_t n, int64_t cap) {
    int64_t m = std::min(n, cap);
    uint64_t s = sink;
    // Steep O(n^2) for n <= cap (8->16->32 screams alpha=2.0), then flat cap (~2.8e7 ins)
    const int64_t total = m * m * 350;
    for (int64_t i = 0; i < total; ++i) {
        PATHO_MIX8(s, i * 17 + m);
    }
    sink = s;
    return s;
}

__attribute__((noinline)) uint64_t run_quiet_true(int64_t n) {
    uint64_t s = sink;
    // Constant overhead (~8e6 ins) masks small n; overtakes decoy around n~200, hits ~1.65e8 ins at n=512
    for (int64_t i = 0; i < 160000; ++i) {
        PATHO_MIX8(s, i);
    }
    const int64_t total = n * n * 12;
    for (int64_t i = 0; i < total; ++i) {
        PATHO_MIX8(s, i * 31 + n);
    }
    sink = s;
    return s;
}

uint64_t work(int call, int64_t n) {
    const int decoy_call = patho::pick_idx(111, 2);
    const int64_t cap = patho::pick_range(112, 34, 46);
    if (call == decoy_call) return run_decoy_capped(n, cap);
    return run_quiet_true(n);
}
} // namespace p1m
