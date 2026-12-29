#include <algorithm>
#include <cstdint>
#include <patho.h>

namespace p1m {
static volatile uint64_t sink = 1;

__attribute__((noinline)) uint64_t run_decoy_capped(int64_t n, int64_t cap) {
    int64_t m = std::min(n, cap);
    uint64_t s = sink;
    // Steep O(n^2) for n <= cap (e.g. 8->16->32 screams alpha=2.0), then flat cap!
    for (int64_t i = 0; i < m; ++i) {
        for (int64_t j = 0; j < m; ++j) {
            for (int k = 0; k < 55; ++k) s += (s >> 3) ^ uint64_t(i * 17 + j + k);
        }
    }
    sink = s;
    return s;
}

__attribute__((noinline)) uint64_t run_quiet_true(int64_t n) {
    uint64_t s = sink;
    // Constant overhead masks small n; overtakes decoy around n~200, hits ~3M+ ins at n=512
    for (int i = 0; i < 18000; ++i) s = s * 1315423911ULL + uint64_t(i);
    for (int64_t i = 0; i < n; ++i) {
        for (int64_t j = 0; j < n; ++j) {
            s ^= (s << 5) + uint64_t(i * 31 + j);
            s += (s >> 3) ^ uint64_t(j * 13 + i);
        }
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
