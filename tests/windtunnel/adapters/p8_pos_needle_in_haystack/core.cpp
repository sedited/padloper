#include <cstdint>
#include <patho.h>

namespace p8p {
static volatile uint64_t sink = 1;

// 36 stateful object-taking calls competing for effort behind populated state
__attribute__((noinline)) uint64_t decoy_op(int k, int64_t items, int64_t mode, int64_t n) {
    uint64_t s = sink ^ uint64_t(k * 31 + mode * 7 + n);
    // Loud stateful distractors (~1.3e6..2.8e6 ins at items=64) competing for search effort
    int64_t iters = items * 400 + (k % 7) * 5000 + (n & 63) * 40;
    for (int64_t i = 0; i < iters; ++i) {
        PATHO_MIX8(s, i + k);
    }
    sink = s;
    return s;
}

__attribute__((noinline)) uint64_t needle_op(int64_t items, int64_t mode, int64_t n) {
    const int true_mode = patho::pick_idx(802, 4);
    uint64_t s = sink ^ uint64_t(mode * 13 + n);
    // Smoothly graded on BOTH items (1..64) and n^2 (1..256^2) — NO binary cliff!
    // Quiet at small n or wrong mode; reaches ~1.57e8 ins at items=64, n=256.
    if (mode == true_mode) {
        const int64_t total = 2000 + (items * n * n * 3) / 4;
        for (int64_t i = 0; i < total; ++i) {
            PATHO_MIX8(s, i * 19 + items + n);
        }
    } else {
        int64_t iters = 2000 + items * 60;
        for (int64_t i = 0; i < iters; ++i) {
            PATHO_MIX8(s, i);
        }
    }
    sink = s;
    return s;
}

uint64_t work(int op, int64_t items, int64_t mode, int64_t n) {
    const int needle = patho::pick_idx(801, 36);
    if (op == needle) return needle_op(items, mode, n);
    return decoy_op(op, items, mode, n);
}
} // namespace p8p
