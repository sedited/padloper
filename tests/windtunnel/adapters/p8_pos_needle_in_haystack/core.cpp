#include <cstdint>
#include <patho.h>

namespace p8p {
static volatile uint64_t sink = 1;

// 47 stateful calls competing for effort behind a populated state (net-style contention)
__attribute__((noinline)) uint64_t decoy_op(int k, int64_t items, int64_t mode, int64_t n) {
    uint64_t s = sink ^ uint64_t(k * 31 + mode * 7 + n);
    // Loud stateful distractors (~60k..180k ins when items>=32) competing for search effort
    int64_t base = (items >= 32) ? (14000 + (k % 7) * 4500) : 1500;
    int64_t iters = base + (n & 63) * 10;
    for (int64_t i = 0; i < iters; ++i) s = s * 1315423911ULL + uint64_t(i + k);
    sink = s;
    return s;
}

__attribute__((noinline)) uint64_t needle_op(int64_t items, int64_t mode, int64_t n) {
    const int true_mode = patho::pick_idx(802, 4);
    uint64_t s = sink ^ uint64_t(mode * 13 + n);
    // Quiet unless BOTH populated state (items>=32) AND true_mode AND large n!
    if (items >= 32 && mode == true_mode && n >= 160) {
        for (int64_t i = 0; i < items; ++i) {
            for (int64_t j = 0; j < n; ++j) {
                for (int k = 0; k < 42; ++k) s += (s >> 3) ^ uint64_t(i * 19 + j + k);
            }
        }
    } else {
        // Quieter than the 46 distractors when not triggered!
        int64_t iters = (items >= 32 && mode == true_mode && n >= 40) ? 12000 : 2500;
        for (int64_t i = 0; i < iters; ++i) s = s * 6364136223846793005ULL + uint64_t(i);
    }
    sink = s;
    return s;
}

uint64_t work(int op, int64_t items, int64_t mode, int64_t n) {
    const int needle = patho::pick_idx(801, 47);
    if (op == needle) return needle_op(items, mode, n);
    return decoy_op(op, items, mode, n);
}
} // namespace p8p
