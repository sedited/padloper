#include <cstdint>
#include <patho.h>

namespace p8m {
static volatile uint64_t sink = 1;

static void perm47(int p[47]) {
    for (int i = 0; i < 47; ++i) p[i] = i;
    for (int i = 46; i > 0; --i) {
        int j = patho::pick_idx(820 + static_cast<uint64_t>(i), i + 1);
        int t = p[i]; p[i] = p[j]; p[j] = t;
    }
}

__attribute__((noinline)) uint64_t decoy_op(int k, int64_t items, int64_t n) {
    uint64_t s = sink ^ uint64_t(k * 17 + n);
    int64_t iters = (items >= 32) ? (12000 + (k % 5) * 3000) : 1500;
    for (int64_t i = 0; i < iters; ++i) s = s * 1315423911ULL + uint64_t(i + k);
    sink = s;
    return s;
}

__attribute__((noinline)) uint64_t cause_op(int slot, int64_t items, int64_t mode, int64_t n) {
    const int true_mode = patho::pick_idx(870 + static_cast<uint64_t>(slot), 4);
    uint64_t s = sink ^ uint64_t(slot * 997 + mode * 13 + n);
    if (items >= 32 && mode == true_mode && n >= 120) {
        const int64_t mult = 32 + slot * 4;
        for (int64_t i = 0; i < items; ++i) {
            for (int64_t j = 0; j < n; ++j) {
                for (int64_t k = 0; k < mult; ++k) s += (s >> 3) ^ uint64_t(i * 19 + j + k);
            }
        }
    } else {
        int64_t iters = (items >= 32) ? 6000 : 1500;
        for (int64_t i = 0; i < iters; ++i) s = s * 1103515245ULL + uint64_t(i);
    }
    sink = s;
    return s;
}

uint64_t work(int op, int64_t items, int64_t mode, int64_t n) {
    int p[47];
    perm47(p);
    for (int slot = 0; slot < 6; ++slot) {
        if (op == p[slot]) return cause_op(slot, items, mode, n);
    }
    return decoy_op(op, items, n);
}
} // namespace p8m
