#include <cstdint>
#include <patho.h>

namespace p8m {
static volatile uint64_t sink = 1;

static void perm36(int p[36]) {
    for (int i = 0; i < 36; ++i) p[i] = i;
    for (int i = 35; i > 0; --i) {
        int j = patho::pick_idx(820 + static_cast<uint64_t>(i), i + 1);
        int t = p[i]; p[i] = p[j]; p[j] = t;
    }
}

__attribute__((noinline)) uint64_t decoy_op(int k, int64_t items, int64_t n) {
    uint64_t s = sink ^ uint64_t(k * 17 + n);
    // Moderate stateful distractors (~6e5..1.1e6 ins at items=64)
    int64_t iters = items * 160 + (k % 5) * 2000 + (n & 63) * 20;
    for (int64_t i = 0; i < iters; ++i) {
        PATHO_MIX8(s, i + k);
    }
    sink = s;
    return s;
}

__attribute__((noinline)) uint64_t cause_op(int slot, int64_t items, int64_t mode, int64_t n) {
    const int true_mode = patho::pick_idx(870 + static_cast<uint64_t>(slot), 4);
    uint64_t s = sink ^ uint64_t(slot * 997 + mode * 13 + n);
    // Smoothly graded linearly on items (1..64) and n (1..256) — NO binary cliff!
    // At items=64, n=256: ~1.5e8..1.9e8 ins across 6 competing causes; stands out cleanly once true_mode is tried.
    if (mode == true_mode) {
        const int64_t mult = 160 + slot * 10;
        const int64_t total = 2000 + items * n * mult;
        for (int64_t i = 0; i < total; ++i) {
            PATHO_MIX8(s, i * 19 + items + n + slot);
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
    int p[36];
    perm36(p);
    for (int slot = 0; slot < 6; ++slot) {
        if (op == p[slot]) return cause_op(slot, items, mode, n);
    }
    return decoy_op(op, items, n);
}
} // namespace p8m
