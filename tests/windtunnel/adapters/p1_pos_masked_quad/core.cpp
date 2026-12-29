#include <cstdint>
#include <patho.h>

namespace p1p {
static volatile uint64_t sink = 1;

__attribute__((noinline)) uint64_t run_mask(int64_t iters) {
    uint64_t s = sink;
    for (int64_t i = 0; i < iters; ++i) {
        PATHO_MIX8(s, i);
    }
    sink = s;
    return s;
}

__attribute__((noinline)) uint64_t run_linear(int64_t n) {
    uint64_t s = sink;
    const int64_t total = n * 280;
    for (int64_t i = 0; i < total; ++i) {
        PATHO_MIX8(s, i + n);
    }
    sink = s;
    return s;
}

__attribute__((noinline)) uint64_t run_quad(int64_t n) {
    uint64_t s = sink;
    // At n=1024: ~3.15M units * ~50 ins ≈ 1.57e8 ins
    const int64_t total = n * n * 3;
    for (int64_t i = 0; i < total; ++i) {
        PATHO_MIX8(s, i * 31 + n);
    }
    sink = s;
    return s;
}

uint64_t work(int call, int64_t mode, int64_t n) {
    const int true_call = patho::pick_idx(101, 2);
    const int true_mode = patho::pick_idx(102, 4);
    const int64_t mask_iters = patho::pick_range(103, 140000, 190000);
    uint64_t r = run_mask(mask_iters);
    if (call == true_call && mode == true_mode) r ^= run_quad(n);
    else r ^= run_linear(n);
    return r;
}
} // namespace p1p
