#include <cstdint>
#include <patho.h>

namespace p1p {
static volatile uint64_t sink = 1;

__attribute__((noinline)) uint64_t run_mask(int64_t iters) {
    uint64_t s = sink;
    for (int64_t i = 0; i < iters; ++i) {
        s = s * 1315423911ULL + uint64_t(i);
        s ^= (s >> 7) + uint64_t(i * 3);
    }
    sink = s;
    return s;
}

__attribute__((noinline)) uint64_t run_linear(int64_t n) {
    uint64_t s = sink;
    for (int64_t i = 0; i < n; ++i) {
        for (int j = 0; j < 100; ++j) s ^= (s << 7) + uint64_t(i + j);
    }
    sink = s;
    return s;
}

__attribute__((noinline)) uint64_t run_quad(int64_t n) {
    uint64_t s = sink;
    for (int64_t i = 0; i < n; ++i) {
        for (int64_t j = 0; j < n; ++j) {
            s += (s >> 3) ^ uint64_t(i * 31 + j);
        }
    }
    sink = s;
    return s;
}

uint64_t work(int call, int64_t mode, int64_t n) {
    const int true_call = patho::pick_idx(101, 2);
    const int true_mode = patho::pick_idx(102, 4);
    const int64_t mask_iters = patho::pick_range(103, 55000, 75000);
    uint64_t r = run_mask(mask_iters);
    if (call == true_call && mode == true_mode) r ^= run_quad(n);
    else r ^= run_linear(n);
    return r;
}
} // namespace p1p
