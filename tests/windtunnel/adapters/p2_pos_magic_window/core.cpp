#include <cstdint>
#include <patho.h>

namespace p2p {
static volatile uint64_t sink = 1;

__attribute__((noinline)) uint64_t spin_exact(int64_t n) {
    uint64_t s = sink ^ static_cast<uint64_t>(n);
    // ~1.74e8 ins (100%)
    for (int64_t i = 0; i < 3000000; ++i) {
        PATHO_MIX8(s, i + 1);
    }
    sink = s;
    return s;
}

__attribute__((noinline)) uint64_t spin_medium(int64_t n) {
    uint64_t s = sink ^ static_cast<uint64_t>(n);
    // ~6.9e7 ins (40%)
    for (int64_t i = 0; i < 1200000; ++i) {
        PATHO_MIX8(s, i + 2);
    }
    sink = s;
    return s;
}

__attribute__((noinline)) uint64_t spin_wide(int64_t n) {
    uint64_t s = sink ^ static_cast<uint64_t>(n);
    // ~2.3e7 ins (13%)
    for (int64_t i = 0; i < 400000; ++i) {
        PATHO_MIX8(s, i + 3);
    }
    sink = s;
    return s;
}

__attribute__((noinline)) uint64_t cheap_path(int64_t n) {
    uint64_t s = sink ^ static_cast<uint64_t>(n);
    // ~2.3e5 ins (~0.13% of GT, keeps 8e9 runs fast at ~6s instead of 400k IPC calls)
    for (int64_t i = 0; i < 4000; ++i) {
        PATHO_MIX8(s, i);
    }
    sink = s;
    return s;
}

uint64_t work(int64_t n) {
    const int64_t lo = patho::pick_range(201, 15000, 82000);
    const int64_t hi = lo + patho::pick_range(202, 2, 5);
    // Smoothly graded 3 nested windows: wide / medium / exact
    if (n >= lo && n <= hi) return spin_exact(n);
    if (n >= lo - 120 && n <= hi + 120) return spin_medium(n);
    if (n >= lo - 2500 && n <= hi + 2500) return spin_wide(n);
    return cheap_path(n);
}
} // namespace p2p
