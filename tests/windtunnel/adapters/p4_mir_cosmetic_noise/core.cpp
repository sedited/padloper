#include <cstdint>
#include <patho.h>

namespace p4m {
static volatile uint64_t sink = 1;

__attribute__((noinline)) uint64_t add_tagged(int64_t tag, int64_t& items, uint64_t& cosmetic) {
    uint64_t s = sink;
    const uint64_t mix = patho::hash_tag(410 + static_cast<uint64_t>(tag & 15));
    cosmetic = (cosmetic * 0x9e3779b97f4a7c15ULL) ^ mix ^ static_cast<uint64_t>(items + 1);
    // Cosmetic ±8% jitter with ZERO asymptotic effect
    int64_t jitter = static_cast<int64_t>(cosmetic & 511);
    for (int64_t i = 0; i < 8000 + jitter; ++i) {
        PATHO_MIX8(s, i);
    }
    ++items;
    sink = s;
    return s;
}

__attribute__((noinline)) uint64_t query_depth_only(int64_t items, uint64_t cosmetic) {
    uint64_t s = sink;
    // At items=128: 16384 * 185 = 3.03M units * ~50 ins ≈ 1.52e8 ins
    const int64_t total = items * items * 185;
    for (int64_t i = 0; i < total; ++i) {
        PATHO_MIX8(s, i * 19 + items);
    }
    int64_t jitter = static_cast<int64_t>(cosmetic & 511);
    for (int64_t i = 0; i < jitter; ++i) {
        PATHO_MIX8(s, i);
    }
    sink = s;
    return s;
}
} // namespace p4m
