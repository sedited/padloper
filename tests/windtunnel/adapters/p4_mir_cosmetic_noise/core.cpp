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
    for (int64_t i = 0; i < 4000 + jitter; ++i) s = s * 1315423911ULL + uint64_t(i);
    ++items;
    sink = s;
    return s;
}

__attribute__((noinline)) uint64_t query_depth_only(int64_t items, uint64_t cosmetic) {
    uint64_t s = sink;
    for (int64_t i = 0; i < items; ++i) {
        for (int64_t j = 0; j < items; ++j) {
            for (int k = 0; k < 48; ++k) s += (s >> 3) ^ uint64_t(i * 19 + j + k);
        }
    }
    int64_t jitter = static_cast<int64_t>(cosmetic & 511);
    for (int64_t i = 0; i < jitter; ++i) s ^= (s << 5) + uint64_t(i);
    sink = s;
    return s;
}
} // namespace p4m
