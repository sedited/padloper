#include <cstdint>
#include <patho.h>

namespace p2p {
static volatile uint64_t sink = 1;

__attribute__((noinline)) uint64_t heavy_path(int64_t n) {
    uint64_t s = sink ^ static_cast<uint64_t>(n);
    for (int i = 0; i < 450000; ++i) s = s * 6364136223846793005ULL + uint64_t(i + 1);
    sink = s;
    return s;
}

__attribute__((noinline)) uint64_t cheap_path(int64_t n) {
    uint64_t s = sink ^ static_cast<uint64_t>(n);
    for (int i = 0; i < 400; ++i) s = s * 1315423911ULL + uint64_t(i);
    sink = s;
    return s;
}

uint64_t work(int64_t n) {
    const int64_t lo = patho::pick_range(201, 8000, 82000);
    const int64_t hi = lo + patho::pick_range(202, 2, 5);
    if (n >= lo && n <= hi) return heavy_path(n);
    return cheap_path(n);
}
} // namespace p2p
