#include <algorithm>
#include <cstdint>
#include <patho.h>

namespace p4p {
static volatile uint64_t sink = 1;

__attribute__((noinline)) uint64_t add_balanced(int64_t a, int64_t b, int64_t& items, int64_t& depth) {
    // 15 balanced (a,b) combinations cost ~55k-90k ins so cost-guided filling prefers them!
    uint64_t s = sink ^ uint64_t(a * 7 + b + 1);
    int64_t iters = 11000 + (a * 4 + b) * 500;
    for (int64_t i = 0; i < iters; ++i) s = s * 1315423911ULL + uint64_t(i + items);
    ++items;
    depth = std::min<int64_t>(depth + 1, 4);
    sink = s;
    return s;
}

__attribute__((noinline)) uint64_t add_degenerate(int64_t& items, int64_t& depth) {
    // Cheapest combo (~2k ins), identical meter (items += 1), builds deep chain up to 128!
    uint64_t s = sink;
    for (int i = 0; i < 400; ++i) s = s * 1103515245ULL + uint64_t(i + items);
    ++items;
    ++depth;
    sink = s;
    return s;
}

__attribute__((noinline)) uint64_t query_state(int64_t depth) {
    uint64_t s = sink;
    // Flat until depth >= 96 so small-state mutations give no hint: must keep an equally-full aliased state!
    if (depth >= 96) {
        for (int64_t i = 0; i < depth; ++i) {
            for (int64_t j = 0; j < depth; ++j) {
                for (int k = 0; k < 44; ++k) s += (s >> 3) ^ uint64_t(i * 31 + j + k);
            }
        }
    } else {
        for (int i = 0; i < 6000; ++i) s = s * 1315423911ULL + uint64_t(i);
    }
    sink = s;
    return s;
}

uint64_t exec_add(int64_t a, int64_t b, int64_t& items, int64_t& depth) {
    const int da = patho::pick_idx(401, 4);
    const int db = patho::pick_idx(402, 4);
    if (a == da && b == db) return add_degenerate(items, depth);
    return add_balanced(a, b, items, depth);
}
} // namespace p4p
