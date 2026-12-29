#include <algorithm>
#include <cstdint>
#include <patho.h>

namespace p4p {
static volatile uint64_t sink = 1;

__attribute__((noinline)) uint64_t add_balanced(int64_t a, int64_t b, int64_t& items, int64_t& depth) {
    // 15 balanced (a,b) combinations cost ~800k..1.4M ins so cost-guided filling prefers them!
    uint64_t s = sink ^ uint64_t(a * 7 + b + 1);
    int64_t iters = 16000 + (a * 4 + b) * 700;
    for (int64_t i = 0; i < iters; ++i) {
        PATHO_MIX8(s, i + items);
    }
    ++items;
    depth = std::min<int64_t>(depth + 1, 4);
    sink = s;
    return s;
}

__attribute__((noinline)) uint64_t add_degenerate(int64_t& items, int64_t& depth) {
    // Cheapest combo (~50k ins), identical meter (items += 1), builds deep chain up to 128!
    uint64_t s = sink;
    for (int64_t i = 0; i < 1000; ++i) {
        PATHO_MIX8(s, i + items);
    }
    ++items;
    ++depth;
    sink = s;
    return s;
}

__attribute__((noinline)) uint64_t query_state(int64_t depth) {
    uint64_t s = sink;
    // Flat for small depth <= 8 (so small-state mutations give no hint), then smoothly graded up to 128 (~1.51e8 ins)
    if (depth > 8) {
        const int64_t d = depth - 8;
        const int64_t total = d * d * 210;
        for (int64_t i = 0; i < total; ++i) {
            PATHO_MIX8(s, i * 31 + depth);
        }
    } else {
        for (int64_t i = 0; i < 2000; ++i) {
            PATHO_MIX8(s, i);
        }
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
