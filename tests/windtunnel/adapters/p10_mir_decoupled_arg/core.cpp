#include <algorithm>
#include <cstdint>
#include <patho.h>

namespace p10m {
static volatile uint64_t sink = 1;

__attribute__((noinline)) uint64_t do_add(int64_t tag, int64_t& items) {
    uint64_t s = sink ^ static_cast<uint64_t>(tag * 17 + items);
    for (int64_t i = 0; i < 40; ++i) {
        PATHO_MIX8(s, i);
    }
    ++items;
    sink = s;
    return s;
}

__attribute__((noinline)) bool do_verify(int which, int64_t m, int64_t k, int64_t& items, uint64_t& out) {
    if (items <= 0) return false;
    const int true_v = patho::pick_idx(1011, 2);
    const int64_t n = items;
    items = 0;
    uint64_t s = sink ^ static_cast<uint64_t>(m * 31 + k * 7 + which);
    if (which != true_v) {
        for (int64_t i = 0; i < 400; ++i) {
            PATHO_MIX8(s, i);
        }
        sink = s;
        out = s;
        return true;
    }
    // Mirror of p10_pos: coupled (m == items) caps at ~650k ins (~10% decoy),
    // while decoupled (items=64, m<=4, k=64) scales strongly with BOTH items and k to ~6.5M ins (100%)!
    const int64_t eff = std::min<int64_t>(n, 64);
    int64_t total = 100;
    if (m <= 4 && (n > 4 || m != n)) {
        total = 100 + eff * eff * (1 + (k * 7) / 16);
    } else if (m == n) {
        total = std::min<int64_t>(11000, 100 + eff * eff * (1 + (k * 7) / 16));
    } else {
        total = 100 + eff * (10 + k);
    }
    for (int64_t i = 0; i < total; ++i) {
        PATHO_MIX8(s, i + n * 13 + k);
    }
    sink = s;
    out = s;
    return true;
}

__attribute__((noinline)) uint64_t do_end(int64_t& items) {
    items = 0;
    uint64_t s = sink;
    for (int64_t i = 0; i < 10; ++i) {
        PATHO_MIX8(s, i);
    }
    sink = s;
    return s;
}
} // namespace p10m
