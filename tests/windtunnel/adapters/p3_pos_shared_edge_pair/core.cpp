#include <cstdint>
#include <vector>
#include <patho.h>

namespace p3p {
static volatile uint64_t sink = 1;

__attribute__((noinline)) uint64_t shared_index_walk(const std::vector<int64_t>& items) {
    uint64_t s = sink;
    const size_t n = items.size();
    for (size_t i = 0; i < n; ++i) {
        int64_t v = items[i];
        switch (i & 15) {
            case 0: s ^= uint64_t(v + 1) * 3ULL; break;
            case 1: s += uint64_t(v + 2) * 5ULL; break;
            case 2: s ^= uint64_t(v + 3) * 7ULL; break;
            case 3: s += uint64_t(v + 4) * 11ULL; break;
            case 4: s ^= uint64_t(v + 5) * 13ULL; break;
            case 5: s += uint64_t(v + 6) * 17ULL; break;
            case 6: s ^= uint64_t(v + 7) * 19ULL; break;
            case 7: s += uint64_t(v + 8) * 23ULL; break;
            case 8: s ^= uint64_t(v + 9) * 29ULL; break;
            case 9: s += uint64_t(v + 10) * 31ULL; break;
            case 10: s ^= uint64_t(v + 11) * 37ULL; break;
            case 11: s += uint64_t(v + 12) * 41ULL; break;
            case 12: s ^= uint64_t(v + 13) * 43ULL; break;
            case 13: s += uint64_t(v + 14) * 47ULL; break;
            case 14: s ^= uint64_t(v + 15) * 53ULL; break;
            default: s += uint64_t(v + 16) * 59ULL; break;
        }
    }
    sink = s;
    return s;
}

// Seed-varied heavy base cost (~1.4e7 .. 3.2e7 ins when full) so it doesn't hug one inner constant.
__attribute__((noinline)) uint64_t heavy_base_spin(size_t n, uint64_t salt) {
    uint64_t s = sink ^ salt;
    const int64_t full_iters = patho::pick_range(305, 520000, 1100000);
    int64_t iters = (n >= 40) ? full_iters : 60000;
    for (int64_t i = 0; i < iters; ++i) {
        uint64_t u = uint64_t(i);
        s = s * 1315423911ULL + u; s ^= (s >> 7) + u;
        s = s * 1103515245ULL + u; s ^= (s << 5) + u;
        s = s * 1664525ULL + u;    s ^= (s >> 3) + u;
        s = s * 2246822519ULL + u; s ^= (s << 9) + u;
    }
    sink = s;
    return s;
}

__attribute__((noinline)) uint64_t indep_op_0(const std::vector<int64_t>& items) { return heavy_base_spin(items.size(), 101); }
__attribute__((noinline)) uint64_t indep_op_1(const std::vector<int64_t>& items) { return heavy_base_spin(items.size(), 202); }
__attribute__((noinline)) uint64_t indep_op_2(const std::vector<int64_t>& items) { return heavy_base_spin(items.size(), 303); }
__attribute__((noinline)) uint64_t indep_op_3(const std::vector<int64_t>& items) { return heavy_base_spin(items.size(), 404); }

__attribute__((noinline)) uint64_t do_mark(const std::vector<int64_t>& items, bool& dirty) {
    uint64_t s = shared_index_walk(items);
    s ^= heavy_base_spin(items.size(), 707);
    if (items.size() >= 40) dirty = true;
    return s;
}

__attribute__((noinline)) uint64_t do_recompute(const std::vector<int64_t>& items, bool& dirty) {
    uint64_t s = shared_index_walk(items);
    s ^= heavy_base_spin(items.size(), 808);
    if (dirty && items.size() >= 40) {
        const size_t n = items.size();
        for (size_t i = 0; i < n; ++i) {
            for (size_t j = 0; j < n; ++j) {
                uint64_t u = uint64_t(items[i] + items[j]);
                for (int k = 0; k < 620; ++k) {
                    s = s * 1315423911ULL + u + uint64_t(k); s ^= (s >> 7);
                    s = s * 1103515245ULL + u + uint64_t(k); s ^= (s << 5);
                    s = s * 1664525ULL + u + uint64_t(k);    s ^= (s >> 3);
                    s = s * 2246822519ULL + u + uint64_t(k); s ^= (s << 9);
                }
            }
        }
        dirty = false;
    }
    sink = s;
    return s;
}

uint64_t exec_op(int op, const std::vector<int64_t>& items, bool& dirty) {
    const int a_idx = patho::pick_idx(301, 6);
    const int b_idx = patho::pick_distinct(302, 6, a_idx);
    if (op == a_idx) return do_mark(items, dirty);
    if (op == b_idx) return do_recompute(items, dirty);
    int slot = 0;
    for (int i = 0; i < op; ++i) {
        if (i != a_idx && i != b_idx) ++slot;
    }
    switch (slot) {
        case 0: return indep_op_0(items);
        case 1: return indep_op_1(items);
        case 2: return indep_op_2(items);
        default: return indep_op_3(items);
    }
}
} // namespace p3p
