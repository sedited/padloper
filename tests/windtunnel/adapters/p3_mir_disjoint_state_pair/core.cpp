#include <cstdint>
#include <vector>
#include <patho.h>

namespace p3m {
static volatile uint64_t sink = 1;

__attribute__((noinline)) uint64_t shared_boilerplate(const std::vector<int64_t>& items) {
    uint64_t s = sink;
    const size_t n = items.size();
    for (size_t i = 0; i < n; ++i) {
        int64_t v = items[i];
        switch (i % 24) {
            case 0: s ^= uint64_t(v) * 3ULL; break;
            case 1: s += uint64_t(v) * 5ULL; break;
            case 2: s ^= uint64_t(v) * 7ULL; break;
            case 3: s += uint64_t(v) * 11ULL; break;
            case 4: s ^= uint64_t(v) * 13ULL; break;
            case 5: s += uint64_t(v) * 17ULL; break;
            case 6: s ^= uint64_t(v) * 19ULL; break;
            case 7: s += uint64_t(v) * 23ULL; break;
            case 8: s ^= uint64_t(v) * 29ULL; break;
            case 9: s += uint64_t(v) * 31ULL; break;
            case 10: s ^= uint64_t(v) * 37ULL; break;
            case 11: s += uint64_t(v) * 41ULL; break;
            case 12: s ^= uint64_t(v) * 43ULL; break;
            case 13: s += uint64_t(v) * 47ULL; break;
            case 14: s ^= uint64_t(v) * 53ULL; break;
            case 15: s += uint64_t(v) * 59ULL; break;
            case 16: s ^= uint64_t(v) * 61ULL; break;
            case 17: s += uint64_t(v) * 67ULL; break;
            case 18: s ^= uint64_t(v) * 71ULL; break;
            case 19: s += uint64_t(v) * 73ULL; break;
            case 20: s ^= uint64_t(v) * 79ULL; break;
            case 21: s += uint64_t(v) * 83ULL; break;
            case 22: s ^= uint64_t(v) * 89ULL; break;
            default: s += uint64_t(v) * 97ULL; break;
        }
    }
    // ~140k ins when full, ~50k when empty (deterministic coverage of all 36 pairs on main without variance)
    int64_t iters = (n >= 40) ? 10000 : 3500;
    for (int64_t i = 0; i < iters; ++i) {
        s = s * 1315423911ULL + uint64_t(i); s ^= (s >> 7);
        s = s * 1103515245ULL + uint64_t(i); s ^= (s << 5);
    }
    sink = s;
    return s;
}

__attribute__((noinline)) uint64_t decoy_a(const std::vector<int64_t>& items) { return shared_boilerplate(items) ^ 0x1111ULL; }
__attribute__((noinline)) uint64_t decoy_b(const std::vector<int64_t>& items) { return shared_boilerplate(items) ^ 0x2222ULL; }

__attribute__((noinline)) uint64_t disjoint_arm(const std::vector<int64_t>& items, bool& flag) {
    uint64_t s = sink ^ 0x3333ULL;
    const size_t n = items.size();
    int64_t iters = (n >= 40) ? 8000 : 3000;
    for (int64_t i = 0; i < iters; ++i) {
        s = s * 1315423911ULL + uint64_t(i); s ^= (s << 3);
        s = s * 1664525ULL + uint64_t(i);    s ^= (s >> 5);
    }
    if (n >= 40) flag = true;
    sink = s;
    return s;
}

__attribute__((noinline)) uint64_t disjoint_fire(const std::vector<int64_t>& items, bool& flag) {
    uint64_t s = sink ^ 0x4444ULL;
    const size_t n = items.size();
    if (flag && n >= 40) {
        for (size_t i = 0; i < n; ++i) {
            for (size_t j = 0; j < n; ++j) {
                uint64_t u = uint64_t(items[i] * 3 + items[j]);
                for (int k = 0; k < 100; ++k) {
                    s = s * 1315423911ULL + u + uint64_t(k); s ^= (s >> 5);
                    s = s * 1103515245ULL + u + uint64_t(k); s ^= (s << 3);
                    s = s * 1664525ULL + u + uint64_t(k);    s ^= (s >> 7);
                    s = s * 2246822519ULL + u + uint64_t(k); s ^= (s << 9);
                }
            }
        }
        flag = false;
    } else {
        int64_t iters = (n >= 40) ? 8000 : 3000;
        for (int64_t i = 0; i < iters; ++i) {
            s = s * 1664525ULL + uint64_t(i); s ^= (s >> 4);
            s = s * 1103515245ULL + uint64_t(i); s ^= (s << 6);
        }
    }
    sink = s;
    return s;
}

__attribute__((noinline)) uint64_t idle_0(const std::vector<int64_t>& items) {
    uint64_t s = sink ^ 0x5555ULL;
    int64_t iters = (items.size() >= 40) ? 8000 : 3000;
    for (int64_t i = 0; i < iters; ++i) { s = s * 1103515245ULL + uint64_t(i); s ^= (s >> 5); }
    sink = s;
    return s;
}

__attribute__((noinline)) uint64_t idle_1(const std::vector<int64_t>& items) {
    uint64_t s = sink ^ 0x6666ULL;
    int64_t iters = (items.size() >= 40) ? 8000 : 3000;
    for (int64_t i = 0; i < iters; ++i) { s = s * 1664525ULL + uint64_t(i); s ^= (s << 3); }
    sink = s;
    return s;
}

static void perm6(int p[6]) {
    for (int i = 0; i < 6; ++i) p[i] = i;
    for (int i = 5; i > 0; --i) {
        int j = patho::pick_idx(310 + static_cast<uint64_t>(i), i + 1);
        int t = p[i]; p[i] = p[j]; p[j] = t;
    }
}

uint64_t exec_op(int op, const std::vector<int64_t>& items, bool& flag) {
    int p[6];
    perm6(p);
    if (op == p[0]) return decoy_a(items);
    if (op == p[1]) return decoy_b(items);
    if (op == p[2]) return disjoint_arm(items, flag);
    if (op == p[3]) return disjoint_fire(items, flag);
    if (op == p[4]) return idle_0(items);
    return idle_1(items);
}
} // namespace p3m
