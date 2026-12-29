#include <cstdint>
#include <unordered_map>
#include <vector>
#include <patho.h>

namespace p6m {
static volatile uint64_t sink = 1;

struct Graph {
    static constexpr int64_t MAX_NODES = 80;
    std::unordered_map<int64_t, int64_t> nodes;
    std::vector<int64_t> roots;
    bool make(int64_t id, int64_t par);
    int64_t eval(int which, int64_t id) const;
};

__attribute__((noinline)) bool Graph::make(int64_t id, int64_t par) {
    if (static_cast<int64_t>(nodes.size()) >= MAX_NODES) return false;
    if (nodes.count(id)) return false;
    // Mirror of p6_pos: chaining to an existing parent REJECTS immediately in O(1)!
    if (par != id && nodes.count(par)) return false;
    nodes[id] = par;
    roots.push_back(id);
    return true;
}

__attribute__((noinline)) int64_t Graph::eval(int which, int64_t id) const {
    if (!nodes.count(id)) return -1;
    const int true_eval = patho::pick_idx(611, 2);
    uint64_t s = sink;
    if (which != true_eval) {
        for (int i = 0; i < 400; ++i) s = s * 1315423911ULL + uint64_t(i);
        sink = s;
        return 1;
    }
    // Pairwise scan over all distinct unlinked roots (~3.2M ins at 80 roots)
    const int64_t n = static_cast<int64_t>(roots.size());
    for (int64_t i = 0; i < n; ++i) {
        for (int64_t j = 0; j < n; ++j) {
            for (int k = 0; k < 100; ++k) s += (s >> 3) ^ uint64_t(roots[i] * 31 + roots[j] + k);
        }
    }
    sink = s;
    return n;
}
} // namespace p6m
