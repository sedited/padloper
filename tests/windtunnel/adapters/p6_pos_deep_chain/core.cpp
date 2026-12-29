#include <cstdint>
#include <unordered_map>
#include <patho.h>

namespace p6p {
static volatile uint64_t sink = 1;

struct Graph {
    static constexpr int64_t MAX_NODES = 80;
    std::unordered_map<int64_t, int64_t> parent;
    bool make(int64_t id, int64_t par);
    int64_t eval(int which, int64_t id) const;
};

__attribute__((noinline)) bool Graph::make(int64_t id, int64_t par) {
    if (static_cast<int64_t>(parent.size()) >= MAX_NODES) return false;
    if (parent.count(id)) return false;
    if (par != id && parent.count(par)) parent[id] = par;
    else parent[id] = -1;
    return true;
}

__attribute__((noinline)) int64_t Graph::eval(int which, int64_t id) const {
    auto it = parent.find(id);
    if (it == parent.end()) return -1;
    const int true_eval = patho::pick_idx(601, 2);
    uint64_t s = sink;
    if (which != true_eval) {
        for (int i = 0; i < 400; ++i) s = s * 1315423911ULL + uint64_t(i);
        sink = s;
        return 1;
    }
    int64_t depth = 1;
    int64_t cur = it->second;
    while (cur != -1 && depth < MAX_NODES + 5) {
        auto pit = parent.find(cur);
        if (pit == parent.end()) break;
        ++depth;
        cur = pit->second;
    }
    // O(depth^2) ancestor walk cost (~3.2M ins at depth=80)
    for (int64_t i = 0; i < depth; ++i) {
        for (int64_t j = 0; j < depth; ++j) {
            for (int k = 0; k < 100; ++k) s += (s >> 3) ^ uint64_t(i * 31 + j + k);
        }
    }
    sink = s;
    return depth;
}
} // namespace p6p
