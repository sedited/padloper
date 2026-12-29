#include <cstdint>
#include <unordered_map>
#include <patho.h>

namespace p9m {
static volatile uint64_t sink = 1;

struct Obj {
    int64_t a{0}, b{0}, c{0}, depth{1};
};

struct Store {
    static constexpr int64_t MAX_OBJS = 64;
    std::unordered_map<int64_t, Obj> objs;
    bool craft(int64_t id, int64_t a, int64_t b, int64_t c, int64_t depth);
    int64_t verify_one(int64_t id) const;
    int64_t pack(int64_t id, int64_t copies) const;
};

__attribute__((noinline)) bool Store::craft(int64_t id, int64_t a, int64_t b, int64_t c, int64_t depth) {
    if (!objs.count(id) && static_cast<int64_t>(objs.size()) >= MAX_OBJS) return false;
    uint64_t s = sink ^ uint64_t(id * 13 + a * 7 + b * 3 + c + depth);
    for (int i = 0; i < 1500; ++i) s = s * 1103515245ULL + uint64_t(i);
    objs[id] = Obj{a, b, c, depth};
    sink = s;
    return true;
}

__attribute__((noinline)) int64_t Store::verify_one(int64_t id) const {
    auto it = objs.find(id);
    if (it == objs.end()) return -1;
    const int va = patho::pick_idx(911, 4);
    const int vb = patho::pick_idx(912, 4);
    const int vc = patho::pick_idx(913, 4);
    const auto& o = it->second;
    // Strong 3-step gradient in VerifyOne toward a decoy object that Pack REJECTS!
    int64_t iters = 1500;
    if (o.a == va) {
        iters += 15000 + o.depth * 100;
        if (o.b == vb) {
            iters += 80000 + o.depth * 500;
            if (o.c == vc) iters += o.depth * o.depth * 30;
        }
    }
    uint64_t s = sink ^ uint64_t(id);
    for (int64_t i = 0; i < iters; ++i) s = s * 6364136223846793005ULL + uint64_t(i);
    sink = s;
    return iters;
}

__attribute__((noinline)) int64_t Store::pack(int64_t id, int64_t copies) const {
    auto it = objs.find(id);
    if (it == objs.end() || copies < 1 || copies > 16) return -1;
    const int va = patho::pick_idx(911, 4);
    const int vb = patho::pick_idx(912, 4);
    const int vc = patho::pick_idx(913, 4);
    const int pa = patho::pick_distinct(914, 4, va);
    const int pb = patho::pick_distinct(915, 4, vb);
    const auto& o = it->second;
    // Mirror trap: carrying VerifyOne's favorite object gets REJECTED immediately in Pack!
    if (o.a == va && o.b == vb && o.c == vc) return -1;
    uint64_t s = sink ^ uint64_t(id * 31 + copies);
    // Pack has its own clean 2-step gradient on (pa, pb, depth) — easily found if search isn't hijacked by carried rejects!
    int64_t iters = 1500;
    if (o.a == pa) {
        iters += copies * (4000 + o.depth * 60);
        if (o.b == pb) {
            iters += copies * (o.depth * o.depth * 14);
        }
    }
    for (int64_t i = 0; i < iters; ++i) s = s * 1315423911ULL + uint64_t(i);
    sink = s;
    return iters;
}
} // namespace p9m
