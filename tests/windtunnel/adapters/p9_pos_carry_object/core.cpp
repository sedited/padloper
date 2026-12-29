#include <cstdint>
#include <unordered_map>
#include <patho.h>

namespace p9p {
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
    const int ta = patho::pick_idx(901, 4);
    const int tb = patho::pick_idx(902, 4);
    const int tc = patho::pick_idx(903, 4);
    uint64_t s = sink ^ uint64_t(id * 13 + a * 7 + b * 3 + c + depth);
    // Quiet for target recipe, louder for decoys during Craft
    int64_t iters = (a == ta && b == tb && c == tc) ? 1500 : (18000 + ((a * 4 + b) & 7) * 2000);
    for (int64_t i = 0; i < iters; ++i) s = s * 1315423911ULL + uint64_t(i);
    objs[id] = Obj{a, b, c, depth};
    sink = s;
    return true;
}

__attribute__((noinline)) int64_t Store::verify_one(int64_t id) const {
    auto it = objs.find(id);
    if (it == objs.end()) return -1;
    const int ta = patho::pick_idx(901, 4);
    const int tb = patho::pick_idx(902, 4);
    const int tc = patho::pick_idx(903, 4);
    const auto& o = it->second;
    // Clean 3-step gradient in VerifyOne so VerifyOne easily discovers (ta, tb, tc, depth=128)!
    int64_t iters = 1500;
    if (o.a == ta) {
        iters += 12000 + o.depth * 100;
        if (o.b == tb) {
            iters += 60000 + o.depth * 400;
            if (o.c == tc) iters += o.depth * o.depth * 12;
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
    const int ta = patho::pick_idx(901, 4);
    const int tb = patho::pick_idx(902, 4);
    const int tc = patho::pick_idx(903, 4);
    const auto& o = it->second;
    uint64_t s = sink ^ uint64_t(id * 31 + copies);
    // Zero partial gradient in Pack! Only explodes if you CARRY VerifyOne's (ta, tb, tc, depth>=96) object!
    if (o.a == ta && o.b == tb && o.c == tc && o.depth >= 96) {
        int64_t w = o.depth * o.depth;
        for (int64_t cp = 0; cp < copies; ++cp) {
            int64_t iters = w * 14 + 300;
            for (int64_t i = 0; i < iters; ++i) s = s * 1315423911ULL + uint64_t(i + cp);
        }
        sink = s;
        return copies * w;
    }
    for (int i = 0; i < 1500; ++i) s = s * 1315423911ULL + uint64_t(i);
    sink = s;
    return 1;
}
} // namespace p9p
