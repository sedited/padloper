#pragma once
#include <cstdint>
#include <cstdlib>

namespace patho {

// Exact splitmix64 — mirrored identically in windtunnel/spec.py so Python
// computes the exact same hidden instance & ground-truth witness for any PATHO_SEED.
inline uint64_t splitmix64(uint64_t x) {
    x += 0x9e3779b97f4a7c15ULL;
    x = (x ^ (x >> 30)) * 0xbf58476d1ce4e5b9ULL;
    x = (x ^ (x >> 27)) * 0x94d049bb133111ebULL;
    return x ^ (x >> 31);
}

inline uint64_t seed() {
    static const uint64_t s = [] {
        const char* env = std::getenv("PADLOPER_PATHO_SEED");
        if (!env || !*env) return uint64_t{1};
        char* end = nullptr;
        unsigned long long v = std::strtoull(env, &end, 10);
        return (end && *end == '\0') ? static_cast<uint64_t>(v) : uint64_t{1};
    }();
    return s;
}

inline uint64_t hash_tag(uint64_t tag) {
    return splitmix64(seed() ^ (tag * 0x9e3779b97f4a7c15ULL + 0x517cc1b727220a95ULL));
}

inline int64_t pick_range(uint64_t tag, int64_t lo, int64_t hi) {
    uint64_t span = static_cast<uint64_t>(hi - lo + 1);
    return lo + static_cast<int64_t>(hash_tag(tag) % span);
}

inline int pick_idx(uint64_t tag, int n) {
    return static_cast<int>(hash_tag(tag) % static_cast<uint64_t>(n));
}

inline int pick_distinct(uint64_t tag, int n, int avoid) {
    int r = static_cast<int>(hash_tag(tag) % static_cast<uint64_t>(n - 1));
    return r >= avoid ? r + 1 : r;
}

} // namespace patho
