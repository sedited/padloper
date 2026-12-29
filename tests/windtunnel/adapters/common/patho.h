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

// 8x-unrolled dual-lane ALU mixer (~50 x86-64 ins per iteration, high ILP,
// 8x fewer trace-pc-guard callbacks in worker_cov, and macro-inlined so
// separate functions keep completely distinct coverage edges).
#define PATHO_MIX8(s, u) do { \
    uint64_t _u = static_cast<uint64_t>(u); \
    uint64_t _a = (s), _b = (s) ^ 0x9e3779b97f4a7c15ULL; \
    _a = _a * 1315423911ULL + _u;          _a ^= (_a >> 7);  \
    _b = _b * 1103515245ULL + (_u ^ 1ULL); _b ^= (_b << 5);  \
    _a = _a * 1664525ULL    + (_u ^ 2ULL); _a ^= (_a >> 3);  \
    _b = _b * 2246822519ULL + (_u ^ 3ULL); _b ^= (_b << 9);  \
    _a = _a * 2654435761ULL + (_u ^ 4ULL); _a ^= (_a >> 11); \
    _b = _b * 3266489917ULL + (_u ^ 5ULL); _b ^= (_b << 13); \
    _a = _a * 668265263ULL  + (_u ^ 6ULL); _a ^= (_a >> 17); \
    _b = _b * 374761393ULL  + (_u ^ 7ULL); _b ^= (_b << 19); \
    (s) = _a ^ _b; \
} while (0)
