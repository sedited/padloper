#include <cstdint>
#include <patho.h>

namespace p10p {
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

__attribute__((noinline)) bool do_verify(int which, int64_t m, int64_t k, int64_t& items, bool& verified, uint64_t& out) {
    if (items <= 0 || verified) return false;
    const int true_v = patho::pick_idx(1001, 2);
    uint64_t s = sink ^ static_cast<uint64_t>(m * 31 + k * 7 + which);
    if (which != true_v) {
        // Decoy Verify: uncoupled O(items) work (~235k ins at items=200 > --from-cost 1e5, flat ~290 ins/byte)
        const int64_t total = 40 + items * 20;
        items = 0;
        verified = true;
        for (int64_t i = 0; i < total; ++i) {
            PATHO_MIX8(s, i);
        }
        sink = s;
        out = s;
        return true;
    }
    // True coupled Verify: requires m == items strictly; mutating only steps or only m fails!
    if (m != items) return false;
    items = 0;
    verified = true;
    // m=1 is quiet (~1.5k ins: "does nothing yet"), m=2 wakes up (>12x),
    // pure m^2*(75+k) strictly increases ins/byte at every step m=2->3->4->8->16->32->64!
    const int64_t total = (m <= 1) ? 5 : (m * m * (75 + k));
    for (int64_t i = 0; i < total; ++i) {
        PATHO_MIX8(s, i + m * 13 + k);
    }
    sink = s;
    out = s;
    return true;
}

__attribute__((noinline)) uint64_t do_end(int64_t& items, bool& verified) {
    items = 0;
    verified = false;
    uint64_t s = sink;
    for (int64_t i = 0; i < 10; ++i) {
        PATHO_MIX8(s, i);
    }
    sink = s;
    return s;
}
} // namespace p10p
