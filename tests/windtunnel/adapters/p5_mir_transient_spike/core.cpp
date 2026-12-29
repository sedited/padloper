#include <cstdint>
#include <patho.h>

namespace p5m {
static volatile uint64_t sink = 1;

__attribute__((noinline)) void spin(int64_t iters, uint64_t salt) {
    uint64_t s = sink ^ salt;
    for (int64_t i = 0; i < iters; ++i) {
        PATHO_MIX8(s, i);
    }
    sink = s;
}

int64_t init_fuel() { return patho::pick_range(512, 2, 3); }

__attribute__((noinline)) bool do_op(int which, int64_t tokens, int64_t& fuel) {
    if (tokens < 60) return false;
    const int fake_op = patho::pick_idx(511, 2);
    if (which == fake_op) {
        // Huge 2-3 round transient spike (~7.5M ins), then decays to O(1) (~2.5k ins) forever!
        if (fuel > 0) {
            --fuel;
            spin(150000, 101);
        } else {
            spin(50, 102);
        }
        return true;
    } else {
        // True steady-state loop: ~1.25M ins forever on every call (~78k ins/byte)!
        spin(25000, 202);
        return true;
    }
}
} // namespace p5m
