#include <cstdint>
#include <patho.h>

namespace p5p {
static volatile uint64_t sink = 1;

__attribute__((noinline)) void spin(int64_t iters, uint64_t salt) {
    uint64_t s = sink ^ salt;
    for (int64_t i = 0; i < iters; ++i) {
        PATHO_MIX8(s, i);
    }
    sink = s;
}

int refill_choice() { return patho::pick_idx(502, 3); }
int steady_op() { return patho::pick_idx(501, 2); }

__attribute__((noinline)) bool do_ctrl(int64_t op, int64_t& tokens, int64_t max_tokens) {
    const int ref = refill_choice();
    const int clr = (ref + 1) % 3;
    if (op == ref) {
        if (tokens >= max_tokens) return false;
        spin(60, 11);
        ++tokens;
        return true;
    }
    if (op == clr) {
        spin(60, 22);
        tokens = 0;
        return true;
    }
    spin(60, 33);
    return true;
}

__attribute__((noinline)) bool do_op(int which, int64_t& tokens, int64_t& out_sent) {
    if (which == steady_op()) {
        // High ins/byte steady drain: consumes 4 tokens, 16 bytes -> ~47,000 ins/byte with 4xCtrl!
        if (tokens < 60) return false;
        out_sent = 16;
        spin(30000, 44);
        tokens -= 4;
        return true;
    } else {
        // Loud low-density burst: huge 40KB payload, drains 60 tokens -> poor ins/byte!
        if (tokens < 60) return false;
        out_sent = 40000;
        spin(100000, 55);
        tokens -= 60;
        return true;
    }
}
} // namespace p5p
