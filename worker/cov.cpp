// Code-path counters. Linked into both workers; the counters exist only when the component was compiled with
// -fsanitize-coverage=trace-pc-guard,pc-table (worker_cov, and worker_cmp with trace-cmp as well). Edge numbers are positions in the component's own table.
#include <cstdint>
#include <cstdio>
#include <cstdlib>
extern "C" {
uint64_t* padloper_cov_counts = nullptr;
uint32_t padloper_cov_n = 0;
uint32_t* padloper_cov_hit = nullptr; // the edges whose counter is not zero
uint32_t padloper_cov_hits = 0;
#ifdef PADLOPER_COV
#ifdef PADLOPER_CMP
bool padloper_compared_on = false; // the values that the component's comparisons saw, the last ones in a ring
uint64_t padloper_compared_n = 0;
int64_t padloper_compared[4096][3];
#endif
static const uintptr_t* pcs = nullptr; static size_t npcs = 0;
void __sanitizer_cov_trace_pc_guard_init(uint32_t* a, uint32_t* b)
{
    if (a == b || *a) return;
    const uint32_t n = b - a;
    padloper_cov_counts = static_cast<uint64_t*>(realloc(padloper_cov_counts, (padloper_cov_n + n) * 8));
    padloper_cov_hit = static_cast<uint32_t*>(realloc(padloper_cov_hit, (padloper_cov_n + n) * 4));
    for (uint32_t i = 0; i < n; ++i) { padloper_cov_counts[padloper_cov_n + i] = 0; a[i] = padloper_cov_n + i + 1; }
    padloper_cov_n += n;
}
void __sanitizer_cov_trace_pc_guard(uint32_t* g) { const uint32_t e = *g - 1; if (!padloper_cov_counts[e]++) padloper_cov_hit[padloper_cov_hits++] = e; }
void __sanitizer_cov_pcs_init(const uintptr_t* a, const uintptr_t* b) { pcs = a; npcs = (b - a) / 2; }
#ifdef PADLOPER_CMP
static inline void compared(const void* at, int64_t a, int64_t b)
{
    if (__builtin_expect(!padloper_compared_on, 1)) return;
    int64_t* x = padloper_compared[padloper_compared_n++ % 4096]; x[0] = reinterpret_cast<int64_t>(at); x[1] = a; x[2] = b;
}
#define COMPARED(NAME, TYPE) void __sanitizer_cov_trace_##NAME(TYPE a, TYPE b) { compared(__builtin_return_address(0), a, b); }
COMPARED(cmp1, int8_t) COMPARED(cmp2, int16_t) COMPARED(cmp4, int32_t) COMPARED(cmp8, int64_t)
COMPARED(const_cmp1, int8_t) COMPARED(const_cmp2, int16_t) COMPARED(const_cmp4, int32_t) COMPARED(const_cmp8, int64_t)
void __sanitizer_cov_trace_switch(int64_t v, const int64_t* cases)
{
    if (padloper_compared_on) for (int64_t i = 0; i < cases[0] && i < 32; ++i) compared(__builtin_return_address(0), v, cases[2 + i]);
}
#endif
// PADLOPER_EDGES=1 worker_cov prints the address of each edge, in their order.
__attribute__((constructor(65535))) static void dump() { if (getenv("PADLOPER_EDGES")) { for (size_t i = 0; i < npcs; ++i) printf("0x%lx\n", (unsigned long)pcs[2 * i]); fflush(stdout); _Exit(0); } }
#endif
}
