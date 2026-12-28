// Code-path counters. Linked into both workers; the counters exist only when the component was compiled with
// -fsanitize-coverage=trace-pc-guard,pc-table (worker_cov). Edge numbers are positions in the component's own table.
#include <cstdint>
#include <cstdio>
#include <cstdlib>
extern "C" {
uint64_t* padloper_cov_counts = nullptr;
uint32_t padloper_cov_n = 0;
uint32_t* padloper_cov_hit = nullptr; // the edges whose counter is not zero
uint32_t padloper_cov_hits = 0;
#ifdef PADLOPER_COV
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
// PADLOPER_EDGES=1 worker_cov prints the address of each edge, in their order.
__attribute__((constructor(65535))) static void dump() { if (getenv("PADLOPER_EDGES")) { for (size_t i = 0; i < npcs; ++i) printf("0x%lx\n", (unsigned long)pcs[2 * i]); fflush(stdout); _Exit(0); } }
#endif
}
