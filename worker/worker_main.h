#pragma once
// The worker: program expansion, counting, forking, answers. Nothing here knows a component.
// An adapter defines a struct derived from padloper::Component and ends with PADLOPER_MAIN(ItsType).

#include "json.h"
#include "part.h"

#include <algorithm>
#include <array>
#include <cerrno>
#include <climits>
#include <csignal>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <ctime>
#include <fcntl.h>
#include <iostream>
#include <linux/perf_event.h>
#include <malloc.h>
#include <map>
#include <new>
#include <optional>
#include <poll.h>
#include <set>
#include <span>
#include <string>
#include <string_view>
#include <sys/ioctl.h>
#include <sys/mman.h>
#include <sys/stat.h>
#include <sys/personality.h>
#include <sys/prctl.h>
#include <sys/resource.h>
#include <sys/rseq.h>
#include <sys/socket.h>
#include <sys/syscall.h>
#include <sys/wait.h>
#include <unistd.h>
#include <utility>
#include <vector>
#include <x86intrin.h>

namespace padloper {
using i64 = int64_t;
using u64 = uint64_t;

// ---------------------------------------------------------------- allocations
inline u64 g_allocs{0};
inline i64 g_live{0}, g_peak{0}, g_step_peak{0};
inline u64 g_seed{0}; // of what the component draws at random
// worker_full is the same worker, except that it also says how long the dearest calls ran and how much memory they moved. What it adds is left out of the
// others when they are compiled, because even an instruction more in the allocator would change every cost.
#ifdef PADLOPER_FULL
inline u64 g_got{0};
inline void note_alloc(i64 size) { g_got += size; ++g_allocs; g_live += size; if (g_live > g_peak) g_peak = g_live; }
#else
inline void note_alloc(i64 size) { ++g_allocs; g_live += size; if (g_live > g_peak) g_peak = g_live; }
#endif

// What changes the list of large pieces lies in a section of its own: a run that is over its limit does not end in the middle of it (watch.h).
// Told apart by address, because one instruction more here would be part of every measured cost.
#define PADLOPER_WHOLE __attribute__((noinline, section("padloper_whole")))

// Large pieces come from memory that all programs of a worker share, one after the other. Fresh pages for every program
// would cost more than most programs, and workers queue for them in the kernel.
struct Large {
    static constexpr size_t SIZE = size_t{16} << 20, LEAST = size_t{128} << 10, PAGE = 4096;
    static constexpr uintptr_t BASE = 0x7ffff8000000; // in the gap that Linux leaves for the stack: above every other one
    struct Piece { u64 at, end; };
    Piece used[64]; // by address
    int n{0};
    u64 mapped{0};
    bool open{false}, shared{true};
    static char* base() { return reinterpret_cast<char*>(BASE); }
    static void map()
    {
        if (mmap(base(), SIZE, PROT_READ | PROT_WRITE, MAP_SHARED | MAP_ANONYMOUS | MAP_FIXED_NOREPLACE, -1, 0) != base()) abort();
    }
    PADLOPER_WHOLE void* take(size_t size)
    {
        if (!open || size > SIZE || n == 64) return nullptr;
        size = (size + PAGE - 1) & ~(PAGE - 1);
        u64 at = 0; int i = 0;
        while (i < n && used[i].at - at < size) at = used[i++].end;
        if (SIZE - at < size) return nullptr;
        for (int j = n++; j > i; --j) used[j] = used[j - 1];
        used[i] = {at, at + size};
        if (shared && at + size > mapped) { madvise(base() + mapped, at + size - mapped, MADV_POPULATE_READ); mapped = at + size; } // many pages at a time
        return base() + at;
    }
    int find(const void* p) const { int i = 0; while (base() + used[i].at != p) if (++i == n) abort(); return i; }
    size_t size(const void* p) const { const Piece& b = used[find(p)]; return b.end - b.at; }
    PADLOPER_WHOLE void give(const void* p) { for (int i = find(p); i + 1 < n; ++i) used[i] = used[i + 1]; --n; }
    // Before the process is copied its pieces become its own, at the same addresses.
    PADLOPER_WHOLE void keep()
    {
        if (!open || !shared) return;
        shared = false;
        char* own = static_cast<char*>(mmap(nullptr, SIZE, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0));
        if (own == MAP_FAILED) abort();
        for (int i = 0; i < n; ++i) memcpy(own + used[i].at, base() + used[i].at, used[i].end - used[i].at);
        if (mremap(own, SIZE, SIZE, MREMAP_MAYMOVE | MREMAP_FIXED, base()) != base()) abort();
    }
};
inline Large g_large;
inline i64 heap_size(void* p) { return uintptr_t(p) >= Large::BASE ? g_large.size(p) : malloc_usable_size(p); }

#ifdef PADLOPER_FULL
} // namespace padloper
#include "places.h"
namespace padloper {
#endif
// ---------------------------------------------------------------- counters (this thread only)
struct Counter {
    int fd{-1};
    perf_event_mmap_page* pg{nullptr};
    bool clock{false}; // a component with threads of its own (PADLOPER_REAL): nanoseconds instead of instructions, because a counter is for one thread, and
                       // reading it without the kernel is not always allowed in a process that has several
    void* map{MAP_FAILED};
    static int open(uint32_t type, u64 config, bool user, bool kernel, bool inherit)
    {
        perf_event_attr a{};
        a.type = type; a.size = sizeof(a); a.config = config;
        a.exclude_user = !user; a.exclude_kernel = !kernel; a.exclude_hv = 1; a.inherit = inherit;
        return syscall(__NR_perf_event_open, &a, 0, -1, -1, 0);
    }
    void drop() { if (map != MAP_FAILED) munmap(map, 4096); if (fd >= 0) close(fd); fd = -1; pg = nullptr; map = MAP_FAILED; } // a page that stays mapped keeps the counter going
    void init(uint32_t type, u64 config, bool user, bool kernel)
    {
        drop();
        static const bool threads = getenv("PADLOPER_REAL");
        if (threads) { clock = type == PERF_TYPE_HARDWARE && user; return; } // see below
        fd = open(type, config, user, kernel, false);
        if (fd < 0) return;
        map = mmap(nullptr, 4096, PROT_READ, MAP_SHARED, fd, 0);
        if (map != MAP_FAILED && static_cast<perf_event_mmap_page*>(map)->cap_user_rdpmc) pg = static_cast<perf_event_mmap_page*>(map);
    }
    // tries: how often the kernel's page changed while reading, plus one; at least `atleast`.
    __attribute__((always_inline)) u64 read(u64 atleast, u64& tries) const
    {
        tries = 0;
        if (pg) {
            uint32_t seq, idx; i64 v;
            do {
                seq = __atomic_load_n(&pg->lock, __ATOMIC_ACQUIRE);
                idx = pg->index; v = pg->offset;
                if (idx) { _mm_lfence(); /* wait until earlier instructions are counted */ i64 c = __rdpmc(idx - 1); _mm_lfence(); int sh = 64 - pg->pmc_width; v += (c << sh) >> sh; }
                __atomic_signal_fence(__ATOMIC_SEQ_CST);
                ++tries;
            } while (__atomic_load_n(&pg->lock, __ATOMIC_ACQUIRE) != seq || tries < atleast);
            if (idx) return v;
        }
        u64 v = 0;
        if (clock) { timespec t; clock_gettime(CLOCK_MONOTONIC, &t); return t.tv_sec * u64{1000000000} + t.tv_nsec; }
        if (fd < 0 || ::read(fd, &v, sizeof v) != sizeof v) return 0;
        return v;
    }
    __attribute__((always_inline)) u64 read() const { u64 t; return read(1, t); }
    // Nanoseconds this thread has run, without the time others had its CPU, and without entering the kernel.
    __attribute__((always_inline)) u64 ns() const
    {
#ifdef PADLOPER_FULL
        // For components whose calls wait for a disk or for other threads: with PADLOPER_WALL set, all time that goes by.
        static const bool wall = getenv("PADLOPER_WALL");
        if (wall) { timespec t; clock_gettime(CLOCK_MONOTONIC, &t); return t.tv_sec * u64{1000000000} + t.tv_nsec; }
#endif
        if (!pg || !pg->cap_user_time) { timespec t; clock_gettime(CLOCK_THREAD_CPUTIME_ID, &t); return t.tv_sec * u64{1000000000} + t.tv_nsec; }
        uint32_t seq; u64 v;
        do {
            seq = __atomic_load_n(&pg->lock, __ATOMIC_ACQUIRE);
            _mm_lfence(); const u64 c = __rdtsc(); _mm_lfence();
            v = pg->time_enabled + pg->time_offset + u64((__uint128_t(c) * pg->time_mult) >> pg->time_shift);
            __atomic_signal_fence(__ATOMIC_SEQ_CST);
        } while (__atomic_load_n(&pg->lock, __ATOMIC_ACQUIRE) != seq);
        return v;
    }
};

struct Cost {
    u64 ins{0}, kins{0}, l2{0}, allocs{0}, peak{0};
    u64 most{0}; // of calls that were made many times inside another and are booked as one: the instructions of the dearest
#ifdef PADLOPER_FULL
    u64 ns{0}, got{0}, freed{0}, alloc_ins{0}, times{0}; // times: how often a part of a call began
    void operator+=(const Cost& o) { ins += o.ins; kins += o.kins; l2 += o.l2; allocs += o.allocs; ns += o.ns; got += o.got; freed += o.freed; alloc_ins += o.alloc_ins; times += o.times; }
#endif
};

// The instructions inside the allocator, together with what the worker itself does there for every piece.
#ifdef PADLOPER_FULL
struct Inside {
    static inline const Counter* by{nullptr}; // null: not counted now
    static inline u64 sum{0}, base{0}, times{0}, around{0}; // `around`: what counting once adds to the call
    template <typename F> __attribute__((always_inline)) static auto count(F&& f)
    {
        struct Back { const Counter* c{std::exchange(by, nullptr)}; u64 from{c->read()}; ~Back() { const u64 v = c->read() - from; sum += v > base ? v - base : 0; ++times; by = c; } } back;
        return f();
    }
};
// Which pieces that are alive were made inside a measured call, one bit for each 16 bytes of address; the rest was made outside. Only for
// programs that ask, because it takes time in every allocation.
struct Marks {
    static constexpr int SPACE = 47; // bits of an address
    static inline bool on{false}; static inline const u64* within{nullptr}; static inline int own{0}; static inline i64 inside{0}, back{0}; // `within`: not 0 while a call is measured
    static inline u64 *made{nullptr}, *mine{nullptr};
    // Only an empty component can be followed from the start. From then on the marks stay on, also in the copies of a state; where something ran
    // without them nobody knows any more whose the pieces are, and nothing is told.
    static inline bool started{false}, broken{false};
    static void ask(bool any, bool most, bool ran, const u64& running, const int& payer, const u64* changes)
    {
        const auto map = [] { void* p = mmap(nullptr, size_t{1} << (SPACE - 4 - 3), PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANONYMOUS | MAP_NORESERVE, -1, 0); return p == MAP_FAILED ? nullptr : static_cast<u64*>(p); };
        if (!any) broken |= started || ran;
        else if (!broken && !std::exchange(started, true)) { made = map(); mine = map(); within = &running; part = &payer; turns = changes; broken = !made || !mine; }
        on = any && !broken; peaks = on && most; plain = on && !most;
    }
    static bool flip(u64* bits, uintptr_t p) { u64& x = bits[p >> 10]; const u64 b = u64{1} << (p >> 4 & 63); x ^= b; return x & b; }
    static bool has(const u64* bits, uintptr_t p) { return bits[p >> 10] >> (p >> 4 & 63) & 1; }
    static void add(const void* q, i64 size) { const auto p = uintptr_t(q); if (!p || !*within) return; flip(made, p); inside += size; if (own) { flip(mine, p); back += size; } }
    static void take(const void* q, i64 size) { const auto p = uintptr_t(q); if (!p || !has(made, p)) return; flip(made, p); inside -= size; if (has(mine, p)) { flip(mine, p); back -= size; } }
    // The most that the component itself has made and not given back: since an execution began, in one measurement, and in one turn of a part. Who
    // pays is read from the meter when a piece comes or goes, so that nothing is added to what is measured.
    static inline bool peaks{false}, plain{false}; static inline const int* part{nullptr}; static inline const u64* turns{nullptr};
    static inline i64 begun{0}, high{0}, low{0}, top{0}, since{0}, each[128]{}; static inline int was{-1}; static inline u64 turned{0};
    static i64 now() { return inside - back; }
    static void turn() { if (const u64 t = turns[0] + turns[1]; *part != was || t != turned) { was = *part; turned = t; since = now(); } }
    static void raise() { const i64 v = now(); high = std::max(high, v); top = std::max(top, v); if (was >= 0) each[was] = std::max(each[was], v - since); }
    static void execution() { begun = high = now(); }
    static void measurement() { low = top = since = now(); was = -1; turned = 0; }
};
// All that an allocation does only for programs that ask, behind one question: everything that stands in the allocation functions themselves
// is counted in every call that allocates, and makes them too large to be built into operator delete.
struct More {
    static inline bool on{false};
    static void set() { on = Inside::by || Marks::on; }
    // `gone`: the piece that f gives back; `n`: what it takes.
    template <typename F> __attribute__((noinline)) static auto ask(F&& f, void* gone, size_t n)
    {
        struct Back { Back() { on = false; } ~Back() { on = true; } } back; // f comes here again
        if (Marks::plain) return marked<false>(f, gone, n);
        if (Marks::peaks) return marked<true>(f, gone, n); // behind the other one, which so costs nothing more
        return Inside::count(f);
    }
    template <bool PEAKS, typename F> __attribute__((noinline)) static auto marked(F& f, void* gone, size_t n)
    {
        if constexpr (PEAKS) Marks::turn();
        if (gone) Marks::take(gone, heap_size(gone));
        const auto all = [&] { if (Inside::by) return Inside::count(f); return f(); };
        if constexpr (std::is_void_v<decltype(f())>) all(); else { void* const p = all(); if (void* const q = p ? p : n ? gone : nullptr) { Marks::add(q, heap_size(q)); if constexpr (PEAKS) Marks::raise(); } return p; }
    }
};
#define PADLOPER_MORE(gone, n, call) if (padloper::More::on) [[unlikely]] return padloper::More::ask([&] { return call; }, gone, n)
// What an adapter does for itself inside a measured call, in a callback for example: what it allocates as long as one of these lives is not the component's.
struct OwnWork { OwnWork() { ++Marks::own; } ~OwnWork() { --Marks::own; } };
#define PADLOPER_IF_FULL(...) __VA_ARGS__
#define PADLOPER_OWN(call, peak, all, mine) if (Marks::peaks) own(call, peak, all, mine);
#else
#define PADLOPER_MORE(gone, n, call)
#define PADLOPER_IF_FULL(...)
#define PADLOPER_OWN(call, peak, all, mine)
struct OwnWork { OwnWork() {} };
#endif

struct Meter {
    Counter ins, kins, l2;
    u64 base{0}, again{0}, atleast{1};   // counting overhead: of an empty measurement, and of one repeated counter read
    Cost last;     // cost of the current call (sum of its measured parts)
    std::vector<std::pair<int, Cost>> follow; // calls that the component always makes right before or after this one
    u64 now{0};    // the instruction counter when it was last read
    u64 begun{0};  // the same when the measurement that is running began, a little too early; 0: none
    int doing{-1}; // the follow-up call that is running
    Cost main;     // what the call itself had cost before it
    u64 beside{0}; // instructions between the measurements: the adapter's own work
    // Parts of the measured call that have names of their own. From into(call) on, what runs belongs to that call, from into(-1) on to
    // the measured call itself again. Nothing here may allocate: the component is in the middle of its work.
    static constexpr int NAMES = 128;
    int part{-1}, parted{0}; int order[NAMES]; Cost each[NAMES]; bool open_part[NAMES]{};
    Cost since;             // the counters when the part that runs now began; `peak`: the heap then
    i64 top_live{0};        // highest heap before that
    struct Turn { u64 from_call{0}, from_part{0}, inside{0}, ns{0}; }; // what a change of the payer adds to the call, and to a part
    Turn turn[4], cost;     // by the counters that are open, and for those of now
    u64 turns[2]{};         // how often it changed: from the call itself, from a part
    i64 level{0}, high{0}; // heap that the component holds now and at most, compared to the begin of the call
    u64 together{0};       // instructions of the call that is measured, with its parts
    struct Top { u64 peak{0}, ins{0}; }; // of the calls inside this one the run with the largest peak of its own, with the instructions of its parts
    Top tops[NAMES]; int topped[NAMES], n_topped{0}; bool has_top[NAMES]{};
    void top(int call, u64 peak, u64 all)
    {
        Top& t = tops[call];
        if (!std::exchange(has_top[call], true)) { topped[n_topped++] = call; t = {peak, all}; } else if (peak > t.peak || (peak == t.peak && all > t.ins)) t = {peak, all};
    }
#ifdef PADLOPER_FULL
    bool inside{false};    // count the instructions of the allocator; the time is worth nothing then
    u64 empty{0};          // nanoseconds of an empty measurement
#endif
    // Counters belong to one process: every copy opens its own.
    void open(bool kernel, bool cache)
    {
        ins.init(PERF_TYPE_HARDWARE, PERF_COUNT_HW_INSTRUCTIONS, true, false);
        kins.drop(); l2.drop();
        if (kernel) kins.init(PERF_TYPE_HARDWARE, PERF_COUNT_HW_INSTRUCTIONS, false, true);
        if (cache) l2.init(PERF_TYPE_HARDWARE, PERF_COUNT_HW_CACHE_MISSES, true, false); // the kernel knows the event of the processor; stays 0 if there is none
        cost = turn[kernel + 2 * cache];
        now = ins.read();
    }
    void calibrate()
    {
        open(false, false);
        auto lowest = [&] { u64 v = ~u64{0}; for (int i = 0; i < 50; ++i) { begin(); run([] {}); v = std::min(v, last.ins); } return v; };
        base = again = 0; atleast = 1; const u64 one = lowest(); atleast = 2; const u64 two = lowest();
        atleast = 1; base = one; again = two - one;
#ifdef PADLOPER_FULL
        u64 least = ~u64{0}, none = least, around = least; empty = Inside::base = Inside::around = 0;
        for (int i = 0; i < 50; ++i) {
            begin(); run([] {}); least = std::min(least, last.ns);
            Inside::sum = 0; inside = true; begin(); run([] { More::ask([] {}, nullptr, 0); }); inside = false;
            none = std::min(none, Inside::sum); around = std::min(around, last.ins);
        }
        empty = least; Inside::base = none; Inside::around = around;
#endif
        for (int with = 0; with < 4; ++with) {
            open(with & 1, with & 2); u64 part_of = ~u64{0}, pair = part_of, three = part_of;
            for (int i = 0; i < 50; ++i) {
                begin(); run([&] { into(0); into(-1); }); pair = std::min(pair, last.ins + follow[0].second.ins); part_of = std::min(part_of, follow[0].second.ins);
                begin(); run([&] { into(0); into(1); into(-1); }); three = std::min(three, last.ins + follow[0].second.ins + follow[1].second.ins);
            }
            turn[with] = {2 * pair - three, three - pair, part_of, 0};
#ifdef PADLOPER_FULL
            u64 many = ~u64{0};
            for (int i = 0; i < 50; ++i) { begin(); run([&] { for (int j = 0; j < 100; ++j) { into(0); into(-1); } }); many = std::min(many, last.ns); }
            turn[with].ns = many / 200;
#endif
        }
        open(false, false);
        begin();
    }
    // Who pays from here on; returns who paid until now.
    __attribute__((noinline)) int into(int call)
    {
        const int was = part;
        if (!begun || call == was) return was;
        const u64 u = ins.read(); if (was >= 0) settle(u);
        if (call >= 0 && !open_part[call]) { open_part[call] = true; each[call] = {}; order[parted++] = call; }
        top_live = std::max(top_live, g_peak); g_peak = g_live;
        since.peak = g_live; since.allocs = g_allocs; ++turns[was >= 0]; part = call;
#ifdef PADLOPER_FULL
        if (call >= 0) ++each[call].times;
        since.got = g_got; since.alloc_ins = Inside::sum; since.ns = ins.ns();
        if (Places::n) Places::turn(call >= 0 ? call : doing);
#endif
        since.kins = kins.read(); since.l2 = l2.read(); since.ins = ins.read();
        return was;
    }
    void settle(u64 u)
    {
        Cost& c = each[part]; const u64 all = u - since.ins; c.ins += all > cost.inside ? all - cost.inside : 0;
        c.kins += kins.read() - since.kins; c.l2 += l2.read() - since.l2; c.allocs += g_allocs - since.allocs; c.peak = std::max<u64>(c.peak, g_peak - i64(since.peak));
#ifdef PADLOPER_FULL
        c.ns += ins.ns() - since.ns; c.got += g_got - since.got; c.freed += g_got - since.got - (g_live - i64(since.peak)); c.alloc_ins += Inside::sum - since.alloc_ins;
#endif
    }
    // The parts leave the cost of the call and get their own entries.
    void split(u64 u)
    {
        if (!parted) return;
        if (part >= 0) settle(u);
        part = -1; const auto less = [](u64& a, u64 b) { a -= std::min(a, b); };
        less(last.ins, turns[0] * cost.from_call + turns[1] * cost.from_part);
#ifdef PADLOPER_FULL
        less(last.ns, (turns[0] + turns[1]) * cost.ns);
#endif
        turns[0] = turns[1] = 0;
        for (int i = 0; i < parted; ++i) {
            const int call = order[i]; const Cost& c = each[call]; open_part[call] = false;
            less(last.ins, c.ins); less(last.kins, c.kins); less(last.l2, c.l2); less(last.allocs, c.allocs);
#ifdef PADLOPER_FULL
            less(last.ns, c.ns); less(last.got, c.got); less(last.freed, c.freed); less(last.alloc_ins, c.alloc_ins);
#endif
            follow.emplace_back(call, c);
        }
        parted = 0;
    }
    // What the part that runs now has cost so far, for a call that is stopped in the middle.
    u64 so_far(u64 count) const
    {
        if (part >= 0) return each[part].ins + (count > since.ins ? count - since.ins : 0);
        u64 rest = last.ins + count - begun; rest -= std::min(rest, turns[0] * cost.from_call + turns[1] * cost.from_part); for (int i = 0; i < parted; ++i) rest -= std::min(rest, each[order[i]].ins); return rest;
    }
#ifdef PADLOPER_FULL
    struct Own { u64 beside, peak, ins; }; // the component's own peak in the run that `tops` has, and the largest one of all runs
    static inline Own owns[NAMES]; // not in the meter itself: that lies on the stack, and what is measured would find its own place there moved
    // What split() writes down still counts as the component's work, so there has to be room for it before.
    __attribute__((noinline)) void ready(size_t n) { if (follow.capacity() < n + NAMES) follow.reserve(2 * n + NAMES); Marks::measurement(); }
    void own(int call, u64 peak, u64 all, u64 mine) // before top()
    {
        Own& x = owns[call]; const Top& t = tops[call]; const bool first = !has_top[call];
        if (first || peak > t.peak || (peak == t.peak && all > t.ins)) x.beside = mine;
        if (first || mine > x.peak || (mine == x.peak && all > x.ins)) x.peak = mine, x.ins = all;
    }
#endif
    void stop() { while (parted) open_part[order[--parted]] = false; part = -1; turns[0] = turns[1] = 0; }
    void begin()
    {
        last = {}; follow.clear(); level = high = 0; together = 0;
        while (n_topped) has_top[topped[--n_topped]] = false;
#ifdef PADLOPER_FULL
        if (Marks::peaks) Marks::execution();
#endif
    }
    i64 noted() const { return heap_size(const_cast<std::pair<int, Cost>*>(follow.data())); }
    // Measure exactly one call of the component. Everything else in exec() is adapter work and is not counted as cost.
    // What is only noted about it stands here: one value more that count() has to keep would shift what it measures by an instruction.
    template <typename F> void run(F&& f)
    {
        const i64 before = g_live; [[maybe_unused]] const i64 list = noted(); const u64 ins0 = last.ins, peak0 = std::exchange(last.peak, 0); const size_t n = follow.size();
#ifdef PADLOPER_FULL
        if (Marks::peaks) ready(n);
#endif
        count(f);
#ifndef PADLOPER_FULL
        high = std::max(high, level + i64(last.peak)); level += g_live - before - (noted() - list); // without what the list of the calls in it has grown by
#endif
        together += last.ins - ins0; last.peak = std::max(last.peak, peak0);
        for (size_t i = n; i < follow.size(); ++i) { const auto& [call, c] = follow[i]; together += c.ins; PADLOPER_OWN(call, c.peak, c.ins, std::exchange(Marks::each[call], 0)) top(call, c.peak, c.ins); }
    }
    template <typename F> __attribute__((noinline)) void count(F& f)
    {
        const i64 live0 = g_live; g_peak = top_live = g_live; const u64 a0 = g_allocs;
#ifdef PADLOPER_FULL
        if (Places::n) Places::turn(doing);
#endif
        begun = ins.read(); beside += begun - now;
        const u64 k0 = kins.read(), l0 = l2.read(), u0 = ins.read();
#ifdef PADLOPER_FULL
        const u64 got0 = g_got, i0 = Inside::sum, n0 = Inside::times; Inside::by = inside ? &ins : nullptr; More::set(); const u64 t0 = ins.ns();
#endif
        f();
#ifdef PADLOPER_FULL
        const u64 t1 = ins.ns(); Inside::by = nullptr; More::set();
        if (Places::n) Places::turn(Places::NOBODY);
        last.ns += t1 - t0 > empty ? t1 - t0 - empty : 0; last.got += g_got - got0; last.freed += g_got - got0 - (g_live - live0); last.alloc_ins += Inside::sum - i0;
        high = std::max(high, level + std::max(g_peak, top_live) - live0); level += g_live - live0;
#endif
        u64 tries; const u64 u1 = now = ins.read(atleast, tries), l1 = l2.read(), k1 = kins.read();
        const i64 at_end = g_peak; g_peak = std::max(g_peak, top_live);
        u64 over = base + (tries > 1 ? tries - 1 : 0) * again;
#ifdef PADLOPER_FULL
        over += (Inside::times - n0) * Inside::around;
#endif
        last.ins += u1 - u0 > over ? u1 - u0 - over : 0;
        last.kins += k1 - k0; last.l2 += l1 - l0; last.allocs += g_allocs - a0;
        last.peak = std::max<u64>(last.peak, g_peak - live0); g_step_peak = std::max(g_step_peak, g_peak);
        if (parted) { g_peak = at_end; split(u1); }
        begun = 0;
    }
    // Measure a follow-up call that the component always makes; it is booked under its own name.
    template <typename F> void run_as(int call, F&& f) { const Cost keep = main = last; last = {}; together = 0; doing = call; run(f); doing = -1; PADLOPER_OWN(call, last.peak, together, Marks::top - Marks::low) top(call, last.peak, together); follow.emplace_back(call, last); last = keep; }
};

inline Meter* g_meter{nullptr};

// The heap of all states that a keeper holds, and of all copies that run at a time, each at most so much. A copy counts with the heap of
// its state; where calls need more than that again, PADLOPER_HEAP says fewer GiB. A worker without a keeper then has a quarter of it for its
// copies and keeps only its newest state, because many of them run at a time.
// PADLOPER_ROOM says how many MiB of the unit's memory are this worker's or keeper's share.
inline size_t most_heap(bool keeper)
{
    static const char* const e = getenv("PADLOPER_HEAP"); static const char* const r = getenv("PADLOPER_ROOM"); static const size_t n = size_t(e ? atoi(e) : 8) << 30;
    const size_t own = e && !keeper ? n / 4 : n; return r ? std::min(own, size_t(atoll(r)) << 20) : own;
}

// The memory limit of the unit (cgroup) that this process runs in, the tightest one on the way up. Nothing here may touch the heap.
struct Unit
{
    static inline int now{-1}, stat{-1}; static inline i64 most{0};
    static i64 number(const char* path) { char b[64]{}; const int fd = open(path, O_RDONLY | O_CLOEXEC); if (fd < 0) return 0; const ssize_t n = ::read(fd, b, sizeof b - 1); ::close(fd); return n > 0 ? atoll(b) : 0; } // "max": 0
    static void find()
    {
        static char b[4096]; const int fd = open("/proc/self/cgroup", O_RDONLY | O_CLOEXEC); if (fd < 0) return;
        const ssize_t n = ::read(fd, b, sizeof b - 1); ::close(fd); char* at = n > 0 ? strstr(b, "0::/") : nullptr; if (!at) return;
        at += 3; if (char* end = strchr(at, '\n')) *end = 0;
        while (true) {
            static char path[5000]; const auto file = [&](const char* name) { snprintf(path, sizeof path, "/sys/fs/cgroup%s/%s", at, name); return path; };
            if (const i64 v = number(file("memory.max")); v > 0 && (!most || v < most)) {
                if (now >= 0) { ::close(now); ::close(stat); }
                most = v; now = open(file("memory.current"), O_RDONLY | O_CLOEXEC); stat = open(file("memory.stat"), O_RDONLY | O_CLOEXEC);
            }
            char* const slash = strrchr(at, '/'); if (!slash || slash == at) break; *slash = 0;
        }
    }
    /** What is left of it; what the kernel can take back from files does not count as used. */
    static i64 left()
    {
        if (now < 0 || stat < 0) return INT64_MAX;
        char a[32]{}, b[8192]; const ssize_t n = pread(now, a, sizeof a - 1, 0), k = pread(stat, b, sizeof b - 1, 0); if (n <= 0 || k <= 0) return INT64_MAX;
        b[k] = 0; const char* const f = strstr(b, "\ninactive_file "); return most - atoll(a) + (f ? atoll(f + 15) : 0);
    }
    static bool scarce() { return left() < most / 12; }
};

// The program that runs, as it was asked for: an adapter that sees something it did not expect can write it down.
struct Asked {
    std::string_view steps, tries; i64 which{-1}; // the line; the line with the tries if they came later; the number of the try
    void write_down(const char* why) const
    {
        const auto line = [](std::string_view s) { while (!s.empty() && s.back() == '\n') s.remove_suffix(1); return s; };
        const auto a = line(steps), b = line(tries);
        fprintf(stderr, "SEEN %s; seed %llu; try %lld of the program\nSEEN %.*s\n", why, (unsigned long long)g_seed, (long long)which, int(a.size()), a.data());
        if (!b.empty()) fprintf(stderr, "SEEN %.*s\n", int(b.size()), b.data());
    }
};
inline Asked g_asked;

// ---------------------------------------------------------------- what an adapter implements
struct Arg {
    std::string name, kind, of;           // kind: id | int | choice | list
    i64 lo{0}, hi{0}, max_len{0};
    std::vector<std::string> options;
};
struct Call { std::string name; std::vector<std::string> trigger; std::vector<Arg> args; bool automatic{false}, finish{false}; }; // finish: it carries out what the others only write down
struct MeterDef { std::string name; i64 max{-1}; };  // -1: no fixed limit
// What bringing the calls about costs, beside what the searches divide by: it is listed, and never added to that.
struct Price {
    std::string name;
    bool assumed{false}; // it stands for an amount that is assumed, so loops that pay it come after the others
    std::string payer;   // whoever pays it is listed apart, under this name
    i64 ins{0};          // each of it costs the component so many instructions more, which no call shows
    std::string what;    // and those are for this
};
struct Schema {
    std::string component;
    std::vector<Call> calls;
    std::vector<std::pair<std::string, i64>> limits;
    std::vector<MeterDef> meters;
    std::vector<std::string> excluded, choices;
    std::vector<std::string> on; // options of a whole run that the environment has set; the programs do not show them
    std::string sent{"units"}; i64 speed{10'000'000}; // what the searches divide by, and how much of it can come in a second
    std::vector<Price> prices;
    std::vector<std::pair<std::string, i64>> triggers; // who outside can bring calls about, and the least seconds from one time to the next; 0: as often as they like
    std::vector<i64> waits{60, 24 * 3600};             // saved programs wait no longer than the first of these with which they cost as much
    struct Taken { std::string call, arg; std::vector<std::string> made_by; };
    std::vector<Taken> taken; // arguments, lists of numbers, whose values programs of these other components make
};
struct Values { std::vector<i64> v; std::vector<std::vector<i64>> lists; };  // both indexed by argument position

struct Mix {  // order-dependent 64-bit mixer
    u64 h{0x9e3779b97f4a7c15ULL};
    static u64 mix(u64 x) { x ^= x >> 30; x *= 0xbf58476d1ce4e5b9ULL; x ^= x >> 27; x *= 0x94d049bb133111ebULL; return x ^ (x >> 31); }
    Mix& operator<<(u64 v) { h = mix(h + 0x9e3779b97f4a7c15ULL + v * 0xff51afd7ed558ccdULL); return *this; }
};

// How much of its own limits a call asked for, and in each step of the program all its calls. Not on the heap, where it would move
// what the component allocates.
struct Use { const char* limit; i64 used, floor, of, most; };
struct Uses {
    std::array<Use, 12> all; size_t n;
    Use* find(const char* limit) { for (size_t i = 0; i < n; ++i) if (!strcmp(all[i].limit, limit)) return &all[i]; return nullptr; }
    void add(const Use& u) { if (n == all.size()) { fprintf(stderr, "too many limits\n"); abort(); } all[n++] = u; }
};
inline Uses g_use; // of the call that runs

using Amounts = std::array<i64, 4>; // one for each price of the schema
struct Component {
    virtual ~Component() = default;
    // exec() says how far the call goes toward a limit that the schema names: the level `used` between `floor` and `of`. It may be
    // above `of`: so much was asked for, and the call was refused or cut down. Of several in one call the largest counts.
    static void use(const char* limit, i64 used, i64 floor, i64 of) { if (Use* u = g_use.find(limit)) { if (used > u->used) *u = {limit, used, floor, of, used}; } else g_use.add({limit, used, floor, of, used}); }
    // What it takes to have this call made once. Every call has its price, also the internal ones: the least that leads to it.
    i64 sent{0};   // what the searches divide by
    i64 waited{0}; // microseconds
    Amounts paid{};   // the prices of the schema, in their order; below 0 if something comes back
    // Calls so far that would not have been made in the state they met, whatever comes from outside.
    i64 odd{0};
    // Fixes what the component draws at random, by g_seed. Called before a component is made.
    static void random() {}
    // With "make":true in the program the answer has `made`: what the calls made that arguments of other components take, with what it
    // cost here and what it takes of `sent`. Static, so that nothing of the component lies elsewhere for it.
    struct Made { i64 ins, sent; };
    static inline bool making{false};
    static inline std::map<std::vector<i64>, Made> made;
    static void tell_made(std::vector<i64> value, i64 ins, i64 sent) { Made& x = made.try_emplace(std::move(value), Made{ins, sent}).first->second; x.ins = std::max(x.ins, ins); }
    // The program goes on with another call than the one before.
    virtual void other_call() {}
    int last_call{-1};
    bool refused{false}; // the component refused as a whole what this call handed in; the call was made all the same, exec() returns true
    // Run call number `call` (schema order). Return false if it is not valid now (skipped). Use m.run() around the call that is measured.
    virtual bool exec(int call, const Values& a, Meter& m, i64& ret) = 0;
    virtual void meters(std::vector<i64>& out) = 0;              // schema order
    // What the component does by itself after `seconds` have gone by. Each measured call goes through m, as in exec().
    virtual void pass(i64, Meter&) {}
    // Exact visible state, and the same without object numbers and absolute time. Must not change the component
    // (use in_copy() if the inspecting calls do lazy work).
    virtual void digest(u64& exact, u64& shape) = 0;
};

} // namespace padloper
#include "watch.h"
namespace padloper {
// ---------------------------------------------------------------- copies of the process
struct Pages {  // a growing buffer outside the heap
    size_t cap{1 << 20}, n{0};
    char* p{static_cast<char*>(mmap(nullptr, cap, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0))};
    void room(size_t k) { while (cap - n < k) { p = static_cast<char*>(mremap(p, cap, cap * 2, MREMAP_MAYMOVE)); if (p == MAP_FAILED) abort(); cap *= 2; } }
    void add(const char* s, size_t k) { room(k); memcpy(p + n, s, k); n += k; }
    bool fill(int fd) { room(65536); ssize_t k; do k = ::read(fd, p + n, cap - n); while (k < 0 && errno == EINTR); if (k > 0) n += k; return k > 0; }
};

// Put a large heap on large pages, so that copying the process does not take longer than what the copy does.
inline char* const g_heap{static_cast<char*>(sbrk(0))};
inline void few_pages()
{
    static constexpr uintptr_t HUGE = uintptr_t{2} << 20;
    const uintptr_t from = (uintptr_t(g_heap) + HUGE - 1) & ~(HUGE - 1), to = uintptr_t(sbrk(0)) & ~(HUGE - 1);
    // one by one: the heap of a copy is in two pieces, and the kernel refuses all of it if one large page lies in both; without them everything is only slower
    if (to > from + 32 * HUGE) for (uintptr_t at = from; at < to; at += HUGE) madvise(reinterpret_cast<void*>(at), HUGE, 25 /* MADV_COLLAPSE */);
}
inline void send(int fd, const char* p, size_t n) { while (n) { const ssize_t w = write(fd, p, n); if (w <= 0) _exit(1); p += w; n -= w; } }
inline pid_t copy() // a fork that does not outlive its parent
{
    g_large.keep();
    const pid_t me = getpid(), pid = fork();
    if (pid < 0) abort();
    if (pid == 0) { prctl(PR_SET_PDEATHSIG, SIGKILL); if (getppid() != me) _exit(1); }
    return pid;
}
inline bool cpu_free()
{
    static const int all = sysconf(_SC_NPROCESSORS_ONLN);
    char b[64]{}; const int fd = open("/proc/loadavg", O_RDONLY); if (fd < 0) return false;
    const ssize_t n = ::read(fd, b, sizeof b - 1); close(fd);
    int running = all; return n > 0 && sscanf(b, "%*s %*s %*s %d/", &running) == 1 && running < all;
}

// Run f in a throwaway copy of the process and bring back two numbers.
template <typename F> void in_copy(F&& f, u64& a, u64& b)
{
    int p[2]; u64 r[2] = {0, 0};
    if (pipe(p)) abort();
    g_large.keep();
    pid_t pid = fork();
    if (pid == 0) { close(p[0]); f(r[0], r[1]); if (write(p[1], r, sizeof r) != sizeof r) _exit(1); _exit(0); }
    close(p[1]);
    size_t got = 0; ssize_t n;
    while (got < sizeof r && (n = ::read(p[0], reinterpret_cast<char*>(r) + got, sizeof r - got)) > 0) got += n;
    close(p[0]);
    int st; waitpid(pid, &st, 0);
    if (got != sizeof r) abort();
    a = r[0]; b = r[1];
}

// All memory that a program can change, as it was before the first one. Going back to it takes the place of a new copy of the
// process: static and thread-local data, the heap and the component on it are what they were, down to every address.
struct Before {
    struct Range { char* at; size_t size; const char* copy; };
    static constexpr size_t PAGE = 4096;
    static constexpr u64 OWN = u64{1} << 56, SWAPPED = u64{1} << 62; // bits in /proc/self/pagemap
    Range ranges[64]; int n{0};
    void* brk{nullptr};
    // Everything mapped now, private and writable, but the stack. What the worker maps later is its own.
    void take()
    {
        brk = sbrk(0);
        char maps[1 << 16]; size_t length = 0; const int fd = open("/proc/self/maps", O_RDONLY); if (fd < 0) abort();
        for (ssize_t k; (k = ::read(fd, maps + length, sizeof maps - length)) > 0;) length += k;
        ::close(fd); if (length == sizeof maps) abort();
        for (char *l = maps, *end; l < maps + length; l = end + 1) {
            end = static_cast<char*>(memchr(l, '\n', maps + length - l)); *end = 0;
            char *from, *to, mode[5]; if (sscanf(l, "%p-%p %4s", &from, &to, mode) != 3) abort();
            if (strcmp(mode, "rw-p") || strstr(l, "[stack]")) continue;
            if (n == 64) abort();
            char* c = static_cast<char*>(mmap(nullptr, to - from, PROT_READ | PROT_WRITE, MAP_SHARED | MAP_ANONYMOUS, -1, 0)); if (c == MAP_FAILED) abort();
            memcpy(c, from, to - from); ranges[n++] = {from, size_t(to - from), c};
        }
    }
    // In a copy of the process: put back the pages that are no longer shared with the parent.
    void restore(int pagemap) const
    {
        if (syscall(SYS_brk, brk) != long(brk)) abort();
        const u64 mapped = g_large.mapped;
        for (const Range& r : std::span(ranges, n)) {
            u64 pages[512];
            for (size_t done = 0; done < r.size;) {
                const size_t some = std::min(std::size(pages), (r.size - done) / PAGE);
                if (pread(pagemap, pages, some * 8, uintptr_t(r.at + done) / PAGE * 8) != ssize_t(some * 8)) abort();
                for (size_t i = 0; i < some; ++i, done += PAGE) if (pages[i] & (OWN | SWAPPED)) memcpy(r.at + done, r.copy + done, PAGE);
            }
        }
        g_large.mapped = mapped;
    }
};

// ---------------------------------------------------------------- code-path counters (worker_cov only)
extern "C" { extern u64* padloper_cov_counts; extern uint32_t padloper_cov_n; extern uint32_t* padloper_cov_hit; extern uint32_t padloper_cov_hits; }
#ifdef PADLOPER_CMP
extern "C" { extern bool padloper_compared_on; extern uint64_t padloper_compared_n; extern int64_t padloper_compared[4096][3]; }
#endif

// ---------------------------------------------------------------- programs
struct Val { i64 b{0}, r{0}, m{0}, s{0}, n{0}, e{0}; std::vector<i64> k, plain; bool is_plain{false}; };
struct Step { int call{-1}; i64 n{1}; bool rounds{false}; std::vector<Val> args; std::vector<Step> body; }; // rounds: each repeat is a round of its own
using Pairs = std::vector<std::pair<uint32_t, u64>>;
struct Program { std::vector<Step> steps; int from{-1}, to{-1}; i64 rounds{0}, pass{-1}, odd{-1}; std::vector<i64> looks; std::string digest{"end"}, cov{"none"}; i64 edge{-1}; bool all{true}; std::set<std::string, std::less<>> only; bool trace{false}, make{false}; uint32_t max_heap{0}; /* in pages: no program gets larger by it, so nothing else on the heap moves */ u64 max_ins{0}; std::vector<Program> tries;
#ifdef PADLOPER_CMP
    bool compared{false};
#endif
#ifdef PADLOPER_FULL
    bool inside{false}; std::vector<Places::Want> places;
#endif
    bool want(std::string_view k) const { return all || only.contains(k); }
    bool asked(std::string_view k) const { return !all && only.contains(k); } // for what takes time: only if it is named
    void counters(Meter& m) const
    {
#ifdef PADLOPER_FULL
        m.inside = inside;
#endif
        m.open(want("kins") || want("max_kins"), want("l2") || want("max_l2"));
    }
};

inline i64 shuffle(i64 x, i64 m, i64 seed)  // permutation of 0..m-1: 4-round Feistel with cycle walking
{
    int bits = 2; while ((i64{1} << bits) < m) bits += 2;
    const int h = bits / 2; const u64 mask = (u64{1} << h) - 1; u64 v = x;
    do { u64 l = v >> h, r = v & mask; for (int i = 0; i < 4; ++i) { u64 t = l ^ (Mix::mix(r + 0x9e3779b97f4a7c15ULL * (seed * 4 + i + 1)) & mask); l = r; r = t; } v = l << h | r; } while (v >= u64(m));
    return v;
}
inline i64 eval(const Val& v, const std::vector<i64>& idx, i64 round, i64 elem = 0)
{
    u64 x = u64(v.r) * u64(round) + u64(v.e) * u64(elem);
    for (size_t i = 0; i < v.k.size() && i < idx.size(); ++i) x += u64(v.k[i]) * u64(idx[i]);
    i64 y = x;
    if (v.m > 0) { y %= v.m; if (y < 0) y += v.m; if (v.s) y = shuffle(y, v.m, v.s); }
    return i64(u64(v.b) + u64(y));
}

inline Val parse_val(const Json& u, const Arg& a)
{
    Val v; const bool list = a.kind == "list";
    if (u.is(Json::NUMBER)) { v.b = u.number(a.name.c_str()); v.n = 1; return v; }
    if (u.is(Json::ARRAY) && list) { v.is_plain = true; for (size_t i = 0; i < u.size(); ++i) v.plain.push_back(u[i].number(a.name.c_str())); return v; }
    if (!u.is(Json::OBJECT)) throw Bad{a.name + ": bad value"};
    v.n = 1;
    for (size_t i = 0; i < u.size(); ++i) {
        const std::string& f = u.keys[i]; const Json& x = u.values[i];
        if (f == "k") { if (!x.is(Json::ARRAY)) throw Bad{"k: array expected"}; for (size_t j = 0; j < x.size(); ++j) v.k.push_back(x[j].number("k")); }
        else if (f == "b") v.b = x.number("b"); else if (f == "r") v.r = x.number("r"); else if (f == "m") v.m = x.number("m"); else if (f == "s") v.s = x.number("s");
        else if (f == "n" && list) v.n = x.number("n"); else if (f == "e" && list) v.e = x.number("e");
        else throw Bad{a.name + ": unknown field " + f};
    }
    return v;
}
inline Step parse_step(const Json& u, const Schema& sc, int depth = 0)
{
    if (!u.is(Json::OBJECT) || depth > 16) throw Bad{"bad step"};
    Step s;
    if (u.has("n")) s.n = u["n"].number("n");
    if (u.has("pass")) s.rounds = u["pass"].yes();
    if (u.has("s")) { const Json& b = u["s"]; if (!b.is(Json::ARRAY)) throw Bad{"s: array expected"}; for (size_t i = 0; i < b.size(); ++i) s.body.push_back(parse_step(b[i], sc, depth + 1)); return s; }
    if (!u.has("c") || !u["c"].is(Json::STRING)) throw Bad{"step needs c or s"};
    const std::string& name = u["c"].text;
    for (size_t i = 0; i < sc.calls.size(); ++i) if (sc.calls[i].name == name) s.call = i;
    if (s.call < 0) throw Bad{"unknown call " + name};
    const auto& defs = sc.calls[s.call].args;
    for (const auto& d : defs) { Val v; v.b = d.kind == "choice" ? 0 : d.lo; v.n = d.kind == "list" ? 0 : 1; s.args.push_back(v); }
    if (u.has("a")) {
        const Json& a = u["a"]; if (!a.is(Json::OBJECT)) throw Bad{"a: object expected"};
        for (size_t i = 0; i < a.size(); ++i) {
            size_t j = 0; while (j < defs.size() && defs[j].name != a.keys[i]) ++j;
            if (j == defs.size()) throw Bad{name + ": unknown argument " + a.keys[i]};
            s.args[j] = parse_val(a.values[i], defs[j]);
        }
    }
    return s;
}
inline Program parse_program(const Json& u, const Schema& sc)
{
    Program p;
    if (!u.is(Json::OBJECT) || !u.has("steps") || !u["steps"].is(Json::ARRAY)) throw Bad{"steps missing"};
    for (size_t i = 0; i < u["steps"].size(); ++i) p.steps.push_back(parse_step(u["steps"][i], sc));
    if (u.has("loop") && !u["loop"].is(Json::NONE)) {
        const Json& l = u["loop"]; p.from = l["from"].number("from"); p.to = l["to"].number("to"); p.rounds = l["rounds"].number("rounds");
        if (l.has("pass")) p.pass = l["pass"].number("pass");
        if (l.has("looks")) for (size_t i = 0; i < l["looks"].size(); ++i) p.looks.push_back(l["looks"][i].number("looks"));
        if (p.from < 0 || p.to < p.from || p.to >= int(p.steps.size()) || p.rounds < 1) throw Bad{"bad loop"};
    }
    auto str = [&](const char* k, std::string& out, std::set<std::string> some) { if (u.has(k)) { if (!u[k].is(Json::STRING) || !some.contains(u[k].text)) throw Bad{std::string(k) + ": unknown value"}; out = u[k].text; } };
    str("digest", p.digest, {"steps", "end", "none"});
    if (u.has("cov") && u["cov"].is(Json::NUMBER)) { p.cov = "last"; p.edge = u["cov"].number("cov"); } else str("cov", p.cov, {"new", "last", "each", "none"});
    if (u.has("only")) { p.all = false; for (size_t i = 0; i < u["only"].size(); ++i) p.only.insert(u["only"][i].string("only")); }
    if (u.has("trace")) p.trace = u["trace"].yes();
    if (u.has("make")) p.make = u["make"].yes();
#ifdef PADLOPER_CMP
    if (u.has("compared")) p.compared = u["compared"].yes();
#endif
    if (u.has("odd")) p.odd = u["odd"].number("odd");
    if (u.has("max_ins")) p.max_ins = u["max_ins"].number("max_ins");
    if (u.has("max_heap")) p.max_heap = uint32_t(std::clamp<i64>((u["max_heap"].number("max_heap") + Large::PAGE - 1) / i64(Large::PAGE), 1, UINT32_MAX));
#ifdef PADLOPER_FULL
    if (u.has("inside")) p.inside = u["inside"].yes();
    for (size_t i = 0; u.has("places") && i < u["places"].size(); ++i) { // [step, execution, every so many instructions, a call or ""]
        const Json& x = u["places"][i]; Places::Want& w = p.places.emplace_back(Places::Want{int(x[0].number("places")), x[1].number("places"), u64(std::max<i64>(x[2].number("places"), 1000)), Places::ALL});
        for (size_t c = 0; c < sc.calls.size(); ++c) if (sc.calls[c].name == x[3].string("places")) w.part = c;
    }
#endif
    if (u.has("tries")) {
        const auto& k = u.keys;
        if (std::any_of(std::find(k.begin(), k.end(), "tries") + 1, k.end(), [](const std::string& x) { return x != "max_ins"; })) throw Bad{"only max_ins may follow tries"};
        for (size_t i = 0; i < u["tries"].size(); ++i) { Program& q = p.tries.emplace_back(parse_program(u["tries"][i], sc)); if (q.all) { q.all = p.all; q.only = p.only; } }
    }
    return p;
}

// ---------------------------------------------------------------- running one program
struct CallStat { u64 calls{0}, skipped{0}, ins{0}; Cost max; bool any{false}; int step{-1}; i64 at{-1}, ret{0}; };
struct StepStat { u64 calls{0}, skipped{0}; i64 sent{0}, waited{0}; Amounts paid{}; int odd{0}; Cost sum; i64 ret{0}, at{0}; std::vector<i64> meters; u64 dig{0}, shape{0}; std::vector<u64> trace; Pairs cov; };

// The dearest call of each kind before the first odd one. And whole steps, a program's call together with all that the component did
// inside it: the dearest one for each pair of the call and the part that cost the most. Not on the heap, where it would move
// what is measured.
struct Dear { u64 ins{0}; int step{-1}; i64 at{-1}; };
static constexpr size_t CALLS = 128, WHOLES = 1024, PARTS = 4096;
struct Whole {
    int call, part; Dear max, fair; std::array<u64, CALLS> with;
#ifdef PADLOPER_FULL
    Cost cost; std::array<Cost, CALLS> parts;
#endif
};
struct Record {
    std::array<Dear, CALLS> fair; std::array<bool, CALLS> more; std::array<std::array<uint16_t, CALLS>, CALLS> at; size_t n;
    std::array<u64, CALLS> sum; std::array<u64, PARTS> most; std::array<uint8_t, PARTS> part; // of the step that runs, and of each top-level step
    std::array<Whole, WHOLES> wholes;
    std::array<Uses, PARTS> uses;
    struct Top { u64 peak{0}, ins{0}; int step{-1}; i64 at{-1}; }; std::array<Top, CALLS> tops; // the execution of each call with the largest peak, whatever it cost
#ifdef PADLOPER_FULL
    std::array<u64, CALLS> beside; std::array<Top, CALLS> owns; // what the component itself had at most in that execution, and the execution where that is most
#endif
    std::array<u64, CALLS> refused; std::array<u64, PARTS> refused_in; // calls that the component refused, by call and by top-level step
    void use(size_t step)
    {
        if (step >= PARTS) return;
        for (size_t i = 0; i < g_use.n; ++i) { const Use& u = g_use.all[i]; if (Use* s = uses[step].find(u.limit)) *s = {u.limit, s->used + u.used, u.floor, u.of, std::max(s->most, u.used)}; else uses[step].add(u); }
    }
    void clear(size_t steps) { for (size_t i = 0; i < std::min(steps, PARTS); ++i) uses[i].n = 0; fair.fill({}); more.fill(false); for (auto& x : at) x.fill(0); n = 0; sum.fill(0); refused.fill(0); tops.fill({}); PADLOPER_IF_FULL(beside.fill(0); owns.fill({});) std::fill_n(most.begin(), std::min(steps, PARTS), 0); std::fill_n(refused_in.begin(), std::min(steps, PARTS), 0); }
};
inline Record g_record;
inline std::string named(const std::string& s) { return '"' + s + '"'; }

// The places in the code that programs came by, in a file that all workers of a search share with it: for each call and edge
// the count that is worth an answer, the length of the shortest program that had it, and how many programs came by, up to MANY.
// Writes of two workers at once may lose one of the two; then a place is reported twice or counted once less.
struct Memory {
    struct Cell { uint32_t need, length, seen, taken; }; // `need` and `taken` are written by the search
    static constexpr uint32_t MANY = 1000;
    Cell* cells{nullptr}; uint32_t* last{nullptr}; size_t row{padloper_cov_n}; uint32_t program{0};
    Memory(size_t calls, int file)
    {
        if (!padloper_cov_n) return;
        struct stat st; if (file >= 0 && (fstat(file, &st) || (row = st.st_size / sizeof(Cell) / calls) < padloper_cov_n)) abort();
        const auto map = [](size_t size, int from) { void* p = mmap(nullptr, size, PROT_READ | PROT_WRITE, MAP_SHARED | (from < 0 ? MAP_ANONYMOUS : 0), from, 0); if (p == MAP_FAILED) abort(); return p; };
        cells = static_cast<Cell*>(map(calls * row * sizeof(Cell), file)); last = static_cast<uint32_t*>(map(calls * padloper_cov_n * 4, -1));
    }
};

struct Runner {
    const Schema& sc; const Program& p; Component& c; Meter& m; Memory& mem;
    std::vector<CallStat> cs; std::vector<StepStat> ss;
    std::vector<i64> idx; i64 round{0}; int top{0}, current{-1}; bool stopped{false}, full{false}, over_heap{false}; i64 cut{-1}, heap{0}, looked{0}, at_start{g_live}, notes{0}; /* notes: what the lists of a loop's rounds take of the heap */ u64 looks{0}; // which call of step `top` was not run to its end
    u64 start{0}; Values vals; uint32_t length{0}; bool odd{false}; u64 refused{0}, passed{0}; i64 gone{0}; // the pass's instructions and time in this round
   
    Runner(const Schema& s, const Program& pr, Component& co, Meter& me, Memory& mm) : sc(s), p(pr), c(co), m(me), mem(mm), cs(s.calls.size()), ss(pr.steps.size()) { if (cs.size() > CALLS) abort(); g_record.clear(ss.size()); }

    void one(const Step& s)
    {
        const auto& defs = sc.calls[s.call].args; StepStat& st = ss[top]; CallStat& q = cs[s.call];
        vals.v.assign(defs.size(), 0); vals.lists.resize(defs.size());
        bool ok = true;
        for (size_t i = 0; i < defs.size() && ok; ++i) {
            const Arg& d = defs[i]; const Val& v = s.args[i];
            auto fits = [&](i64 x) { return !d.options.empty() ? x >= 0 && x < i64(d.options.size()) : x >= d.lo && (x <= d.hi || d.kind == "id" || (d.kind == "list" && d.of != "int")); };
            if (d.kind == "list") {
                auto& l = vals.lists[i]; l.clear(); const i64 n = v.is_plain ? i64(v.plain.size()) : v.n;
                if (n < 0 || n > d.max_len) { ok = false; break; }
                for (i64 e = 0; e < n && ok; ++e) { l.push_back(v.is_plain ? v.plain[e] : eval(v, idx, round, e)); ok = fits(l.back()); }
            } else { vals.v[i] = eval(v, idx, round); ok = fits(vals.v[i]); }
        }
        i64 ret = 0; m.begin(); current = s.call; const u64 seen = m.now;
        c.sent = c.waited = 0; c.paid = {}; c.refused = false; g_use.n = 0; const i64 before = c.odd;
        if (s.call != c.last_call) { c.other_call(); c.last_call = s.call; }
#ifdef PADLOPER_FULL
        for (const Places::Want& w : p.places) if (w.step == top && w.at == st.at) Places::begin(w, w.part == s.call ? -1 : w.part);
#endif
        if (ok) ok = c.exec(s.call, vals, m, ret);
#ifdef PADLOPER_FULL
        if (Places::n) Places::end([&](const Places::Want& w, auto x) { found[&w - p.places.data()] = std::move(x); });
#endif
        if (m.now == seen) m.now = m.ins.read(); // nothing was measured
        g_record.use(top); // also of a skipped call: it may be a limit that it met
        if (ok || !m.follow.empty()) { st.sent += c.sent; st.waited += c.waited; for (size_t i = 0; i < st.paid.size(); ++i) st.paid[i] += c.paid[i]; } // also of a skipped call whose inner calls count
        const i64 at = st.at++;
        st.odd += c.odd - before;
        if (c.odd && !std::exchange(odd, true)) {
            for (size_t i = 0; i < cs.size(); ++i) g_record.fair[i] = {cs[i].max.ins, cs[i].step, cs[i].at};
            for (size_t i = 0; i < g_record.n; ++i) g_record.wholes[i].fair = g_record.wholes[i].max;
        }
        whole(s.call, ok ? m.last.ins : 0, at); heaps(s.call, ok, at);
        if (!ok) {
            ++st.skipped; ++q.skipped; if (p.trace) st.trace.push_back(0); for (const auto& [call, k] : m.follow) book(call, k, at, 0);
#ifdef PADLOPER_FULL
            if (!m.follow.empty()) add_to_round();
#endif
            return;
        }
        if (c.refused) { ++refused; ++g_record.refused[s.call]; if (size_t(top) < PARTS) ++g_record.refused_in[top]; }
        st.ret = ret; if (p.trace) st.trace.push_back(m.last.ins);
        book(s.call, m.last, at, ret);
        for (const auto& [call, k] : m.follow) book(call, k, at, 0);
#ifdef PADLOPER_FULL
        add_to_round();
#endif
    }
#ifdef PADLOPER_FULL
    std::map<size_t, std::map<std::string, u64>> found; // by the number of the wanted place
    std::vector<Cost> rounds; Cost turn; i64 held{0}; // everything in one round, also what a skipped call had set off
    void add_to_round() { turn += all(); turn.peak = std::max<i64>(turn.peak, held + m.high); held += m.level; }
    Cost all() const { Cost x = m.last; for (const auto& [_, k] : m.follow) x += k; x.peak = m.high; return x; }
    void more(std::string& o, const char* k, const Cost& c) const { const std::string s(k); field(o, (s + "ns").c_str(), c.ns); field(o, (s + "got").c_str(), c.got); field(o, (s + "freed").c_str(), c.freed); field(o, (s + "alloc_ins").c_str(), c.alloc_ins); }
    void most(std::string& o, const char* k, const Cost& c) const { const std::string s(k); field(o, (s + "kins").c_str(), c.kins); field(o, (s + "l2").c_str(), c.l2); field(o, (s + "allocs").c_str(), c.allocs); field(o, (s + "peak").c_str(), c.peak); more(o, k, c); }
#endif
    void whole(int call, u64 own, i64 at)
    {
        Record& x = g_record; u64 all = own; int part = call;
        x.sum[call] = own;
        for (const auto& [inner, k] : m.follow) { x.sum[inner] += k.ins; all += k.ins; }
        for (const auto& [inner, _] : m.follow) if (x.sum[inner] > x.sum[part]) part = inner;
        x.more[call] |= !m.follow.empty();
        if (size_t(top) < PARTS && all > x.most[top]) { x.most[top] = all; x.part[top] = part; }
        uint16_t& i = x.at[call][part];
        if (!i && x.n < WHOLES) { x.wholes[x.n] = {call, part, {}, {}, {}}; i = ++x.n; }
        if (i && all > x.wholes[i - 1].max.ins) { Whole& w = x.wholes[i - 1]; w.max = {all, top, at}; w.with = x.sum;
#ifdef PADLOPER_FULL
            w.cost = this->all(); w.parts = {}; w.parts[call] = m.last; for (const auto& [inner, k] : m.follow) w.parts[inner] += k;
#endif
        }
        x.sum[call] = 0; for (const auto& [inner, _] : m.follow) x.sum[inner] = 0;
    }
    void heaps(int call, bool ok, i64 at)
    {
        const auto see = [&](int c, u64 peak, u64 ins) { if (Record::Top& t = g_record.tops[c]; t.step < 0 || peak > t.peak) t = {peak, ins, top, at}; };
#ifdef PADLOPER_FULL
        const auto own = [&](int c, u64 peak, const Meter::Own& x) { // before see()
            if (const Record::Top& t = g_record.tops[c]; t.step < 0 || peak > t.peak) g_record.beside[c] = x.beside;
            if (Record::Top& t = g_record.owns[c]; t.step < 0 || x.peak > t.peak) t = {x.peak, x.ins, top, at};
        };
        for (int i = 0; Marks::peaks && i < m.n_topped; ++i) own(m.topped[i], m.tops[m.topped[i]].peak, m.owns[m.topped[i]]);
#endif
        for (int i = 0; i < m.n_topped; ++i) see(m.topped[i], m.tops[m.topped[i]].peak, m.tops[m.topped[i]].ins);
        if (!ok) return;
        u64 all = m.last.ins; for (const auto& [_, k] : m.follow) all += k.ins;
#ifdef PADLOPER_FULL
        if (const u64 most = Marks::high - Marks::begun; Marks::peaks) own(call, m.high, {most, most, all});
#endif
        see(call, m.high, all);
    }
    void book(int call, const Cost& k, i64 at, i64 ret)
    {
        StepStat& st = ss[top]; CallStat& q = cs[call];
        ++st.calls; ++q.calls; q.ins += k.ins;
        st.sum.ins += k.ins; st.sum.kins += k.kins; st.sum.l2 += k.l2; st.sum.allocs += k.allocs;
        if (const u64 one = k.most ? k.most : k.ins; !q.any || one > q.max.ins) { q.any = true; q.max = k; q.max.ins = one; q.step = top; q.at = at; q.ret = ret; }
    }
    void rec(const Step& s)
    {
        idx.push_back(0);
        for (i64 i = 0; i < s.n && !stopped; ++i) {
            idx.back() = i;
            if (s.call >= 0) one(s); else for (const Step& b : s.body) { rec(b); if (stopped) break; }
            if (s.rounds && !stopped && p.rounds && top >= p.from && top <= p.to) pass();
            if ((p.max_ins && m.now - start > p.max_ins) || (p.odd >= 0 && c.odd > p.odd)) stopped = true;
            heap = std::max(heap, g_live); if (!stopped && p.max_heap && g_live - notes - at_start > i64(p.max_heap) * i64(Large::PAGE)) stopped = over_heap = true;
            if (!stopped && too_large()) stopped = full = true;
        }
        idx.pop_back();
    }
    // The backstop: a run ends between two calls if the unit has hardly any memory left and this process holds some of it.
    bool too_large()
    {
        if (Unit::now < 0 || g_live < i64{64} << 20 || (g_live < looked + (i64{16} << 20) && ++looks % 32)) return false;
        looked = g_live; return Unit::scarce();
    }
    void pass()
    {
        if (p.pass < 0) return;
        m.begin(); c.pass(p.pass, m); passed += m.last.ins; gone += p.pass * 1'000'000;
        for (const auto& [call, k] : m.follow) passed += k.ins;
    }
    __attribute__((noinline)) void until(int end)
    {
        if (p.max_ins) Watch::start(p.max_ins, m, current, c.odd);
        const bool whole_way = Watch::fd < 0 || !sigsetjmp(Watch::out, 1);
        if (whole_way) for (int i = 0; i < end && !stopped; ++i) run_top(i);
        Watch::stop();
        if (whole_way) return;
        stopped = true;
        const i64 at = cut = ss[top].at++;
        if (!m.begun) return; // in the adapter's own work: nothing of the call is certain
        const u64 count = m.ins.read(); m.last.ins += count - m.begun; m.split(count); Cost k = m.last;
        if (m.doing >= 0) { m.follow.emplace_back(m.doing, k); k = m.main; }
        whole(current, k.ins, at);
        if (k.ins) book(current, k, at, 0);
        for (const auto& [call, done] : m.follow) book(call, done, at, 0);
    }
    void run_top(int i, bool last = true)
    {
        top = i; StepStat& st = ss[i]; const i64 live0 = g_live; g_step_peak = live0;
        forget();
#ifdef PADLOPER_CMP
        padloper_compared_n = 0; padloper_compared_on = p.compared && i + 1 == int(p.steps.size());
#endif
        rec(p.steps[i]);
#ifdef PADLOPER_CMP
        padloper_compared_on = false;
#endif
        st.sum.peak = std::max<u64>(st.sum.peak, g_step_peak - live0);
        if ((last || stopped) && want("meters")) c.meters(st.meters); // a looped step reports the state after its last round only
        if ((last || stopped) && p.digest == "steps") c.digest(st.dig, st.shape);
        if (p.cov == "new" && st.calls) places(st, p.steps[i].call);
        if (p.cov == "each" || (p.cov == "last" && i + 1 == int(p.steps.size()))) for (uint32_t h = 0; h < padloper_cov_hits; ++h) if (p.edge < 0 || p.edge == padloper_cov_hit[h]) st.cov.emplace_back(padloper_cov_hit[h], padloper_cov_counts[padloper_cov_hit[h]]);
    }
    static void forget() { for (uint32_t h = 0; h < padloper_cov_hits; ++h) padloper_cov_counts[padloper_cov_hit[h]] = 0; padloper_cov_hits = 0; }
    // Keep only counts that are worth an answer and that no shorter program had before.
    void places(StepStat& st, int call)
    {
        ++length;
        if (call < 0) return;
        for (uint32_t h = 0; h < padloper_cov_hits; ++h) {
            const uint32_t e = padloper_cov_hit[h]; const u64 k = padloper_cov_counts[e]; Memory::Cell& x = mem.cells[call * mem.row + e];
            if (uint32_t& l = mem.last[size_t(call) * padloper_cov_n + e]; x.seen < Memory::MANY && l != mem.program) { l = mem.program; ++x.seen; }
            if (k >= x.need && (!x.length || length < x.length)) { x.length = length; st.cov.emplace_back(e, k); }
        }
    }

    bool want(std::string_view k) const { return p.want(k); }
    template <typename T> static void put(std::string& o, const std::string& k, T v) { o += '"'; o += k; o += "\":"; o += std::to_string(v); o += ','; }
    void field(std::string& o, const char* k, u64 v) const { if (want(k)) put(o, k, v); }
    void ifield(std::string& o, const char* k, i64 v) const { if (want(k)) put(o, k, v); }
    static std::string hex(u64 v) { char b[20]; snprintf(b, sizeof b, "\"%016llx\"", (unsigned long long)v); return b; }
    static void dear(std::string& o, const std::string& k, const Dear& d) { put(o, k, d.ins); put(o, k + "_step", d.step); put(o, k + "_at", d.at); }
    template <typename T> void arr(std::string& o, const char* k, const std::vector<T>& v, bool always = false) const { if (!always && !want(k)) return; o += '"'; o += k; o += "\":["; for (size_t i = 0; i < v.size(); ++i) { if (i) o += ','; o += std::to_string(v[i]); } o += "],"; }
    static void numbers(std::string& o, const char* k, const Pages& v, size_t from = 0, size_t each = 1) { const i64* const x = reinterpret_cast<const i64*>(v.p); o += '"'; o += k; o += "\":["; for (size_t i = from; i < v.n / sizeof *x; i += each) { if (i != from) o += ','; o += std::to_string(x[i]); } o += "],"; }
    void hexarr(std::string& o, const char* k, const std::vector<u64>& v) const { if (!want(k)) return; o += '"'; o += k; o += "\":["; for (size_t i = 0; i < v.size(); ++i) { if (i) o += ','; o += hex(v[i]); } o += "],"; }
    void put_meters(std::string& o, const std::vector<i64>& v) const { if (!want("meters")) return; o += "\"meters\":{"; for (size_t i = 0; i < v.size(); ++i) put(o, sc.meters[i].name, v[i]); close(o); o += ','; }
    static void close(std::string& o) { if (o.back() == ',') o.pop_back(); o += '}'; }
#ifdef PADLOPER_CMP
    static void put_compared(std::string& o) // each once, in the order in which they were seen last
    {
        std::set<std::array<i64, 3>> seen; std::vector<std::array<i64, 3>> all;
        for (u64 k = padloper_compared_n, end = k - std::min<u64>(k, std::size(padloper_compared)); k-- > end;) { const auto& x = padloper_compared[k % std::size(padloper_compared)]; if (std::array<i64, 3> y{x[0], x[1], x[2]}; seen.insert(y).second) all.push_back(y); }
        o += "\"compared\":["; for (size_t i = all.size(); i-- > 0;) o += (o.back() == '[' ? "[" : ",[") + std::to_string(all[i][0]) + ',' + std::to_string(all[i][1]) + ',' + std::to_string(all[i][2]) + ']';
        o += "],";
    }
#endif
    static void put_cov(std::string& o, const char* k, const Pairs& pairs) { o += '"'; o += k; o += "\":["; bool f = true; for (const auto& [e, n] : pairs) { if (!f) o += ','; f = false; o += '[' + std::to_string(e) + ',' + std::to_string(n) + ']'; } o += "],"; }

    std::string run()
    {
        if (p.make) { Component::making = true; Component::made.clear(); }
#ifdef PADLOPER_FULL
        const bool own = p.asked("own_peak") || p.asked("top_own");
        Marks::ask(own || p.asked("made") || (p.rounds && want("made")), own, !p.steps.empty(), m.begun, m.part, m.turns); More::set();
#endif
        start = m.now = m.ins.read();
        const int n = p.steps.size(); const int from = p.rounds ? p.from : n;
        until(from);
        std::vector<u64> li, lk, ll, la, lsk, lre, lse, lwa, lpa, ld, lsh; std::vector<Amounts> lpr; std::vector<std::vector<i64>> lme; std::vector<u64> before(cs.size()); bool stable = false; u64 cost = 0;
#ifdef PADLOPER_FULL
        std::optional<Pages> by; // made inside measured calls by the component, by the adapter, and outside of them
#endif
        std::optional<Pages> left; i64 now = 0; // the heap at the end of the rounds, kept outside of it
        if (p.rounds) {
            if (want("held")) left.emplace();
#ifdef PADLOPER_FULL
            if (Marks::on && want("made")) by.emplace();
#endif
            for (i64 r = 0; r < p.rounds && !stopped; ++r) {
                Amounts pr{}; const auto count = [&](i64 sign) { for (int i = p.from; i <= p.to; ++i) for (size_t k = 0; k < pr.size(); ++k) pr[k] += sign * ss[i].paid[k]; }; count(-1);
#ifdef PADLOPER_FULL
                turn = {}; held = 0;
#endif
                refused = 0; round = r; before.clear(); for (const CallStat& q : cs) before.push_back(q.ins);
                Cost t0; u64 sk0 = 0, se = 0, wa = 0; for (int i = p.from; i <= p.to; ++i) { t0.ins += ss[i].sum.ins; t0.kins += ss[i].sum.kins; t0.l2 += ss[i].sum.l2; t0.allocs += ss[i].sum.allocs; sk0 += ss[i].skipped; se -= ss[i].sent; wa -= ss[i].waited; }
                for (int i = p.from; i <= p.to && !stopped; ++i) run_top(i, r + 1 == p.rounds);
                Cost t1; u64 sk1 = 0; for (int i = p.from; i <= p.to; ++i) { t1.ins += ss[i].sum.ins; t1.kins += ss[i].sum.kins; t1.l2 += ss[i].sum.l2; t1.allocs += ss[i].sum.allocs; sk1 += ss[i].skipped; se += ss[i].sent; wa += ss[i].waited; }
                now = g_live; li.push_back(t1.ins - t0.ins); lk.push_back(t1.kins - t0.kins); ll.push_back(t1.l2 - t0.l2); la.push_back(t1.allocs - t0.allocs); lsk.push_back(sk1 - sk0); if (refused || !lre.empty()) { lre.resize(r); lre.push_back(refused); } lse.push_back(se); lwa.push_back(wa);
                count(1); lpr.push_back(pr);
#ifdef PADLOPER_FULL
                rounds.push_back(turn);
#endif
                notes += g_live - now; pass();
                now = g_live; lpa.push_back(std::exchange(passed, 0)); lwa.back() += std::exchange(gone, 0);
                lme.emplace_back(); if (want("meters")) c.meters(lme.back());
                if (p.digest != "none" && (p.looks.empty() || std::binary_search(p.looks.begin(), p.looks.end(), r))) { u64 d, s; c.digest(d, s); ld.push_back(d); lsh.push_back(s); }
                notes += g_live - now;
                if (p.looks.empty() || std::binary_search(p.looks.begin(), p.looks.end(), r)) {
                    const i64 v = g_live - notes; if (left) left->add(reinterpret_cast<const char*>(&v), sizeof v);
#ifdef PADLOPER_FULL
                    if (const i64 x[]{Marks::inside - Marks::back, Marks::back, v - Marks::inside}; by) by->add(reinterpret_cast<const char*>(x), sizeof x);
#endif
                }
            }
            stable = !stopped && p.looks.empty() && lsh.size() >= 3 && std::all_of(lsh.begin(), lsh.end(), [&](u64 x) { return x == lsh[0]; });
            if (stable) cost = *std::min_element(li.begin() + 1, li.end());
            for (size_t i = 0; i < cs.size(); ++i) before[i] = cs[i].ins - before[i]; // the last round, call by call
            for (int i = p.to + 1; i < n && !stopped; ++i) run_top(i);
        }
        std::string o = "\"ok\":true,";
        if (p.make) {
            o += "\"made\":[";
            for (const auto& [value, x] : Component::made) { o += '{'; arr(o, "value", value, true); put(o, "ins", x.ins); put(o, "sent", x.sent); close(o); o += ','; }
            if (o.back() == ',') o.pop_back();
            o += "],";
        }
        if (want("steps")) o += "\"steps\":[";
        for (int i = 0; i < n && want("steps"); ++i) {
            StepStat& s = ss[i]; if (i) o += ',';
            o += '{'; field(o, "calls", s.calls); field(o, "skipped", s.skipped); if (size_t(i) < PARTS && g_record.refused_in[i]) field(o, "refused", g_record.refused_in[i]); field(o, "ins", s.sum.ins); field(o, "kins", s.sum.kins); field(o, "l2", s.sum.l2); field(o, "allocs", s.sum.allocs); field(o, "peak", s.sum.peak); ifield(o, "sent", s.sent); if (s.paid != Amounts{} && want("paid")) { o += "\"paid\":{"; for (size_t k = 0; k < sc.prices.size(); ++k) if (s.paid[k]) put(o, sc.prices[k].name, s.paid[k]); close(o); o += ','; } ifield(o, "ret", s.ret); if (s.odd) ifield(o, "odd", s.odd); if (size_t(i) < PARTS && g_record.most[i] && want("whole")) o += "\"part\":" + named(sc.calls[g_record.part[i]].name) + ",";
            if (size_t(i) < PARTS && g_record.uses[i].n && want("room")) {
                o += "\"room\":{";
                for (size_t k = 0; k < g_record.uses[i].n; ++k) { const Use& u = g_record.uses[i].all[k]; o += named(u.limit) + ":[" + std::to_string(u.used) + "," + std::to_string(u.floor) + "," + std::to_string(u.of) + "," + std::to_string(u.most) + "],"; }
                close(o); o += ',';
            }
            put_meters(o, s.meters);
            if (p.digest == "steps") o += "\"digest\":" + hex(s.dig) + ",\"shape\":" + hex(s.shape) + ",";
            if (p.trace) arr(o, "trace", s.trace);
            if (!s.cov.empty()) put_cov(o, "cov", s.cov);
#ifdef PADLOPER_CMP
            if (p.compared && i + 1 == n) put_compared(o);
#endif
            close(o);
        }
        if (want("steps")) o += "],";
        if (want("calls")) o += "\"calls\":{";
        for (size_t i = 0; i < cs.size() && want("calls"); ++i) {
            const CallStat& q = cs[i]; if (!q.calls && !q.skipped) continue;
            o += '"' + sc.calls[i].name + "\":{"; field(o, "calls", q.calls); field(o, "skipped", q.skipped); if (g_record.refused[i]) field(o, "refused", g_record.refused[i]); field(o, "ins", q.ins); field(o, "max", q.max.ins); ifield(o, "max_step", q.step); ifield(o, "max_at", q.at);
            field(o, "max_kins", q.max.kins); field(o, "max_l2", q.max.l2); field(o, "max_allocs", q.max.allocs); field(o, "max_peak", q.max.peak); ifield(o, "max_ret", q.ret);
            if (const Record::Top& t = g_record.tops[i]; t.step >= 0) { field(o, "top_peak", t.peak); ifield(o, "top_step", t.step); ifield(o, "top_at", t.at); field(o, "top_ins", t.ins); }
#ifdef PADLOPER_FULL
            if (const Record::Top& t = g_record.owns[i]; Marks::peaks && t.step >= 0) { field(o, "top_own", g_record.beside[i]); field(o, "own_peak", t.peak); ifield(o, "own_step", t.step); ifield(o, "own_at", t.at); field(o, "own_ins", t.ins); }
#endif
#ifdef PADLOPER_FULL
            more(o, "max_", q.max);
#endif
            if (odd) dear(o, "fair", g_record.fair[i]); close(o); o += ',';
        }
        if (want("calls")) { close(o); o += ','; }
        if (want("whole")) o += "\"whole\":{";
        for (size_t c = 0; c < cs.size() && want("whole"); ++c) {
            if (!g_record.more[c]) continue;
            o += named(sc.calls[c].name) + ":{";
            for (size_t i = 0; i < g_record.n; ++i) {
                const Whole& w = g_record.wholes[i]; if (w.call != int(c)) continue;
                o += named(sc.calls[w.part].name) + ":{"; dear(o, "max", w.max); if (odd) dear(o, "fair", w.fair);
#ifdef PADLOPER_FULL
                most(o, "max_", w.cost);
#endif
                o += "\"with\":{"; for (size_t j = 0; j < cs.size(); ++j) if (w.with[j]) put(o, sc.calls[j].name, w.with[j]);
                close(o); o += ',';
#ifdef PADLOPER_FULL
                if (want("parts")) { o += "\"parts\":{"; for (size_t j = 0; j < cs.size(); ++j) if (const Cost& k = w.parts[j]; k.ins) { o += named(sc.calls[j].name) + ":{"; put(o, "ins", k.ins); put(o, "ns", k.ns); put(o, "l2", k.l2); put(o, "allocs", k.allocs); put(o, "times", k.times); close(o); o += ','; } close(o); o += ','; }
#endif
                close(o); o += ',';
            }
            close(o); o += ',';
        }
        if (want("whole")) { close(o); o += ','; }
        if (p.rounds && want("loop")) {
            o += "\"loop\":{"; arr(o, "ins", li); arr(o, "kins", lk); arr(o, "l2", ll); arr(o, "allocs", la); arr(o, "skipped", lsk); if (!lre.empty()) arr(o, "refused", lre); arr(o, "sent", lse); arr(o, "waited", lwa); if (want("paid")) { o += "\"paid\":{"; for (size_t k = 0; k < sc.prices.size(); ++k) { std::vector<i64> one; for (const auto& x : lpr) one.push_back(x[k]); arr(o, sc.prices[k].name.c_str(), one, true); } close(o); o += ','; } if (p.pass >= 0) arr(o, "pass", lpa); o += "\"calls\":{"; for (size_t i = 0; i < cs.size(); ++i) if (before[i]) put(o, sc.calls[i].name, before[i]); close(o); o += ",\"meters\":["; for (size_t r = 0; r < lme.size(); ++r) { o += r ? ",[" : "["; for (size_t i = 0; i < lme[r].size(); ++i) o += (i ? "," : "") + std::to_string(lme[r][i]); o += ']'; } o += "],"; if (!p.looks.empty()) arr(o, "looks", p.looks); if (left) numbers(o, "held", *left);
#ifdef PADLOPER_FULL
            if (by) { o += "\"made\":{"; for (int i = 0; i < 3; ++i) numbers(o, std::array{"component", "returned", "outside"}[i], *by, i, 3); close(o); o += ','; }
#endif
            hexarr(o, "digest", ld); hexarr(o, "shape", lsh);
            o += std::string("\"stable\":") + (stable ? "true," : "false,"); field(o, "cost", cost); close(o); o += ',';
        }
        // A call that was cut off leaves the component half changed: even walking its containers may never end.
        if (want("meters")) { // the last step has read them already, unless a loop or its pass came after it
            std::vector<i64> mv(sc.meters.size()); if (cut < 0) { if (n && !p.rounds) mv = ss[top].meters; else c.meters(mv); }
            put_meters(o, mv);
        }
        if (p.digest != "none") { u64 d = 0, s = 0; if (cut < 0) c.digest(d, s); o += "\"digest\":" + hex(d) + ",\"shape\":" + hex(s) + ","; }
        ifield(o, "odd", c.odd);
#ifdef PADLOPER_FULL
        if (!p.places.empty()) {
            o += "\"places\":[";
            for (size_t i = 0; i < p.places.size(); ++i) { o += "{"; for (const auto& [at, k] : found[i]) put(o, at.c_str(), k); close(o); o += ','; }
            o.back() = ']'; o += ',';
        }
        o += "\"rounds\":["; for (const Cost& k : rounds) { o += '{'; field(o, "ins", k.ins); most(o, "", k); close(o); o += ','; } if (o.back() == ',') o.pop_back(); o += "],";
#endif
        if (stopped) o += "\"stopped\":true,"; if (full) o += "\"full\":true,"; if (over_heap) o += "\"heap_limit\":true,"; put(o, "heap", u64(heap));
        if (cut >= 0 && want("cut")) o += "\"cut\":[" + std::to_string(top) + ',' + std::to_string(cut) + "],";
        return o;
    }
    // Other programs that start from the state reached here, each in a copy of the process, four at a time or as many as CPUs
    // are free. A copy of a large component may end up with memory of its own, so all copies together have a limit.
    std::string attempts(const std::vector<Program>& tries, int client = -1)
    {
        struct One { size_t at; pid_t pid; };
        std::vector<Pages> got(tries.size()); std::vector<pollfd> fds; std::vector<One> who; std::vector<char> good(tries.size());
        fds.reserve(tries.size() + 1); who.reserve(tries.size());
        const u64 heap = g_live, COPIED_HEAP = most_heap(client >= 0); u64& copied = *g_copied;
        const auto room = [&] { return __atomic_load_n(&copied, __ATOMIC_RELAXED) + heap <= COPIED_HEAP; };
        for (size_t next = 0; next < tries.size() || !who.empty();) {
            while (next < tries.size() && (who.empty() || (room() && (who.size() < 4 || cpu_free()) && (heap < u64{16} << 20 || Unit::left() > i64((who.size() + 2) * heap))))) {
                int fd[2]; if (pipe(fd)) abort();
                __atomic_add_fetch(&copied, heap, __ATOMIC_RELAXED);
                const pid_t pid = copy();
                if (pid == 0) {
                    try {
                        const Program& q = tries[next]; q.counters(m); g_asked.which = next;
                        Runner r{sc, q, c, m, mem};
                        std::string o = '{' + r.run();
                        for (size_t i = 0; Watch::known && i < r.cs.size(); ++i) { Watch::seen(i, r.odd ? g_record.fair[i].ins : r.cs[i].max.ins); if (r.odd) Watch::seen(Watch::calls + i, r.cs[i].max.ins); }
                        if (!r.stopped && !q.tries.empty()) o += r.attempts(q.tries);
                        put(o, "spent", m.ins.read()); close(o); send(fd[1], o.data(), o.size()); _exit(0);
                    } catch (...) { _exit(1); }
                }
                ::close(fd[1]); fds.push_back({fd[0], POLLIN, 0}); who.push_back({next++, pid});
            }
            fds.push_back({client, 0, 0});
            while (poll(fds.data(), fds.size(), -1) < 0) if (errno != EINTR) abort();
            const bool alone = fds.back().revents & POLLHUP; fds.pop_back();
            for (size_t i = fds.size(); i-- > 0;) {
                if (alone) kill(who[i].pid, SIGKILL); // nobody waits for the answer
                else if (!fds[i].revents || got[who[i].at].fill(fds[i].fd)) continue;
                int st; waitpid(who[i].pid, &st, 0); good[who[i].at] = WIFEXITED(st) && !WEXITSTATUS(st);
                __atomic_sub_fetch(&copied, heap, __ATOMIC_RELAXED);
                ::close(fds[i].fd); fds.erase(fds.begin() + i); who.erase(who.begin() + i);
            }
            if (alone) _exit(1);
        }
        std::string o = "\"tries\":[";
        for (size_t i = 0; i < got.size(); ++i) { if (i) o += ','; if (good[i]) o.append(got[i].p, got[i].n); else o += "{\"ok\":false}"; }
        return o + "],";
    }
};

// ---------------------------------------------------------------- schema output
inline std::string schema_json(const Schema& s)
{
    auto strs = [](const std::vector<std::string>& v) { std::string o = "["; for (size_t i = 0; i < v.size(); ++i) o += (i ? "," : "") + quote(v[i]); return o + "]"; };
    std::string o = "{\"component\":" + quote(s.component) + ",\"version\":1,\n\"calls\":[";
    for (size_t i = 0; i < s.calls.size(); ++i) {
        const Call& c = s.calls[i]; o += (i ? ",\n " : "\n ") + ("{\"name\":" + quote(c.name)) + ",\"trigger\":" + strs(c.trigger) + (c.automatic ? ",\"auto\":true" : "") + (c.finish ? ",\"finish\":true" : "") + ",\"args\":[";
        for (size_t j = 0; j < c.args.size(); ++j) {
            const Arg& a = c.args[j]; o += (j ? "," : "") + ("{\"name\":" + quote(a.name)) + ",\"kind\":" + quote(a.kind);
            if (!a.of.empty()) o += ",\"of\":" + quote(a.of);
            if (!a.options.empty()) o += ",\"options\":" + strs(a.options); else o += ",\"lo\":" + std::to_string(a.lo) + ",\"hi\":" + std::to_string(a.hi);
            if (a.kind == "list") { o += ",\"max_len\":" + std::to_string(a.max_len); }
            for (const auto& t : s.taken) if (t.call == c.name && t.arg == a.name) o += ",\"made_by\":" + strs(t.made_by);
            o += "}";
        }
        o += "]}";
    }
    o += "],\n\"limits\":{"; for (size_t i = 0; i < s.limits.size(); ++i) o += (i ? "," : "") + quote(s.limits[i].first) + ":" + std::to_string(s.limits[i].second);
    o += "},\n\"meters\":["; for (size_t i = 0; i < s.meters.size(); ++i) o += (i ? "," : "") + ("{\"name\":" + quote(s.meters[i].name)) + ",\"max\":" + (s.meters[i].max < 0 ? "null" : std::to_string(s.meters[i].max)) + "}";
    o += "],\n\"sent\":{\"name\":" + quote(s.sent) + ",\"speed\":" + std::to_string(s.speed) + "},\n\"prices\":[";
    if (s.prices.size() > Amounts{}.size()) { fprintf(stderr, "too many prices\n"); abort(); }
    for (size_t i = 0; i < s.prices.size(); ++i) { const Price& x = s.prices[i]; o += (i ? "," : "") + ("{\"name\":" + quote(x.name)) + (x.assumed ? ",\"assumed\":true" : "") + (x.payer.empty() ? "" : ",\"payer\":" + quote(x.payer)) + (x.ins ? ",\"ins\":" + std::to_string(x.ins) + ",\"what\":" + quote(x.what) : "") + "}"; }
    o += "],\n\"triggers\":{"; for (size_t i = 0; i < s.triggers.size(); ++i) o += (i ? "," : "") + quote(s.triggers[i].first) + ":" + std::to_string(s.triggers[i].second);
    o += "},\n\"waits\":["; for (size_t i = 0; i < s.waits.size(); ++i) o += (i ? "," : "") + std::to_string(s.waits[i]);
    o += "]";
    if (!s.on.empty()) o += ",\n\"on\":" + strs(s.on);
    return o + ",\n\"excluded\":" + strs(s.excluded) + ",\n\"choices\":" + strs(s.choices) + "}\n";
}

// ---------------------------------------------------------------- main loop

// What a child writes after each answer if it stays: no JSON contains a zero byte.
struct __attribute__((packed)) End { char zero{0}; int status{0}; u64 heap{0}, setup{0}, spent{0}; };

// The child for one line. With tries it stays after its steps and serves further lines with the same steps, each in a copy.
// Several lines are programs that only say where they came by: one after the other, each from the state `before` all of them.
[[noreturn]] inline void serve(const Schema& sc, Component& empty, Component* (*make)(), Meter& m, Memory& mem, const Before& before, std::string_view line, int from, int to)
{
    const auto put = [&](const std::string& o) { send(to, o.data(), o.size()); };
    const auto guarded = [&](auto&& f) {
        std::string o;
        try { o = f(); }
        catch (const Bad& b) { o = "\"ok\":false,\"err\":" + quote(b.why) + ","; }
        catch (const std::exception& e) { o = "\"ok\":false,\"err\":" + quote(e.what()) + ","; }
        put(o);
    };
    const auto parse = [&](Json& u, std::string_view line) {
        const bool json = u.read(line);
        const Json& id = u["id"]; put("{\"id\":" + (id.is(Json::STRING) ? quote(id.text) : id.is(Json::NUMBER) ? id.text : std::string("null")) + ",\n"); // known even if the component crashes later
        if (!json) throw Bad{"not JSON"};
        return parse_program(u, sc);
    };
    g_large.open = true;
    if (line.ends_with('\n')) {
        const int pagemap = open("/proc/self/pagemap", O_RDONLY); if (pagemap < 0) _exit(1);
        // The kernel notes in thread-local data which processor the thread is on, and ends a process that puts back an older note.
        syscall(SYS_rseq, static_cast<char*>(__builtin_thread_pointer()) + __rseq_offset, std::max(32u, __rseq_size), RSEQ_FLAG_UNREGISTER, RSEQ_SIG);
        u64 spent = 0;
        for (size_t at = 0, end; at < line.size(); at = end + 1, ++mem.program) {
            end = line.find('\n', at);
            guarded([&] {
                Component& c = empty;
                g_asked.steps = line.substr(at, end - at); Json u; const Program p = parse(u, g_asked.steps);
                if (!p.tries.empty()) throw Bad{"tries in a group"};
                if (!at) p.counters(m);
                return Runner{sc, p, c, m, mem}.run();
            });
            m.begun = 0; m.doing = -1; m.stop(); std::vector<std::pair<int, Cost>>{}.swap(m.follow); // its memory is on the heap
            End e; const u64 now = m.ins.read(); e.spent = now - spent; spent = now;
            send(to, reinterpret_cast<const char*>(&e), sizeof e);
            before.restore(pagemap); g_large.open = true;
        }
        _exit(0);
    }
    guarded([&] {
        g_asked.steps = line; Json u; const Program p = parse(u, line);
        const bool other = u.has("seed"); // then a new empty component whose random numbers are others, and everything in it lies elsewhere
        if (other) g_seed = u["seed"].number("seed");
        Component& c = other ? *make() : empty;
        p.counters(m);
        Runner r{sc, p, c, m, mem};
        const std::string o = r.run();
        if (p.tries.empty() || r.stopped) return o;
        const u64 setup = m.ins.read();
        const std::string state = o + "\"setup\":" + std::to_string(setup) + ",";
        few_pages();
        Pages in;
        for (bool first = true;; first = false) {
            End end;
            const pid_t pid = copy();
            if (pid == 0) {
                guarded([&] { if (!first) g_asked.tries = {in.p, in.n}; Json v; return state + r.attempts(first ? p.tries : parse(v, {in.p, in.n}).tries); });
                _exit(0);
            }
            waitpid(pid, &end.status, 0); end.heap = g_live; end.setup = setup;
            send(to, reinterpret_cast<const char*>(&end), sizeof end);
            in.n = 0; do if (!in.fill(from)) _exit(0); while (in.p[in.n - 1] != '\n');
        }
    });
    _exit(0); // no destructors: tearing down a full component is not part of any program
}

struct State { pid_t pid{0}; int in{-1}, out{-1}; Pages steps; u64 heap{0}, worth{0}; };

} // namespace padloper
#include "keeper.h"
namespace padloper {
template <typename C> int worker_main(int argc, char** argv)
{
    if (!(personality(0xffffffff) & ADDR_NO_RANDOMIZE) && !getenv("PADLOPER_DONE")) {
        // Fixed addresses and a fixed environment, so that the same program costs the same every time.
        personality(personality(0xffffffff) | ADDR_NO_RANDOMIZE);
        const char* ld = getenv("LD_LIBRARY_PATH"); std::string l = std::string("LD_LIBRARY_PATH=") + (ld ? ld : "");
        char mark[] = "PADLOPER_DONE=1"; char self[] = "worker"; char* arg = argc > 1 ? argv[1] : nullptr;
        char* env[64] = {mark, l.data()}; char* av[] = {self, arg, nullptr}; int n = 2; // and what is set for the worker or for one adapter
        for (char** e = environ; *e && n < 63; ++e) if (!strncmp(*e, "PADLOPER_", 9)) env[n++] = *e;
        execve("/proc/self/exe", av, env);
    }
    Unit::find();
    const Schema sc = C::schema();
    if (argc > 1 && !strcmp(argv[1], "--schema")) { fputs(schema_json(sc).c_str(), stdout); return 0; }
    // Counts this process's children too: gives `spent`, digest copies and crashed programs included.
    const int total = Counter::open(PERF_TYPE_HARDWARE, PERF_COUNT_HW_INSTRUCTIONS, true, false, true);
    if (total < 0) { fprintf(stderr, "perf counters not available: %s\nIf the kernel does not allow them: sysctl kernel.perf_event_paranoid=2 (1 to count the kernel's instructions as well)\n", strerror(errno)); return 1; }
    auto spent = [&] { u64 v = 0; if (::read(total, &v, sizeof v) != sizeof v) return u64{0}; return v; };
    if (padloper_cov_n) { mallopt(M_MMAP_MAX, 0); mallopt(M_TRIM_THRESHOLD, INT_MAX); } // all of the heap in one piece, for Before
    Meter m; g_meter = &m; m.calibrate();
    Large::map();
    Memory mem{sc.calls.size(), argc > 1 ? atoi(argv[1]) : -1};
    C::random();
    g_copied = common<u64>(1);
    Component* const c = new C; // the empty component, once for all copies: they share the memory they do not change
    Before before; if (padloper_cov_n) before.take();
    // The parent never touches the heap from here on, so every child starts with the same one, whatever ran before.
    int door = 0; socklen_t size = sizeof door;
    if (!getsockopt(STDIN_FILENO, SOL_SOCKET, SO_ACCEPTCONN, &door, &size) && door) { ::close(total); keep(sc, *c, m, mem); }
    static constexpr size_t PARKED = 4; const u64 PARKED_HEAP = getenv("PADLOPER_HEAP") ? 0 : u64{512} << 20;
    State states[PARKED + 1]; u64 level = 0; // the last one is for lines without tries, which never stay
    const auto drop = [](State& s) { ::close(s.in); ::close(s.out); kill(s.pid, SIGKILL); int st = 0; waitpid(s.pid, &st, 0); s.pid = 0; s.heap = s.worth = 0; return st; };
    // Which one has to go: a state is worth what it took to reach, counted from the worth of the last one that went when it was used.
    const auto evict = [&](const State* keep, bool any) -> State* {
        State* l = nullptr;
        for (State& x : states) if (&x != keep && &x != states + PARKED && (any || x.heap) && (!l || x.worth < l->worth)) l = &x;
        if (l->pid) { level = l->worth; drop(*l); }
        return l;
    };
    const auto heap = [&] { u64 v = 0; for (const State& x : states) v += x.heap; return v; };
    Pages in, out, reply; size_t at = 0; bool more = true;
    const auto lines = [&](size_t n) { // the next n, each with its end; fewer at the end of the input
        size_t end = at;
        while (n) {
            if (char* nl = static_cast<char*>(memchr(in.p + end, '\n', in.n - end))) { end = nl + 1 - in.p; --n; continue; }
            if (!more) { end = in.n; break; }
            if (at) { memmove(in.p, in.p + at, in.n - at); in.n -= at; end -= at; at = 0; }
            if (!(more = in.fill(STDIN_FILENO)) && in.n && in.p[in.n - 1] != '\n') in.add("\n", 1);
        }
        const std::string_view l(in.p + at, end - at); at = end; return l;
    };
    // What a child wrote about one program, and how that ended.
    const auto answer = [&](std::string_view o, bool good, int st, u64 cost) {
        const size_t e = o.find('\n'); char tail[96];
        if (e == o.npos) reply.add("{\"id\":null,", 11); else reply.add(o.data(), e);
        if (good && e != o.npos) reply.add(o.data() + e + 1, o.size() - e - 1);
        else { snprintf(tail, sizeof tail, "\"ok\":false,\"err\":\"%s %d\",", WIFSIGNALED(st) ? "signal" : "exit", WIFSIGNALED(st) ? WTERMSIG(st) : WEXITSTATUS(st)); reply.add(tail, strlen(tail)); }
        if (i64(cost) < 0) cost = 0; // seen once: the counter was read a little lower than before
        snprintf(tail, sizeof tail, "\"spent\":%llu}\n", (unsigned long long)cost); reply.add(tail, strlen(tail));
    };
    const auto begin = [&](State& s, std::string_view text) {
        int down[2], up[2]; if (pipe(down) || pipe(up)) abort();
        ++mem.program;
        s.pid = copy();
        if (s.pid == 0) serve(sc, *c, +[]() -> Component* { C::random(); return new C; }, m, mem, before, text, down[0], up[1]);
        ::close(down[0]); ::close(up[1]); s.in = down[1]; s.out = up[0];
    };
    while (true) {
        std::string_view line = lines(1);
        if (line.empty()) break;
        reply.n = 0;
        static constexpr std::string_view GROUP = "{\"group\":"; // so many programs follow: without counters on the code each gets its own process
        const bool group = line.starts_with(GROUP);
        if (group && before.n) {
            line = lines(strtoull(line.data() + GROUP.size(), nullptr, 10)); u64 told = 0; const u64 s0 = spent();
            while (!line.empty()) { // once more after each crash
                State& s = states[PARKED]; begin(s, line); out.n = 0; size_t from = 0;
                const auto next = [&](size_t size, bool good, int st, u64 cost) { answer({out.p + from, size}, good, st, cost); told += cost; line.remove_prefix(line.find('\n') + 1); };
                while (out.fill(s.out)) while (const char* zero = static_cast<char*>(memchr(out.p + from, 0, out.n - from))) {
                    End end; const size_t size = zero - out.p - from; if (out.n - from - size < sizeof end) break;
                    memcpy(&end, zero, sizeof end); next(size, true, 0, end.spent); from += size + sizeof end; ++mem.program;
                }
                const int st = drop(s);
                if (!line.empty()) next(out.n - from, false, st, spent() - s0 - told);
            }
            send(STDOUT_FILENO, reply.p, reply.n);
            continue;
        }
        line.remove_suffix(1);
        if (line.empty() || group) continue;
        const u64 s0 = spent();
        const std::string_view steps = line.substr(0, line.find("\"tries\"")); // all that shapes the state
        State* s = std::find_if(states, states + PARKED, [&](const State& x) { return x.pid && steps == std::string_view(x.steps.p, x.steps.n); });
        if (s == states + PARKED) {
            if (steps.size() < line.size()) s = evict(nullptr, true);
            begin(*s, line);
            s->steps.n = 0; s->steps.add(steps.data(), steps.size());
        } else {
            send(s->in, line.data(), line.size()); send(s->in, "\n", 1);
        }
        out.n = 0; End end; bool parked = false;
        while (!parked && out.fill(s->out)) parked = out.n > sizeof end && !out.p[out.n - sizeof end];
        int st;
        if (parked) {
            out.n -= sizeof end; memcpy(&end, out.p + out.n, sizeof end); st = end.status; s->heap = end.heap; s->worth = level + end.setup;
        } else st = drop(*s);
        answer({out.p, out.n}, WIFEXITED(st) && !WEXITSTATUS(st), st, spent() - s0);
        send(STDOUT_FILENO, reply.p, reply.n);
        while (heap() > PARKED_HEAP && heap() > s->heap) evict(s, false);
    }
    return 0;
}
} // namespace padloper

int padloper_into(int call) { return padloper::g_meter->into(call); }
int padloper_part() { return padloper::g_meter->part; }

// Count every allocation of this binary (static code through --wrap, C++ through operator new). What runs here for a small
// piece is part of every measured cost, so a change to it changes them all.
extern "C" {
void* __real_malloc(size_t); void __real_free(void*); void* __real_calloc(size_t, size_t); void* __real_realloc(void*, size_t);
__attribute__((visibility("hidden"))) constinit inline uintptr_t padloper_large = padloper::Large::BASE; // not const: read from memory it takes no instruction of its own
PADLOPER_WHOLE inline void* padloper_take(size_t n)
{
    if (void* p = padloper::g_large.take(n)) { padloper::note_alloc(padloper::g_large.size(p)); return p; }
    void* p = __real_malloc(n); padloper::note_alloc(malloc_usable_size(p)); return p;
}
PADLOPER_WHOLE inline void padloper_give(void* p) { padloper::g_live -= padloper::g_large.size(p); padloper::g_large.give(p); }
void* __wrap_malloc(size_t n) { PADLOPER_MORE(nullptr, n, __wrap_malloc(n)); if (n >= padloper::Large::LEAST) [[unlikely]] return padloper_take(n); void* p = __real_malloc(n); padloper::note_alloc(malloc_usable_size(p)); return p; }
void* __wrap_calloc(size_t a, size_t b) { PADLOPER_MORE(nullptr, b, __wrap_calloc(a, b)); void* p = __real_calloc(a, b); padloper::note_alloc(malloc_usable_size(p)); return p; }
void __wrap_free(void* p) { PADLOPER_MORE(p, 0, __wrap_free(p)); if (uintptr_t(p) >= padloper_large) [[unlikely]] return padloper_give(p); padloper::g_live -= malloc_usable_size(p); __real_free(p); }
void* __wrap_realloc(void* q, size_t n)
{
    PADLOPER_MORE(q, n, __wrap_realloc(q, n));
    if (uintptr_t(q) >= padloper_large) { void* p = n ? __wrap_malloc(n) : nullptr; if (p) memcpy(p, q, std::min(n, padloper::g_large.size(q))); if (p || !n) padloper_give(q); return p; }
    padloper::g_live -= malloc_usable_size(q); void* p = __real_realloc(q, n); if (p) padloper::note_alloc(malloc_usable_size(p)); else if (n) padloper::note_alloc(malloc_usable_size(q));
    return p;
}
}
void* operator new(size_t n) { void* p = __wrap_malloc(n); if (!p) throw std::bad_alloc{}; return p; }
void* operator new[](size_t n) { return operator new(n); }
void* operator new(size_t n, std::align_val_t al) { PADLOPER_MORE(nullptr, n, operator new(n, al)); void* p = aligned_alloc(size_t(al), (n + size_t(al) - 1) & ~(size_t(al) - 1)); if (!p) throw std::bad_alloc{}; padloper::note_alloc(malloc_usable_size(p)); return p; }
void operator delete(void* p) noexcept { __wrap_free(p); }
void operator delete[](void* p) noexcept { __wrap_free(p); }
void operator delete(void* p, size_t) noexcept { __wrap_free(p); }
void operator delete[](void* p, size_t) noexcept { __wrap_free(p); }
void operator delete(void* p, std::align_val_t) noexcept { __wrap_free(p); }
void operator delete(void* p, size_t, std::align_val_t) noexcept { __wrap_free(p); }

#define PADLOPER_MAIN(T) int main(int argc, char** argv) { return padloper::worker_main<T>(argc, argv); }
