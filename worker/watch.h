#pragma once
// What the copies of a kept state have in common, and how a try ends in the middle of a call. Included by worker_main.h.

#include <csetjmp>
#include <ucontext.h>

extern "C" char __executable_start, etext;
extern "C" __attribute__((visibility("hidden"))) char __start_padloper_whole, __stop_padloper_whole; // from the linker

namespace padloper {
template <typename T> T* common(size_t n) { void* p = mmap(nullptr, n * sizeof(T), PROT_READ | PROT_WRITE, MAP_SHARED | MAP_ANONYMOUS, -1, 0); if (p == MAP_FAILED) abort(); return static_cast<T*>(p); }

inline u64* g_copied{nullptr}; // heap of all copies that run now

// ---------------------------------------------------------------- a program that takes too long ends within a call
// Of the tries on one kept state only the one that is furthest in a call goes on beyond its limit, so each dear call is measured
// to its end once. The others stop there and say how much it was up to then. Tries with an `odd` call are measured apart.
// Elsewhere every call is measured to its end.
// What the adapter does by itself in a call has no such right: beyond the limit it may take as much as the limit once more.
struct Watch {
    static inline u64* known{nullptr}; // by call: the most that any try on the kept state has seen so far, null without one; behind them the same for tries with an odd call
    static inline size_t calls{0}; static inline const i64* odd{nullptr};
    static inline const Meter* meter{nullptr};
    static inline const int* call{nullptr};
    static inline sigjmp_buf out;
    static inline int fd{-1};
    static inline u64 most{0}, end{0}; // the limit, for one call and as a value of the counter
    static inline u64 before{0};       // the adapter's own work up to the limit
    static void period(u64 n) { ioctl(fd, PERF_EVENT_IOC_PERIOD, &n); }
    static void hit(int, siginfo_t*, void* context)
    {
        static constexpr u64 SOON = 100000;
        const auto at = uintptr_t(static_cast<ucontext_t*>(context)->uc_mcontext.gregs[REG_RIP]);
        const Meter& m = *meter;
        const u64 count = m.ins.read();
        const u64 own = m.beside + (m.begun ? 0 : count - m.now);
        before = std::max(before, own - std::min(own, count - std::min(count, end))); // at least so much was done at the limit
        const auto within = [&](const char& from, const char& to) { return at >= uintptr_t(&from) && at < uintptr_t(&to); };
        if (!within(__executable_start, etext) || within(__start_padloper_whole, __stop_padloper_whole)) return period(SOON); // not inside the allocator, nor in the worker's own
        if (own - before <= most) {
            if (!m.begun || !known) return period(m.begun ? std::max(most / 8, SOON) : SOON);
            const u64 now = m.so_far(count); u64& seen = known[(m.part >= 0 ? m.part : m.doing < 0 ? *call : m.doing) + calls * (*odd > 0)];
            u64 old = __atomic_load_n(&seen, __ATOMIC_RELAXED);
            while (now > old) if (__atomic_compare_exchange_n(&seen, &old, now, false, __ATOMIC_RELAXED, __ATOMIC_RELAXED)) return period(std::max(most / 8, SOON));
            if (count < end) return period(std::max(std::min(most / 8, end - count), SOON));
        }
        ioctl(fd, PERF_EVENT_IOC_DISABLE, 0);
        siglongjmp(out, 1);
    }
    static void stop() { if (fd >= 0) close(fd); fd = -1; }
    static void seen(size_t call, u64 cost)
    {
        for (u64 old = __atomic_load_n(&known[call], __ATOMIC_RELAXED); cost > old;)
            if (__atomic_compare_exchange_n(&known[call], &old, cost, false, __ATOMIC_RELAXED, __ATOMIC_RELAXED)) return;
    }
    static void start(u64 limit, const Meter& m, const int& c, const i64& o)
    {
        meter = &m; call = &c; odd = &o; most = limit; before = m.beside; end = m.ins.read() + limit;
        struct sigaction s{}; s.sa_sigaction = hit; s.sa_flags = SA_SIGINFO; sigaction(SIGTRAP, &s, nullptr);
        perf_event_attr a{};
        a.type = PERF_TYPE_HARDWARE; a.size = sizeof a; a.config = PERF_COUNT_HW_INSTRUCTIONS; a.sample_period = std::max<u64>(known ? limit / 8 : limit, 1000);
        a.exclude_kernel = a.exclude_hv = 1; a.sigtrap = 1; a.remove_on_exec = 1;
        fd = syscall(__NR_perf_event_open, &a, 0, -1, -1, PERF_FLAG_FD_CLOEXEC);
    }
};
} // namespace padloper
