#pragma once
// Where in the code the instructions of one call are spent: the kernel notes the place every so many instructions, only while the
// asked part of the call runs. Only in worker_full; included by worker_main.h.

#include <dlfcn.h>

extern "C" char __executable_start, etext;

namespace padloper {
struct Places {
    static constexpr int ALL = -2, NOBODY = -3; // whom to count: the call with all its parts, or (-1) the call without them, or one part
    static constexpr size_t MOST = 16, PAGE = 4096, SIZE = 256 * PAGE;
    struct Want { int step{0}; i64 at{0}; u64 every{0}; int part{ALL}; };
    static Places open[MOST];
    static inline size_t n{0};
    int fd{-1}, part{ALL}; bool on{false}; char* map{nullptr}; const Want* want{nullptr};

    static void begin(const Want& w, int part)
    {
        if (n == MOST) return;
        perf_event_attr a{};
        a.type = PERF_TYPE_HARDWARE; a.size = sizeof a; a.config = PERF_COUNT_HW_INSTRUCTIONS; a.sample_period = w.every; a.sample_type = PERF_SAMPLE_IP;
        a.disabled = a.exclude_kernel = a.exclude_hv = 1;
        const int file = syscall(__NR_perf_event_open, &a, 0, -1, -1, PERF_FLAG_FD_CLOEXEC);
        if (file < 0) return;
        void* m = mmap(nullptr, PAGE + SIZE, PROT_READ | PROT_WRITE, MAP_SHARED, file, 0);
        if (m == MAP_FAILED) { close(file); return; }
        open[n++] = {file, part, false, static_cast<char*>(m), &w};
    }
    // Who pays from now on.
    static void turn(int who)
    {
        for (size_t i = 0; i < n; ++i) {
            Places& p = open[i]; const bool now = who != NOBODY && (p.part == ALL || p.part == who);
            if (now != p.on) { p.on = now; ioctl(p.fd, now ? PERF_EVENT_IOC_ENABLE : PERF_EVENT_IOC_DISABLE, 0); }
        }
    }
    // Places in the worker are addresses, those in libraries the names of the functions, or the file and the page if it does not say.
    std::map<std::string, u64> found() const
    {
        std::map<std::string, u64> out;
        const auto* page = reinterpret_cast<perf_event_mmap_page*>(map); const char* data = map + PAGE;
        const u64 head = __atomic_load_n(&page->data_head, __ATOMIC_ACQUIRE);
        for (u64 at = 0; at + sizeof(perf_event_header) <= head;) {
            perf_event_header h; memcpy(&h, data + at % SIZE, sizeof h); if (!h.size) break;
            if (u64 ip; h.type == PERF_RECORD_SAMPLE) {
                memcpy(&ip, data + (at + sizeof h) % SIZE, sizeof ip);
                if (ip >= u64(&__executable_start) && ip < u64(&etext)) ++out[std::to_string(ip)];
                else if (Dl_info l; !dladdr(reinterpret_cast<void*>(ip), &l)) ++out["?"];
                else if (l.dli_sname) ++out[l.dli_sname];
                else ++out[std::string(strrchr(l.dli_fname, '/') ? strrchr(l.dli_fname, '/') + 1 : l.dli_fname) + ' ' + std::to_string((ip - u64(l.dli_fbase)) / PAGE)];
            }
            at += h.size;
        }
        return out;
    }
    template <typename F> static void end(F&& f)
    {
        turn(NOBODY);
        for (size_t i = 0; i < n; ++i) { f(*open[i].want, open[i].found()); munmap(open[i].map, PAGE + SIZE); close(open[i].fd); }
        n = 0;
    }
};
inline Places Places::open[MOST];
} // namespace padloper
