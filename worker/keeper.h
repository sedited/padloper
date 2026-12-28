#pragma once
// Full states that all processes of a search share. `worker` with a listening socket as its input is a keeper. A request is
// one connection: the client sends the name of a state (16 bytes) and gets a line with 1 if it has to say how the state is
// reached, otherwise 0, and then the names of all states that are there. It sends the program that reaches
// the state if it has to, then the program with the tries, each on a line, and closes its side. The answer is that of a worker.
// Every state is one process, every request a copy of it. Included by worker_main.h.

namespace padloper {
// A connection goes from the keeper to the process that has the state.
inline bool pass_on(int to, int client)
{
    char one = 0; iovec data{&one, 1}; alignas(cmsghdr) char room[CMSG_SPACE(sizeof client)]{};
    msghdr h{}; h.msg_iov = &data; h.msg_iovlen = 1; h.msg_control = room; h.msg_controllen = sizeof room;
    cmsghdr* const x = CMSG_FIRSTHDR(&h); x->cmsg_level = SOL_SOCKET; x->cmsg_type = SCM_RIGHTS; x->cmsg_len = CMSG_LEN(sizeof client); memcpy(CMSG_DATA(x), &client, sizeof client);
    return sendmsg(to, &h, MSG_NOSIGNAL) == 1;
}
inline int taken_on(int from) // -1: the keeper wants the memory back
{
    char one; iovec data{&one, 1}; alignas(cmsghdr) char room[CMSG_SPACE(sizeof(int))];
    msghdr h{}; h.msg_iov = &data; h.msg_iovlen = 1; h.msg_control = room; h.msg_controllen = sizeof room;
    ssize_t n; do n = recvmsg(from, &h, 0); while (n < 0 && errno == EINTR);
    const cmsghdr* const x = n > 0 ? CMSG_FIRSTHDR(&h) : nullptr;
    int client = -1; if (x) memcpy(&client, CMSG_DATA(x), sizeof client);
    return client;
}

struct Built { u64 heap, setup; };

// The process of one state: builds it for the first client and then answers every request in a copy.
[[noreturn]] inline void hold(const Schema& sc, Component& c, Meter& m, Memory& mem, int client, int keeper)
{
    const auto spent = [](int total) { u64 v = 0; if (::read(total, &v, sizeof v) != sizeof v) abort(); return v; };
    int total = Counter::open(PERF_TYPE_HARDWARE, PERF_COUNT_HW_INSTRUCTIONS, true, false, true);
    const auto answer = [&](u64 before, auto&& f) {
        std::string o = "{\"id\":null,";
        try { o += f(); }
        catch (const Bad& b) { o += "\"ok\":false,\"err\":" + quote(b.why) + ","; }
        catch (const std::exception& e) { o += "\"ok\":false,\"err\":" + quote(e.what()) + ","; }
        o += "\"spent\":" + std::to_string(before + spent(total)) + "}\n";
        send(client, o.data(), o.size());
    };
    Pages in; while (in.fill(client)) {}
    const char* const end = static_cast<char*>(memchr(in.p, '\n', in.n)); if (!end) _exit(1);
    const std::string_view line(in.p, end - in.p); std::string_view tries(end + 1, in.p + in.n - end - 1);
    g_large.open = true; g_large.keep(); // other states are built at the same time
    answer(0, [&] {
        Json u; if (!u.read(line)) throw Bad{"not JSON"};
        const Program p = parse_program(u, sc);
        p.counters(m);
        Runner r{sc, p, c, m, mem};
        const std::string o = r.run();
        if (r.stopped) return o;
        Watch::known = common<u64>(2 * (Watch::calls = sc.calls.size()));
        const Built built{u64(g_live), m.ins.read()};
        const std::string state = o + "\"setup\":" + std::to_string(built.setup) + ",";
        few_pages();
        send(keeper, reinterpret_cast<const char*>(&built), sizeof built);
        for (u64 before = spent(total); client >= 0; before = 0, client = taken_on(keeper)) {
            if (total >= 0) ::close(total);
            total = -1;
            while (waitpid(-1, nullptr, WNOHANG) > 0) {}
            if (copy() == 0) {
                total = Counter::open(PERF_TYPE_HARDWARE, PERF_COUNT_HW_INSTRUCTIONS, true, false, true);
                if (!before) { in.n = 0; while (in.fill(client)) {} tries = {in.p, in.n}; }
                g_asked.steps = line; g_asked.tries = tries; answer(before, [&] { Json v; if (!v.read(tries)) throw Bad{"not JSON"}; return state + r.attempts(parse_program(v, sc).tries, client); });
                _exit(0);
            }
            ::close(client);
        }
        while (wait(nullptr) > 0) {}
        _exit(0);
    });
    _exit(0);
}

[[noreturn]] inline void keep(const Schema& sc, Component& c, Meter& m, Memory& mem)
{
    static constexpr int MOST = 1024; const u64 HEAP = most_heap(true); static constexpr size_t NAME = 16;
    struct Kept { char name[NAME]; pid_t pid; int in; u64 heap, setup, worth; };
    static Kept kept[MOST]; static pollfd fds[MOST + 1]; int n = 0; u64 level = 0; // nothing here may touch the heap
    prctl(PR_SET_PDEATHSIG, SIGKILL);
    // Which one has to go: a state is worth what it took to reach, counted from the worth of the last one that went when it was used.
    const auto drop = [&](int i) { ::close(kept[i].in); kept[i] = kept[--n]; };
    const auto evict = [&] {
        int l = -1; u64 heap = 0;
        for (int i = 0; i < n; ++i) { heap += kept[i].heap; if (kept[i].heap && (l < 0 || kept[i].worth < kept[l].worth)) l = i; }
        if (l < 0 || (n < MOST && heap <= HEAP)) return false;
        level = kept[l].worth; drop(l); return true;
    };
    while (true) {
        fds[0] = {STDIN_FILENO, POLLIN, 0};
        for (int i = 0; i < n; ++i) fds[i + 1] = {kept[i].in, POLLIN, 0};
        if (poll(fds, n + 1, -1) < 0 && errno != EINTR) abort();
        for (int i = n; i-- > 0;) if (fds[i + 1].revents) {
            Built b; Kept& k = kept[i];
            if (recv(k.in, &b, sizeof b, 0) == sizeof b) { k.heap = b.heap; k.setup = b.setup; k.worth = level + b.setup; } else drop(i);
        }
        while (waitpid(-1, nullptr, WNOHANG) > 0) {}
        if (!fds[0].revents) continue;
        const int client = accept4(STDIN_FILENO, nullptr, nullptr, SOCK_CLOEXEC); if (client < 0) continue;
        char name[NAME], line[MOST * (NAME + 1) + 2]; size_t at = 0;
        const ssize_t asked = recv(client, name, NAME, MSG_WAITALL); // nothing: only the names
        int i = 0; while (i < n && memcmp(kept[i].name, name, NAME)) ++i;
        const bool found = asked == NAME && i < n, fresh = asked == NAME && !found;
        while (fresh && evict()) {}
        line[at++] = fresh ? '1' : '0';
        for (int j = 0; j < n; ++j) if (kept[j].heap) { line[at++] = ' '; memcpy(line + at, kept[j].name, NAME); at += NAME; }
        line[at++] = '\n';
        if (::send(client, line, at, MSG_NOSIGNAL) == ssize_t(at)) {
            if (found) { if (kept[i].heap) kept[i].worth = level + kept[i].setup; pass_on(kept[i].in, client); }
            if (fresh) {
                int way[2]; if (socketpair(AF_UNIX, SOCK_STREAM | SOCK_CLOEXEC, 0, way)) abort();
                const pid_t pid = copy();
                if (pid == 0) { ::close(STDIN_FILENO); ::close(way[0]); for (int j = 0; j < n; ++j) ::close(kept[j].in); hold(sc, c, m, mem, client, way[1]); }
                ::close(way[1]);
                Kept& k = kept[n++]; memcpy(k.name, name, NAME); k.pid = pid; k.in = way[0]; k.heap = k.setup = k.worth = 0;
            }
        }
        ::close(client);
    }
}
} // namespace padloper
