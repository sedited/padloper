#include <worker_main.h>
#include <unordered_map>
namespace p6p {
struct Graph {
    static constexpr int64_t MAX_NODES = 80;
    std::unordered_map<int64_t, int64_t> parent;
    bool make(int64_t id, int64_t par);
    int64_t eval(int which, int64_t id) const;
};
} // namespace p6p
namespace {
struct P6Pos final : padloper::Component {
    using i64 = padloper::i64;
    p6p::Graph g;
    static padloper::Schema schema() {
        padloper::Schema s; s.component = "p6_pos_deep_chain";
        s.calls = {
            {"Make", {"client"}, {{"id", "id", "node", 0, 255}, {"parent", "id", "node", 0, 255}}},
            {"Eval0", {"client"}, {{"id", "id", "node", 0, 255}}},
            {"Eval1", {"client"}, {{"id", "id", "node", 0, 255}}}
        };
        s.limits = {{"max_nodes", p6p::Graph::MAX_NODES}};
        s.meters = {{"nodes", p6p::Graph::MAX_NODES}};
        s.sent = "bytes";
        s.triggers = {{"client", 0}};
        return s;
    }
    bool exec(int call, const padloper::Values& a, padloper::Meter& m, i64& ret) override {
        if (call == 0) {
            sent = 32;
            use("max_nodes", static_cast<i64>(g.parent.size()) + 1, 0, p6p::Graph::MAX_NODES);
            bool ok = false;
            m.run([&] { ok = g.make(a.v[0], a.v[1]); });
            ret = ok ? 1 : 0;
            return ok;
        }
        if (call == 1 || call == 2) {
            sent = 16;
            i64 r = -1;
            m.run([&] { r = g.eval(call - 1, a.v[0]); });
            if (r < 0) return false;
            ret = r;
            return true;
        }
        return false;
    }
    void meters(std::vector<i64>& out) override { out = {static_cast<i64>(g.parent.size())}; }
    void digest(padloper::u64& exact, padloper::u64& shape) override {
        padloper::u64 h = g.parent.size() * 0x9e3779b97f4a7c15ULL;
        padloper::u64 linked = 0;
        for (const auto& [k, v] : g.parent) {
            h ^= (static_cast<padloper::u64>(k) * 0xbf58476d1ce4e5b9ULL) ^ static_cast<padloper::u64>(v + 7);
            if (v != -1) ++linked;
        }
        exact = h;
        shape = (static_cast<padloper::u64>(g.parent.size()) << 16) ^ linked;
    }
};
} // namespace
PADLOPER_MAIN(P6Pos)
