#include <worker_main.h>
#include <unordered_map>
namespace p8p { uint64_t work(int op, int64_t items, int64_t mode, int64_t n); }
namespace {
struct P8Pos final : padloper::Component {
    using i64 = padloper::i64;
    static constexpr i64 MAX_OBJS = 64;
    std::unordered_map<i64, i64> objs;
    static padloper::Schema schema() {
        padloper::Schema s; s.component = "p8_pos_needle_in_haystack";
        s.calls.push_back({"Build", {"client"}, {{"id", "id", "obj", 0, 63}}});
        for (int k = 0; k < 36; ++k) {
            s.calls.push_back({"Op" + std::to_string(k), {"client"}, {
                {"id", "id", "obj", 0, 63},
                {"mode", "choice", "", 0, 3, 0, {"m0", "m1", "m2", "m3"}},
                {"n", "int", "", 1, 256}
            }});
        }
        s.limits = {{"max_objs", MAX_OBJS}};
        s.meters = {{"objs", MAX_OBJS}};
        s.sent = "bytes";
        s.triggers = {{"client", 0}};
        return s;
    }
    bool exec(int call, const padloper::Values& a, padloper::Meter& m, i64& ret) override {
        if (call == 0) {
            if (static_cast<i64>(objs.size()) >= MAX_OBJS || objs.count(a.v[0])) return false;
            sent = 32;
            use("max_objs", static_cast<i64>(objs.size()) + 1, 0, MAX_OBJS);
            m.run([&] { objs[a.v[0]] = static_cast<i64>(objs.size()) + 1; });
            ret = static_cast<i64>(objs.size());
            return true;
        }
        if (call >= 1 && call <= 36) {
            if (!objs.count(a.v[0])) return false;
            sent = 32 + a.v[2];
            uint64_t r = 0;
            i64 items = static_cast<i64>(objs.size());
            m.run([&] { r = p8p::work(call - 1, items, a.v[1], a.v[2]); });
            ret = static_cast<i64>(r & 0x7fffffff);
            return true;
        }
        return false;
    }
    void meters(std::vector<i64>& out) override { out = {static_cast<i64>(objs.size())}; }
    void digest(padloper::u64& exact, padloper::u64& shape) override {
        padloper::u64 h = static_cast<padloper::u64>(objs.size()) * 0x9e3779b97f4a7c15ULL;
        for (const auto& [k, v] : objs) h ^= static_cast<padloper::u64>(k * 131 + v);
        exact = h;
        shape = static_cast<padloper::u64>(objs.size());
    }
};
} // namespace
PADLOPER_MAIN(P8Pos)
