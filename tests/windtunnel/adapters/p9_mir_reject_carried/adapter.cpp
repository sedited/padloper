#include <worker_main.h>
#include <unordered_map>
namespace p9m {
struct Obj { int64_t a{0}, b{0}, c{0}, depth{1}; };
struct Store {
    static constexpr int64_t MAX_OBJS = 64;
    std::unordered_map<int64_t, Obj> objs;
    bool craft(int64_t id, int64_t a, int64_t b, int64_t c, int64_t depth);
    int64_t verify_one(int64_t id) const;
    int64_t pack(int64_t id, int64_t copies) const;
};
} // namespace p9m
namespace {
struct P9Mir final : padloper::Component {
    using i64 = padloper::i64;
    p9m::Store st;
    static padloper::Schema schema() {
        padloper::Schema s; s.component = "p9_mir_reject_carried";
        s.calls = {
            {"Craft", {"client"}, {
                {"id", "id", "obj", 0, 63},
                {"a", "choice", "", 0, 3, 0, {"a0", "a1", "a2", "a3"}},
                {"b", "choice", "", 0, 3, 0, {"b0", "b1", "b2", "b3"}},
                {"c", "choice", "", 0, 3, 0, {"c0", "c1", "c2", "c3"}},
                {"depth", "int", "", 1, 128}
            }},
            {"VerifyOne", {"client"}, {{"id", "id", "obj", 0, 63}}},
            {"Pack", {"client"}, {{"id", "id", "obj", 0, 63}, {"copies", "int", "", 1, 16}}}
        };
        s.limits = {{"max_objs", p9m::Store::MAX_OBJS}};
        s.meters = {{"objs", p9m::Store::MAX_OBJS}};
        s.sent = "bytes";
        s.triggers = {{"client", 0}};
        return s;
    }
    bool exec(int call, const padloper::Values& a, padloper::Meter& m, i64& ret) override {
        if (call == 0) {
            sent = 32 + a.v[4];
            use("max_objs", static_cast<i64>(st.objs.size()) + 1, 0, p9m::Store::MAX_OBJS);
            bool ok = false;
            m.run([&] { ok = st.craft(a.v[0], a.v[1], a.v[2], a.v[3], a.v[4]); });
            ret = ok ? 1 : 0;
            return ok;
        }
        if (call == 1) {
            sent = 16;
            i64 r = -1;
            m.run([&] { r = st.verify_one(a.v[0]); });
            if (r < 0) return false;
            ret = r;
            return true;
        }
        if (call == 2) {
            sent = 32 + a.v[1] * 16;
            i64 r = -1;
            m.run([&] { r = st.pack(a.v[0], a.v[1]); });
            if (r < 0) return false;
            ret = r;
            return true;
        }
        return false;
    }
    void meters(std::vector<i64>& out) override { out = {static_cast<i64>(st.objs.size())}; }
    void digest(padloper::u64& exact, padloper::u64& shape) override {
        padloper::u64 h = st.objs.size() * 0x9e3779b97f4a7c15ULL;
        for (const auto& [k, v] : st.objs) {
            h ^= (static_cast<padloper::u64>(k) * 0xbf58476d1ce4e5b9ULL) ^ static_cast<padloper::u64>(v.a + v.b * 5 + v.c * 23 + v.depth * 97);
        }
        exact = h;
        shape = static_cast<padloper::u64>(st.objs.size());
    }
};
} // namespace
PADLOPER_MAIN(P9Mir)
