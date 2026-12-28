#pragma once
// The programs come as JSON. Numbers keep their text, `null` is also what is not there. Included by worker_main.h.
#include <cctype>
#include <charconv>
#include <cstdint>
#include <cstdio>
#include <string>
#include <string_view>
#include <vector>

namespace padloper {
struct Bad { std::string why; };

struct Json {
    enum Type { NONE, OBJECT, ARRAY, STRING, NUMBER, BOOL } type{NONE};
    std::string text; // of a string, a number, or "1" for true
    std::vector<std::string> keys;
    std::vector<Json> values;

    bool is(Type t) const { return type == t; }
    bool yes() const { return type == BOOL && text == "1"; }
    size_t size() const { return values.size(); }
    size_t find(std::string_view key) const { size_t i = 0; while (i < keys.size() && keys[i] != key) ++i; return i; }
    bool has(std::string_view key) const { return find(key) < keys.size(); }
    const Json& operator[](size_t i) const { static const Json none; return i < values.size() ? values[i] : none; }
    const Json& operator[](std::string_view key) const { return (*this)[is(OBJECT) ? find(key) : values.size()]; }
    int64_t number(const char* what) const
    {
        int64_t v = 0; const char* const end = text.data() + text.size(); const auto [at, bad] = std::from_chars(text.data(), end, v);
        if (type != NUMBER || at != end || bad != std::errc{}) throw Bad{std::string(what) + ": integer expected"};
        return v;
    }
    const std::string& string(const char* what) const { if (type != STRING) throw Bad{std::string(what) + ": text expected"}; return text; }

    // False if it is not JSON.
    bool read(std::string_view in)
    {
        *this = {}; std::vector<Json*> open; std::string word; const char *p = in.data(), *const end = p + in.size();
        const auto blank = [&] { while (p < end && (*p == ' ' || *p == '\t' || *p == '\n' || *p == '\r')) ++p; return p < end; };
        while (true) {
            if (!blank()) return false;
            if (!open.empty() && *p == (open.back()->is(OBJECT) ? '}' : ']')) { // empty: every other end is found behind a value
                if (open.back()->size()) return false;
            } else {
                if (!open.empty() && open.back()->is(OBJECT)) {
                    if (*p != '"' || !quoted(p, end, word) || !blank() || *p != ':') return false;
                    ++p; open.back()->keys.push_back(word); if (!blank()) return false;
                }
                Json* v = this;
                if (!open.empty()) { open.back()->values.push_back(Json{}); v = &open.back()->values.back(); }
                if (*p == '{' || *p == '[') { v->type = *p++ == '{' ? OBJECT : ARRAY; open.push_back(v); if (open.size() > 512) return false; continue; }
                if (*p == '"') { if (!quoted(p, end, word)) return false; v->type = STRING; v->text = word; }
                else if (!plain(p, end, *v)) return false;
            }
            // Behind a value: the ends of what it is the last of, then a comma or the end of all.
            while (true) {
                const bool more = blank();
                if (open.empty()) return !more;
                if (!more) return false;
                if (*p == ',') { ++p; if (!blank() || *p == '}' || *p == ']') return false; break; }
                if (*p != (open.back()->is(OBJECT) ? '}' : ']')) return false;
                ++p; open.pop_back();
            }
        }
    }
    static bool plain(const char*& p, const char* end, Json& v)
    {
        const char* const from = p; while (p < end && (isalnum(static_cast<unsigned char>(*p)) || *p == '-' || *p == '+' || *p == '.')) ++p;
        const std::string_view s(from, p - from);
        if (s == "null") return true;
        if (s == "true" || s == "false") { v.type = BOOL; v.text = s == "true" ? "1" : ""; return true; }
        double number; const auto [at, bad] = std::from_chars(from, p, number);
        if (s.empty() || !(isdigit(static_cast<unsigned char>(s[0])) || s[0] == '-') || at != p || bad == std::errc::invalid_argument) return false;
        v.type = NUMBER; v.text = s; return true;
    }
    static bool quoted(const char*& p, const char* end, std::string& out)
    {
        static constexpr std::string_view MARKS = "\"\\/bfnrt", MEANT = "\"\\/\b\f\n\r\t";
        out.clear();
        for (++p; p < end && *p != '"'; ++p) {
            if (static_cast<unsigned char>(*p) < 0x20) return false;
            if (*p != '\\') { out += *p; continue; }
            if (++p == end) return false;
            if (const size_t i = MARKS.find(*p); i != MARKS.npos) { out += MEANT[i]; continue; }
            uint16_t code = 0; if (*p != 'u' || end - p < 5 || std::from_chars(p + 1, p + 5, code, 16).ptr != p + 5 || code > 0x7f) return false; // names are plain text
            out += char(code); p += 4;
        }
        if (p == end) return false;
        ++p; return true;
    }
};

inline std::string quote(const std::string& s)
{
    std::string o = "\"";
    for (const char c : s) {
        if (c == '"' || c == '\\') { o += '\\'; o += c; }
        else if (static_cast<unsigned char>(c) < 0x20 || c == 0x7f) { char b[8]; snprintf(b, sizeof b, "\\u%04x", c); o += b; }
        else o += c;
    }
    return o + '"';
}
} // namespace padloper
