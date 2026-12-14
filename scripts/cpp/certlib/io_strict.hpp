// certlib/io_strict.hpp — Zero-float buffered strict ASCII token and integer reader.
// Verifier-only header library: zero floating-point types, zero <cassert>.
#pragma once

#include "certlib/require.hpp"

#include <cstddef>
#include <cstdint>
#include <cstdio>
#include <string>
#include <string_view>
#include <vector>

namespace certlib {

inline bool is_ascii_whitespace(int ch) {
    return ch == ' ' || ch == '\t' || ch == '\r' || ch == '\n';
}

inline bool parse_u64_strict(std::string_view s, uint64_t& out) {
    if (s.empty() || (s.size() > 1 && s[0] == '0')) return false;
    uint64_t acc = 0;
    for (char c : s) {
        if (c < '0' || c > '9') return false;
        uint64_t d = static_cast<uint64_t>(c - '0');
        if (acc > (UINT64_MAX - d) / 10ULL) return false;
        acc = acc * 10ULL + d;
    }
    out = acc;
    return true;
}

inline bool parse_i64_strict(std::string_view s, int64_t& out) {
    if (s.empty()) return false;
    size_t pos = 0;
    bool neg = false;
    if (s[0] == '-') {
        neg = true;
        pos = 1;
        if (s.size() == 1 || s[1] == '0') return false;
    } else if (s.size() > 1 && s[0] == '0') {
        return false;
    }
    const uint64_t limit = neg ? 9223372036854775808ULL : 9223372036854775807ULL;
    uint64_t acc = 0;
    for (size_t i = pos; i < s.size(); ++i) {
        char c = s[i];
        if (c < '0' || c > '9') return false;
        uint64_t d = static_cast<uint64_t>(c - '0');
        if (acc > (limit - d) / 10ULL) return false;
        acc = acc * 10ULL + d;
    }
    out = neg ? ((acc == 9223372036854775808ULL) ? INT64_MIN : -static_cast<int64_t>(acc))
              : static_cast<int64_t>(acc);
    return true;
}

class StrictTokenReader {
public:
    static constexpr size_t BUF_SIZE = 1u << 18;

    explicit StrictTokenReader(const char* path) : buf_(BUF_SIZE), owns_fp_(true) {
        require(path != nullptr, "null path in StrictTokenReader");
        fp_ = std::fopen(path, "rb");
        if (!fp_) fail(std::string("cannot open certificate file: ") + path);
    }
    explicit StrictTokenReader(std::FILE* fp, bool take_ownership = false)
        : fp_(fp), buf_(BUF_SIZE), owns_fp_(take_ownership) {
        require(fp_ != nullptr, "null FILE* in StrictTokenReader");
    }
    ~StrictTokenReader() { if (owns_fp_ && fp_) std::fclose(fp_); }
    StrictTokenReader(const StrictTokenReader&) = delete;
    StrictTokenReader& operator=(const StrictTokenReader&) = delete;

    bool next_token(std::string& out, size_t max_len = 65536) {
        out.clear();
        int ch = next_byte();
        while (ch != EOF && is_ascii_whitespace(ch)) ch = next_byte();
        if (ch == EOF) return false;
        while (ch != EOF && !is_ascii_whitespace(ch)) {
            require(out.size() < max_len, "token exceeds maximum allowed length");
            out.push_back(static_cast<char>(ch));
            ch = next_byte();
        }
        return true;
    }

    std::string require_token(size_t max_len = 65536) {
        std::string tok;
        require(next_token(tok, max_len), "unexpected EOF while reading token");
        return tok;
    }

    uint64_t next_u64(uint64_t min_v = 0, uint64_t max_v = UINT64_MAX) {
        std::string tok = require_token(32);
        uint64_t val = 0;
        if (!parse_u64_strict(tok, val)) fail("invalid unsigned 64-bit integer token: '" + tok + "'");
        if (val < min_v || val > max_v) fail("unsigned 64-bit integer out of bounds: " + tok);
        return val;
    }

    int64_t next_i64(int64_t min_v = INT64_MIN, int64_t max_v = INT64_MAX) {
        std::string tok = require_token(32);
        int64_t val = 0;
        if (!parse_i64_strict(tok, val)) fail("invalid signed 64-bit integer token: '" + tok + "'");
        if (val < min_v || val > max_v) fail("signed 64-bit integer out of bounds: " + tok);
        return val;
    }

    void require_eof() {
        int ch = next_byte();
        while (ch != EOF && is_ascii_whitespace(ch)) ch = next_byte();
        require(ch == EOF, "unexpected trailing tokens or bytes at end of certificate");
    }

private:
    int next_byte() {
        if (pos_ >= len_) {
            len_ = std::fread(buf_.data(), 1, buf_.size(), fp_);
            require(!std::ferror(fp_), "I/O read error while reading certificate");
            pos_ = 0;
            if (len_ == 0) return EOF;
        }
        unsigned char b = static_cast<unsigned char>(buf_[pos_++]);
        require(b != 0, "embedded NUL byte in certificate");
        return static_cast<int>(b);
    }

    std::FILE* fp_ = nullptr;
    std::vector<char> buf_;
    size_t pos_ = 0;
    size_t len_ = 0;
    bool owns_fp_ = false;
};

} // namespace certlib
