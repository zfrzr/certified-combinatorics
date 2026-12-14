// certlib/elias_fano.hpp — Read-only Elias-Fano zero-select, lookup, and bucket range iteration.
// Verifier-only header library: zero floating-point types, zero <cassert>.
#pragma once

#include "certlib/require.hpp"

#include <algorithm>
#include <cstddef>
#include <cstdint>

namespace certlib {

struct EliasFanoView {
    const uint8_t* hi_bytes = nullptr;
    size_t hi_words = 0;
    const uint8_t* sel0_bytes = nullptr;
    size_t sel0_words = 0;
    const uint8_t* lo_bytes = nullptr;
    size_t lo_words = 0;
    uint32_t ef_l = 0;

    inline uint64_t hi_word(size_t wi) const {
        return read_le<uint64_t>(hi_bytes + wi * 8);
    }

    inline uint64_t sel0_word(size_t qi) const {
        return read_le<uint64_t>(sel0_bytes + qi * 8);
    }

    inline uint64_t lo_word(size_t wi) const {
        return read_le<uint64_t>(lo_bytes + wi * 8);
    }

    inline uint64_t select0(uint64_t z) const {
        uint64_t pos = sel0_word(static_cast<size_t>(z >> 6));
        uint32_t rem0 = static_cast<uint32_t>(z & 63);
        if (rem0 == 0) return pos;
        uint32_t rem = rem0 - 1;
        pos += 1;
        size_t wi = static_cast<size_t>(pos >> 6);
        uint32_t sh = static_cast<uint32_t>(pos & 63);
        uint64_t w0 = (~hi_word(wi)) & (~0ULL << sh);
        while (true) {
            uint32_t c = static_cast<uint32_t>(__builtin_popcountll(w0));
            if (rem < c) {
                while (rem > 0) {
                    w0 &= (w0 - 1);
                    --rem;
                }
                return static_cast<uint64_t>(wi) * 64ULL +
                       static_cast<uint64_t>(__builtin_ctzll(w0));
            }
            rem -= c;
            ++wi;
            w0 = ~hi_word(wi);
        }
    }

    inline uint64_t get_lo(uint64_t idx) const {
        if (ef_l == 0) return 0;
        uint64_t mask = (1ULL << ef_l) - 1ULL;
        uint64_t bp = idx * ef_l;
        size_t wi = static_cast<size_t>(bp >> 6);
        uint32_t sh = static_cast<uint32_t>(bp & 63);
        uint64_t v = lo_word(wi) >> sh;
        if (sh + ef_l > 64) {
            v |= lo_word(wi + 1) << (64u - sh);
        }
        return v & mask;
    }

    inline int64_t lookup_code(uint64_t code) const {
        uint64_t hi = code >> ef_l;
        uint64_t lo = (ef_l == 0) ? 0ULL : (code & ((1ULL << ef_l) - 1ULL));
        uint64_t start_bp = (hi == 0) ? 0ULL : (select0(hi - 1) + 1ULL);
        uint64_t idx = start_bp - hi;
        size_t wi = static_cast<size_t>(start_bp >> 6);
        uint32_t sh = static_cast<uint32_t>(start_bp & 63);
        uint64_t word = hi_word(wi) >> sh;
        uint32_t rem = 64u - sh;
        while (true) {
            uint32_t ones = (word == ~0ULL)
                                ? rem
                                : std::min(static_cast<uint32_t>(__builtin_ctzll(~word)), rem);
            for (uint32_t k = 0; k < ones; ++k) {
                uint64_t got = get_lo(idx);
                if (got == lo) return static_cast<int64_t>(idx);
                if (got > lo) return -1;
                ++idx;
            }
            if (ones < rem) return -1;
            ++wi;
            word = hi_word(wi);
            rem = 64u;
        }
    }
};

} // namespace certlib
