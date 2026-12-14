// certlib/require.hpp — Always-on TCB assertions, binary readers, and POSIX mmap wrapper.
// Verifier-only header library: zero floating-point types, zero <cassert>.
#pragma once

#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <string>
#include <string_view>
#include <type_traits>
#include <vector>

#include <fcntl.h>
#include <sys/mman.h>
#include <sys/stat.h>
#include <unistd.h>

namespace certlib {

static_assert(__BYTE_ORDER__ == __ORDER_LITTLE_ENDIAN__, "certlib requires little-endian host");

[[noreturn]] inline void fail(std::string_view msg) {
    std::fwrite("FAIL: ", 1, 6, stderr);
    if (!msg.empty()) std::fwrite(msg.data(), 1, msg.size(), stderr);
    std::fputc('\n', stderr);
    std::fflush(stderr);
    std::exit(1);
}

inline void require(bool cond, std::string_view msg) {
    if (__builtin_expect(!cond, 0)) fail(msg);
}

#define CERT_REQUIRE(cond, msg) ::certlib::require(static_cast<bool>(cond), (msg))

template <typename T>
inline T read_le(const uint8_t* p) {
    static_assert(std::is_trivially_copyable_v<T>, "read_le requires trivially copyable type");
    T val{};
    std::memcpy(&val, p, sizeof(T));
    return val;
}

class BinaryFileReader {
public:
    explicit BinaryFileReader(const char* path) {
        require(path != nullptr, "null file path");
        fp_ = std::fopen(path, "rb");
        if (!fp_) fail(std::string("cannot open binary file: ") + path);
    }
    ~BinaryFileReader() { if (fp_) std::fclose(fp_); }
    BinaryFileReader(const BinaryFileReader&) = delete;
    BinaryFileReader& operator=(const BinaryFileReader&) = delete;

    void read_exact(void* dst, size_t n) {
        if (n == 0) return;
        require(dst != nullptr, "null destination buffer in read_exact");
        size_t got = std::fread(dst, 1, n, fp_);
        require(got == n && !std::ferror(fp_), "truncated or unreadable binary file");
    }

    template <typename T>
    T read_pod() {
        static_assert(std::is_trivially_copyable_v<T>, "read_pod requires trivially copyable type");
        T val{};
        read_exact(&val, sizeof(T));
        return val;
    }

    template <typename T>
    void read_vec(std::vector<T>& out, size_t count) {
        static_assert(std::is_trivially_copyable_v<T>, "read_vec requires trivially copyable type");
        size_t byte_len = 0;
        require(!__builtin_mul_overflow(count, sizeof(T), &byte_len), "read_vec size overflow");
        out.resize(count);
        if (byte_len > 0) read_exact(out.data(), byte_len);
    }

    void require_eof() {
        int ch = std::fgetc(fp_);
        require(ch == EOF && !std::ferror(fp_), "unexpected trailing bytes in binary file");
    }

private:
    std::FILE* fp_ = nullptr;
};

class MmapFile {
public:
    MmapFile() = default;
    explicit MmapFile(const char* path) { open(path); }
    ~MmapFile() { close(); }
    MmapFile(const MmapFile&) = delete;
    MmapFile& operator=(const MmapFile&) = delete;
    MmapFile(MmapFile&& o) noexcept : data_(o.data_), size_(o.size_) { o.data_ = nullptr; o.size_ = 0; }
    MmapFile& operator=(MmapFile&& o) noexcept {
        if (this != &o) { close(); data_ = o.data_; size_ = o.size_; o.data_ = nullptr; o.size_ = 0; }
        return *this;
    }

    void open(const char* path) {
        close();
        require(path != nullptr, "null path in MmapFile::open");
        int fd = ::open(path, O_RDONLY);
        if (fd < 0) fail(std::string("cannot open file for mmap: ") + path);
        struct stat st{};
        if (::fstat(fd, &st) != 0 || !S_ISREG(st.st_mode) || st.st_size < 0) {
            ::close(fd);
            fail(std::string("not a valid regular file: ") + path);
        }
        size_ = static_cast<size_t>(st.st_size);
        if (size_ > 0) {
            void* p = ::mmap(nullptr, size_, PROT_READ, MAP_PRIVATE, fd, 0);
            ::close(fd);
            require(p != MAP_FAILED, "mmap failed");
            data_ = static_cast<const uint8_t*>(p);
        } else {
            ::close(fd);
        }
    }

    void close() {
        if (data_ != nullptr && size_ > 0) ::munmap(const_cast<uint8_t*>(data_), size_);
        data_ = nullptr;
        size_ = 0;
    }

    const uint8_t* data() const { return data_; }
    size_t size() const { return size_; }

    const uint8_t* slice_bytes(size_t byte_offset, size_t count, size_t elem_size = 1) const {
        require(byte_offset <= size_, "mmap slice offset out of bounds");
        size_t nbytes = 0;
        require(!__builtin_mul_overflow(count, elem_size, &nbytes), "mmap slice byte size overflow");
        require(nbytes <= size_ - byte_offset, "mmap slice exceeds file size");
        return (size_ == 0) ? nullptr : (data_ + byte_offset);
    }

    template <typename T>
    const T* slice(size_t byte_offset, size_t count) const {
        static_assert(std::is_trivially_copyable_v<T>, "slice<T> requires trivially copyable type");
        require(byte_offset % alignof(T) == 0, "unaligned mmap slice<T>");
        return reinterpret_cast<const T*>(slice_bytes(byte_offset, count, sizeof(T)));
    }

private:
    const uint8_t* data_ = nullptr;
    size_t size_ = 0;
};

} // namespace certlib
