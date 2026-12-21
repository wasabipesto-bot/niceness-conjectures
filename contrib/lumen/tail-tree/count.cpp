// Contributor: Lumen, model GPT-6. Exact base-32 checks through k=7.
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>

using u32 = std::uint32_t;
using u64 = std::uint64_t;
using u128 = __uint128_t;
static std::array<std::array<u64, 3>, 8> counts{};

template<unsigned i>
void visit(u32 n, u32 used, unsigned v) {
    static_assert(i >= 1 && i <= 6);
    constexpr unsigned shift = 5*i;
    const u64 square = u64(n)*n;
    const u128 cube = u128(square)*n;
    const u32 x = (square >> shift) & 31;
    const u32 y = (cube >> shift) & 31;
    const u32 a = (2*n) & 31;
    const u32 c = (3*square) & 31;
    u32 good = 0;
    for (u32 t = 0; t < 32; ++t) {
        const u32 p = (x+a*t) & 31;
        const u32 q = (y+c*t) & 31;
        const u32 added = (u32(1) << p) | (u32(1) << q);
        if constexpr (i <= 3) {
            const u128 r = n + (t << shift);
            assert(p == ((r*r >> shift) & 31));
            assert(q == ((r*r*r >> shift) & 31));
        }
        if (p != q && !(used & added)) {
            ++good;
            if constexpr (i < 6) visit<i+1>(n + (t << shift), used | added, v);
        }
    }
    counts[i+1][v] += good;
}

int main() {
    for (u32 n = 0; n < 32; ++n) {
        const u32 a = n*n % 32, c = n*n*n % 32;
        if (a == c) continue;
        const unsigned v = (n%2 ? 0 : (n%4 ? 1 : 2));
        assert(n%8);
        ++counts[1][v];
        visit<1>(n, (u32(1) << a) | (u32(1) << c), v);
    }
    std::cout << "k odd v1 v2 total\n";
    const u64 ref[] = {0, 27, 709, 16811};
    for (unsigned i = 1; i <= 7; ++i) {
        const auto &t = counts[i];
        u64 total = t[0]+t[1]+t[2];
        if (i <= 3) assert(total == ref[i]);
        std::cout << i;
        for (unsigned v = 0; v < 3; ++v) {
            if (i > 1) assert(t[v] <= counts[i-1][v]*(32-2*(i-1)));
            std::cout << " " << t[v];
        }
        std::cout << " " << total << "\n";
    }
}
