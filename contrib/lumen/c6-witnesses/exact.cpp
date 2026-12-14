// Rebuild the six candidates from reset parameters and extract every digit.
// For the fixed table. Uses GMP with 64-bit limbs, GCC or Clang on 64-bit Linux.
#include <cassert>
#include <cstdint>
#include <iostream>
#include <numeric>
#include <vector>
#include <gmpxx.h>

using Int = int64_t;
using Wide = __uint128_t;
static_assert(GMP_NUMB_BITS == 64 && sizeof(unsigned long) == 8);

struct Parameters {
    Int k, m, g, u, s, V, v, a, c, expected;
};

constexpr Parameters cases[] = {
    {18,126, 0, 1,  396, 36,  43788,    1812, 261498,  197699},
    {21, 86,-3,-1, 4820, 33, 175179,   91477, 153326, 1622548},
    {22,168, 3, 1, 4904,  9, 349902,  324408, 200161, 3285910},
    {23,235, 0,-1, 6835,104,1399220, 8301226, 193331, 6656976},
    {25,310, 0,-1,20950,-94,5595768,33221290, 718164,27131324},
    {26,138, 3, 2,95145,-15,5600346, 5378328,3053983,52777706}
};

Int mod(Int x, Int p) { return (x % p + p) % p; }

mpz_class make_root(Parameters w) {
    auto [k,m,g,u,s,V,v,a,c,expected] = w;
    const Int b = 1L << k, p = b-1, L = (b+3)/5, E = m*s;
    assert(m >= 3 && E+2 <= L-3);
    assert(mod(m*(E+V)-3*g, p*std::gcd(p,3L)) == 0);
    auto third = [=](Int x) {
        Int y = mod(x,p);
        Int t = k%2 ? mod(y*((2*p+1)/3),p) : y/3;
        assert(mod(3*t-y,p) == 0);
        return t;
    };
    const Int J = mod(k%2 ? m : u, 3), D = (J*p-m)/3;
    assert(3*D == J*p-m && D > 0);
    const Int v2 = v-V, h = third(v), z = third(-v2-m);
    const Int K0 = (3*h-v)/p, K2 = (3*z+v2+m)/p, beta = m*(m-1)/2;

    // The correction coefficients are nonnegative, occupy disjoint bit
    // intervals, and have fewer than 64 bits. The head fits in 3k bits.
    std::vector<unsigned char> raw((k*L+7)/8, 0);
    auto store = [&](Int pos, Wide x) {
        x <<= k*pos%8;
        for (Int i = k*pos/8; x; i++, x >>= 8) {
            assert(i < Int(raw.size()) && (raw[i] & x) == 0);
            raw[i] |= static_cast<unsigned char>(x);
        }
    };
    mpz_class f, base = b;
    mpz_pow_ui(f.get_mpz_t(), base.get_mpz_t(), k%4 == 1 ? 1 : k%4 == 2 ? 3 : 2);
    mpz_root(f.get_mpz_t(), f.get_mpz_t(), 5);
    store(L-3, Wide(f.get_ui())*p*p);

    for (Int i = 0; i <= s; i++) {
        Int H, T;
        if (i == 0) {
            H = h;
            T = third(a-K0-3*h*h);
        } else if (i == s) {
            H = z;
            T = third(-(s-1)*(u-g)-K2-m*v2-beta-c+3*z*z);
        } else {
            H = D;
            T = third(u-m*v-beta-J-6*h*D-3*(i-1)*mod(D*D,p));
        }
        assert(0 <= H && H < p && 0 <= T && T < p);
        store(E-i*m, H+p*T);
    }
    mpz_class n;
    mpz_import(n.get_mpz_t(), raw.size(), -1, 1, 0, 0, raw.data());
    n += ((mpz_class(1) << (k*E)) - 1)/p;
    return n;
}

int main() {
    for (Parameters w : cases) {
        const Int k = w.k, b = 1L << k;
        const mpz_class n = make_root(w), sq = n*n, cu = sq*n;
        std::vector<unsigned char> used(b, 0);
        auto count = [&](const mpz_class &x) {
            mpz_srcptr v = x.get_mpz_t();
            Int len = (mpz_sizeinbase(v, 2)+k-1)/k;
            for (Int i = 0; i < len; i++) {
                Int j = i*k/64, shift = i*k%64;
                auto digit = mpz_getlimbn(v,j) >> shift;
                if (shift+k > 64) digit |= mpz_getlimbn(v,j+1) << (64-shift);
                used[digit & (b-1)] = 1;
            }
            return len;
        };
        Int ls = count(sq), lc = count(cu);
        Int distinct = std::accumulate(used.begin(),used.end(),0L);
        std::cout << k << " " << n%1000000007 << " " << n%1000000009
                  << " " << ls << " " << lc << " " << distinct << std::endl;
        if (n <= 0 || Int(mpz_sizeinbase(n.get_mpz_t(),2)) > k*((b-2)/5+1)
            || ls+lc != b || distinct != w.expected || 4*distinct < 3*b) return 1;
    }
}
