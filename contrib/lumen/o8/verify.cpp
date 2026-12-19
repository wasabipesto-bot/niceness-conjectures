// Contributor: Lumen, model GPT-6
// Adapted from prime-residuals/verify.cpp (3179557). All tentative hits rechecked from scratch.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <numeric>
#include <vector>
#ifdef NDEBUG
#error Assertions are part of the certificate.
#endif

using L = std::int64_t;
using I = __int128_t;
constexpr L M = 1890000, U = 200000000;
L mod(L a, L n) { return a < 0 ? n-1-((-1-a)%n) : a%n; }
I rem(I a, I n) { return a < 0 ? n-1-((-1-a)%n) : a%n; }
L power(L a, L k, L p) {
    L b = 1;
    for (; k; k /= 2, a = a*a%p) if (k%2) b = b*a%p;
    return b;
}

struct Roots {
    int count;
    L x[3];
};

// Finder only. Extract the prime-to-3 part of the inverse exponent,
// then correct inside the 3-primary subgroup.
Roots find_roots(L t, L p) {
    if (p%3 == 2) return {1,{power(t,(2*p-1)/3,p)}};
    L d = p-1;
    while (d%3 == 0) d /= 3;
    L h = (p-1)/d, b = power(t,d,p);
    if (power(b,h/3,p) != 1) return {};
    L z = 1, omega = 1;
    for (L a = 2; omega == 1; ++a) {
        assert(a < p);
        z = power(a,d,p);
        omega = power(z,h/3,p);
    }
    L l = 3-d%3;
    L r = power(t,(1+l*d)/3,p);
    L v = power(b,l,p), step = power(z,3,p);
    for (L i = 0; v != 1; ++i) {
        assert(i < h/3);
        v = v*step%p;
        r = r*z%p;
    }
    return {3,{r,r*omega%p,r*omega%p*omega%p}};
}

// Check completeness without trusting the extraction method.
Roots certified_roots(L q, L tau, L p) {
    L t = tau;
    while (t%q) t += p;
    t /= q;
    assert(0 < t && t < p && q*t%p == tau);
    Roots out = find_roots(t,p);
    if (out.count == 0) {
        assert(p%3 == 1 && power(t,(p-1)/3,p) != 1);
    } else {
        assert(out.count == (p%3 == 2 ? 1 : 3));
        for (int j = 0; j < out.count; ++j) {
            L r = out.x[j];
            assert(0 < r && r < p && q*(r*r%p)*r%p == tau);
            for (int i = 0; i < j; ++i) assert(out.x[i] != r);
        }
    }
    return out;
}

struct Hit { L p, k, attempts; };

// A separate exact verification path for one proposed collision.
void check(L m, L x, bool high, Hit h) {
    L E = (2997*(m/8)+4999)/5000;
    assert(2 <= h.p && h.p <= E-3);
    if (high) assert(2 <= h.k && h.k <= E-5);
    else assert(-E <= h.k && h.k <= -1);
    L s = x*x%m, B = x*x/m;
    L n = high ? mod(B+(h.p-1)*s,m) : mod((h.p+1)*s-B-1,m);
    L y = n+(n >= (high ? m-s : s));
    I X = I(x)*x*x, m2 = I(m)*m, m3 = m2*m;
    L c = h.k*(h.k-1)/2;
    I a = (X%m)*(c%m)%m;
    I b = X%m2*h.k%m2;
    I z = rem(a*m2+b*m+X,m3);
    assert(y == (m+1)*z/m3);
}

L inverse(L a, L n) {
    L r = n, x = 0, y = 1;
    while (a) {
        L q = r/a;
        r -= q*a;
        x -= q*y;
        std::swap(r,a);
        std::swap(x,y);
    }
    assert(r == 1);
    return mod(x,n);
}

// Pick a starting k for which the cube offset can match the square.
// In each class k = r+qn aim at the nearest multiple to the midphase.
L start(L m, I X, L g, L q, L tau, L lo, L hi, L rho, L cut) {
    I m2 = I(m)*m, period = g*m2;
    I target = (rho+1)*m2-cut*m;
    I best = period;
    L k = 0;
    for (L r = 0; r < q; ++r) {
        L a = (lo+mod(r-lo,q)-r)/q, b = (hi-mod(hi-r,q)-r)/q;
        L n = (a+b)/2;
        I w = X*(1+r*m)-target+I(tau)*m*n;
        I d = rem(w+period/2,period)-period/2;
        L j = std::clamp(n-L(d/(tau*m)),a,b);
        I v = d+I(tau)*m*(j-n);
        if (v < 0) v = -v;
        if (v < best) {
            k = r+q*j;
            best = v;
        }
    }
    assert(lo <= k && k <= hi);
    return k;
}

// Search two spacings in a single congruence class, in the direction
// with more room. Split the unrounded phase into integer and fraction.
Hit find_hit(L m, I X, L g, L q, L tau, L s, L B, L inv, bool high) {
    L E = (2997*(m/8)+4999)/5000;
    L lo = high ? 2 : -E, hi = high ? E-5 : -1;
    L cut = high ? m-s : s;
    L offset = high ? B-s : s-B-1;
    L k = start(m,X,g,q,tau,lo,hi,mod(offset,g),cut);
    L orientation = hi-k >= k-lo ? q : -q;
    L first = k;
    for (L stride : {L(1), std::max<L>(2,m/(4096*500*q))}) {
        k = first;
        L step = orientation*stride;
        L m2 = m*m;
        I m3 = I(m)*m2;
        auto phase = [&](L j) -> I {
            L c = j*(j-1)/2;
            return rem(X%m*(c%m)%m*m2+(X%m2*j%m2)*m+X,m3);
        };
        I u = phase(k), v = rem(phase(k+step)-u,m3);
        L a = u/m2, f = u%m2, d = v/m2, h = v%m2;
        L change = (X%m)*step*step%m;
        for (L i = 1; i <= 4096; ++i) {
            L z = a+(I(m+1)*f >= I(m-a)*m2);
            L n = z-(z > cut);
            if (z != cut && (n-offset)%g == 0) {
                L p = mod((n-offset)/g*inv,m/g);
                if (2 <= p && p <= E-3) return {p,k,i+(stride == 1 ? 0 : 4096)};
            }
            f += h;
            a += d;
            if (f >= m2) { f -= m2; ++a; }
            if (a >= m) a -= m;
            d += change;
            if (d >= m) d -= m;
            k += step;
        }
    }
    std::cerr << "unverified m=" << m << " X mod m=" << L(X%m)
              << " s=" << s << " B=" << B << " tau=" << tau << " high=" << high << '\n';
    std::abort();
}

struct Record {
    L primes = 0, residues = 0, digits = 0, negative = 0, special = 0;
    L tries[2] = {}, worst[2] = {};
    L first = U, last = 0;
    void add(const Record& r) {
        primes += r.primes;
        residues += r.residues;
        digits += r.digits;
        negative += r.negative;
        special += r.special;
        for (int i : {0,1}) {
            tries[i] += r.tries[i];
            worst[i] = std::max(worst[i],r.worst[i]);
        }
        first = std::min(first,r.first);
        last = std::max(last,r.last);
    }
};

// y = x/2, q*y^3 = 8*P*A + e*t. Enumerate y directly.
struct Row { L q,t; };
constexpr std::array<Row,10> rows = {{{2,8},{2,10},{2,14},
    {4,4},{4,8},{4,12},{6,2},{6,8},{6,10},{6,14}}};

void visit(Row row, L p, Record& out) {
    L m = 8*p, q = row.q, t = row.t;
    ++out.primes;
    out.first = std::min(out.first,p);
    out.last = std::max(out.last,p);
    Roots roots = certified_roots(q,t,p);
    out.residues += roots.count;
    for (int j = 0; j < roots.count; ++j) for (L e : {-1,1}) {
        L tau = 8*t*e;
        L r = e > 0 ? roots.x[j] : p-roots.x[j];
        for (L y = r; y < 4*p; y += p) {
            I h = q*I(y)*y*y-e*t;
            if (h%m || std::gcd(L(h/m%q),q) != 1) continue;
            L x = 2*y;
            L s = x*x%m, B = x*x/m, g = std::gcd(s,m);
            assert(g == 4 || g == 8);
            I X = I(x)*x*x;
            if (s == 4) {
                assert(x == 4*p-2 || x == 4*p+2);
                assert(q == 4 && t == 4);
                ++out.special;
                continue;
            }
            ++out.digits;
            out.negative += e < 0;
            L inv = inverse(s/g,m/g);
            for (int i : {0,1}) {
                Hit h = find_hit(m,X,g,q,tau,s,B,inv,i);
                check(m,x,i,h);
                if (out.digits <= 2 || h.attempts > 4096) {
                    #pragma omp critical
                    std::cerr << q << ' ' << p << ' ' << x << ' ' << tau << ' '
                              << i << ' ' << h.p << ' ' << h.k << ' ' << h.attempts << '\n';
                }
                out.tries[i] += h.attempts;
                out.worst[i] = std::max(out.worst[i],h.attempts);
            }
        }
    }
}

int main() {
    constexpr L limit = U-1;
    std::vector<bool> composite(limit+1);
    for (L p = 2; p*p <= limit; ++p) if (!composite[p])
        for (L i = p*p; i <= limit; i += p) composite[i] = true;
    constexpr L size = 1000000;
    constexpr int n = rows.size();
    using Block = std::array<Record,n>;
    std::vector<Block> data(limit/size+1);
    #pragma omp parallel for schedule(dynamic)
    for (L b = 0; b <= limit/size; ++b) {
        Block local;
        for (L p = std::max<L>(M,b*size); p <= limit && p < (b+1)*size; ++p)
            if (!composite[p])
                for (int i = 0; i < n; ++i) visit(rows[i],p,local[i]);
        data[b] = local;
    }
    std::cout << "Q t first last primes positive_roots special digits negative attempts_J attempts_K max_J max_K\n";
    for (int i = 0; i < n; ++i) {
        Record total;
        for (auto& block : data) total.add(block[i]);
        L mult = rows[i].t == 8 ? 4 : rows[i].q == 4 ? 2 : 1;
        assert(total.digits + total.special == mult*total.residues);
        if (mult > 1) assert(total.digits == 2*total.negative);
        std::cout << rows[i].q << ' ' << rows[i].t << ' ' << total.first << ' ' << total.last << ' '
                  << total.primes << ' ' << total.residues << ' ' << total.special << ' ' << total.digits
                  << ' ' << total.negative << ' ' << total.tries[0] << ' '
                  << total.tries[1] << ' ' << total.worst[0] << ' ' << total.worst[1] << '\n';
    }
}
