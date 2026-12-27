# Contributor: Lumen, model GPT-6
"""Deterministic integer checks for #191. Python 3.10+."""
from array import array
from collections import Counter, defaultdict
from fractions import Fraction as F
from math import gcd, isqrt, lcm
from random import Random

if not __debug__:
    raise RuntimeError("Run without -O")
rng = Random(191)
counts = Counter()


def factors(p, k):
    # Profile bounds L,H and the divisor count.
    a = 3 if p == 3 or p % 3 == 1 else 1
    c = (k+2)//3
    low = a*sum(F(1, p**i) for i in range(c)) + F(1, p**c)
    high = (3 if p == 3 else min(2, a)) + 2*c*(3 if p == 3 else 1)
    if k > 1:
        high += F(a, p*p-1)
    return low, high, k+1


def products():
    primes = [p for p in range(2, 257) if all(p%d for d in range(2, isqrt(p)+1))]
    for r, bounds in [(3, (7, 410, 4)), (4, (33, 235000, 9))]:
        products = [F(1)]*3
        for p in primes:
            best = [F(1)]*3
            for k in range(1, 41):
                for i, f in enumerate(factors(p, k)):
                    best[i] = max(best[i], F(f)**r / p**k)
            for i in range(3):
                products[i] *= best[i]
        for v, b in zip(products, bounds):
            assert v < b**r
        print("power", r, "product bounds", bounds)
    assert 88**4 < 2**40 and 90**4 < 2*88**4
    assert 5*2 <= 4**2
    for n in range(2, 161):
        bound = n*(56 + F(17*410, 16*(n-1)**2))
        assert max(bound, 52*n) < (1000 if n == 2 else 10000)
    assert 264+F(17*235000, 16*160**2) < 274
    assert (F(23,10)*2)**3 > 12 and F(43,2)**3 > F(23,10)**3 * 800
    assert F(43,2) + 2*F(43,5) < 39
    assert F(63,178)+F(7,161) < F(40,100)
    assert F(15,72)+F(21,161) < F(40,100)
    # ln(8)>2 and e>8/3 via the exponential series (8/3<e<11/4).
    assert F(11,4)**2 < 8


def threshold(N):
    """Sieve the exact integer i H(i) for 1 <= i <= N."""
    f = array("Q", [1])*(N+1)
    for p in range(2, N+1):
        if f[p] != 1:
            continue
        q, a = p, 1
        while q <= N:
            v = q*(1+2*a) if p == 3 else q+a*(q-q//p)
            for j in range(q, N+1, q):
                if j % (q*p):
                    f[j] *= v
            q *= p
            a += 1
    first = next(i for i in range(2, N+1) if f[i] > 249*i)
    assert (first, f[first]) == (2162160, 557247600)
    print("first H > 249", first, F(f[first], first))


def local():
    # Sum the largest simultaneous fibre in each capped profile pair.
    for p, max_k in [(2, 8), (3, 5), (5, 3), (7, 3), (11, 2), (13, 2),
                     (19, 2), (31, 1), (61, 1)]:
        for k in range(1, max_k+1):
            q = p**k
            cubes = [pow(x, 3, q) for x in range(q)]
            for delta in range(1, q+1):
                pool = Counter((u, cubes[(i+delta)%q]) for i, u in enumerate(cubes))
                best = defaultdict(int)
                for (u, v), num in pool.items():
                    key = gcd(u, q), gcd(v, q)
                    best[key] = max(best[key], num)
                assert sum(best.values()) <= gcd(delta, q)**2*factors(p, k)[1]
                counts["local shifts"] += 1
                counts["profile pairs"] += len(best)


def windows():
    # Every single fibre and every pair for these bases.
    for b in list(range(2, 25)) + [27, 30, 32, 36, 42, 48, 60]:
        X = range(b, b*b)
        t = [b//gcd(b, y) for y in range(b)]
        cols = [[(x*b+y)**3 // b**3 % b for x in X] for y in range(b)]
        counts["window values"] += len(X)*b
        for y in range(b):
            for u in range(y):
                T = lcm(t[y], t[u])
                m = max(Counter(zip(cols[u], cols[y])).values())
                if T*T <= b:
                    assert m*T*T <= 4*b*b
                else:
                    assert m <= b*(4+12*sum(b%i == 0 for i in range(1, b+1)))
                counts["column pairs"] += 1
        for y, t0 in enumerate(t):
            u = y*t0//b
            for r in range(b):
                seen = {}
                for k in range(1, b):
                    key = cols[y][r+(k-1)*b]
                    if key in seen:
                        j = k-seen[key]
                        N = 3*j*u*(2*r*t0+u)
                        z = (N+t0*t0//2) % (t0*t0)-t0*t0//2
                        assert abs(z)*b < t0*t0
                        if z:
                            assert gcd(6*j*u, t0) <= 2*gcd(z, t0)
                        else:
                            assert (3*j) % (t0*t0) == 0
                        counts["nonzero shifts" if z else "integral shifts"] += 1
                    else:
                        seen[key] = k


def ranks():
    for n in [161, 162, 320, 1000]:
        for b in [1024, 10**6, 10**12, 10**60]:
            for T in [b, isqrt(b), 8*n, 16*n, 16*n+1]:
                if not n <= T <= b:
                    continue
                j = 0
                while 2*n*8**j < T:
                    j += 1
                assert 400*64**j*n*n <= 6400*T*T
                assert 2*T <= 4*n*8**j
                counts["last scales"] += 1
    for m in [399, 400, 401, 800, 801, 25601, 52000]:
        b = 100003
        for X in (list(range(m)), [i*b for i in range(m)],
                  list(range(m-1))+[b*b-1], sorted(rng.sample(range(b*b), m))):
            for k in [400, 25600]:
                if X[-1]-X[0] < k:
                    counts["short diameters"] += 1
                    continue
                d = X[-1]-X[0] if m <= 2*k else min(y-x for x,y in zip(X, X[k:]))
                assert k <= d and m*d <= 2*k*b*b
                counts["chosen pairs"] += 1


if __name__ == "__main__":
    products()
    threshold(2162160)
    local()
    windows()
    ranks()
    for k in sorted(counts):
        print(k, counts[k])
