"""Contributor: Lumen, model GPT-6. Exact controls for issue 197."""
from collections import Counter
from math import gcd, prod
from random import Random


def keep(R, t):
    return t % R != 0 and gcd(t, R**15) < R**5


def factors(n):
    p = 2
    while n > 1:
        e = 0
        while n % p == 0:
            n //= p
            e += 1
        if e:
            yield p, e
        p += 1


def retention():
    for R in range(4, 10001):
        assert prod(15*a+1 for p, a in factors(R)) <= R**4
    # The old exclusion alone fails, even for an admissible product
    # of three balanced primes. Take q=j=1, G=R^15.
    R = 5*7*11
    assert R % 4 == 1 and R % 5 != 1
    m = 5**15
    d = (7*11)**15 * (R**10+1)
    assert 0 < m <= R**100 and R**20 <= d < R**25
    assert m % R and d % R and (3*m*d) % R**15 == 0
    assert not keep(R, m) or not keep(R, d)
    print("old rule fails at scale", R)
    rng = Random(197)
    total = 0
    for R in (4, 6, 12, 30, 210, 385, 2**24*3**13*5**8):
        N, E = R**210, R**110
        # Exact strip counts via subgroup multiplicity and, independently,
        # explicit intervals at small c.
        for m in [1, R, R**5-1, R**5, R**100-1, R**100] + [
                rng.randrange(1, R**100+1) for _ in range(50)]:
            c = 6*m
            g = gcd(c, N)
            size = g*(2*(E//g)+1)
            assert size <= 6*E
            if c <= 1800:
                count = 0
                for z in range(c+1):
                    lo = max(0, (z*N-E+c-1)//c)
                    hi = min(N-1, (z*N+E)//c)
                    count += max(0, hi-lo+1)
                assert size == count
            for z in (0, 1, c//2, c-1, c):
                for a in ((z*N+E)//c, (z*N-E+c-1)//c):
                    if 0 <= a < N:
                        assert abs(c*a-z*N) <= E
                        assert (c*a+E-z*N)//c <= 2*E//c
                        total += 1
            for d in (R**20, R**20+1, R**25-1, rng.randrange(R**20, R**25)):
                if keep(R, m) and keep(R, d):
                    for q, j in ((1, 1), (R*R, R*R), (R*R-1, R*R-1)):
                        assert (3*q*j*m*d) % R**15
    print("strip endpoint checks", total)


def scaled():
    # Exhaust all permitted choices of the multiplier at short lengths.
    # Use the union over multipliers, so ties are counted against us.
    cases = 0
    for R, k in ((4, 1), (4, 2), (6, 1), (10, 1), (12, 1)):
        L = R**k
        N = R*L*L
        E = N//L
        hit = bytearray(N)
        bad = bytearray(N)
        for m in range(1, L+1):
            c = 6*m
            n = 0
            for a in range(N):
                r = (c*a) % N
                if min(r, N-r) <= E:
                    hit[a] = 1
                    if not keep(R, m):
                        bad[a] = 1
                    n += 1
            g = gcd(N, c)
            assert n == g*(2*(E//g)+1) and n <= 6*E
        assert all(hit) and sum(bad) <= 24*N//R
        cases += N
    # Direct counts where the extra gcd cutoff actually discards values.
    N = 6**6
    extras = [m for m in range(1, N+1) if m % 6 and not keep(6, m)]
    assert 2**13 in extras
    print("scaled grid points, extra exclusions at R=6", cases, len(extras))


def digits(n, b, k):
    return [n//b**i % b for i in range(k)]


def low_start():
    first = steps = 0
    for b in (8, 9, 12, 24, 27, 30, 32, 45, 60, 72, 105, 128, 243, 256, 385):
        for p, a in factors(b):
            q = p**((a+2)//3)
            reg = [x for x in range(b) if all(v % q for v in (x, x-1, 3*x-2))]
            assert (b-len(reg))*q <= 3*b
            for power, bound in ((2, 4), (3, 3)):
                counts = Counter(pow(x, power, b) for x in reg)
                assert q*max(counts.values(), default=0) <= bound*b
            for x in reg:
                first += 1
                assert (x*x-x**3) % b
                for mu, bound in ((2*x, 2), (3*x*x, 3), (x*(2-3*x), 1)):
                    assert gcd(b, mu)*q <= bound*b
                forbidden = {x*x % b, x**3 % b}
                bad = 0
                for z in range(b):
                    n = x+b*z
                    u, v = digits(n**2, b, 2)[1], digits(n**3, b, 2)[1]
                    assert u == (x*x//b+2*x*z) % b
                    assert v == (x**3//b+3*x*x*z) % b
                    bad += u == v or u in forbidden or v in forbidden
                    steps += 1
                assert bad*q <= 11*b
    print("regular first digits, lifts", first, steps)


def survival():
    checked = 0
    for p, top in ((2, 7), (3, 4), (5, 3), (7, 2)):
        for beta in range(1, top+1):
            P = p**beta
            L = p**((beta+1)//2)
            for u in range(P):
                for v in range(P):
                    if not (u % p or v % p):
                        continue
                    num = sum(x*(2*u+3*v*x) % P == 0 for x in range(P))
                    assert num*L <= 7*P
                    g = gcd(L, 3*v)
                    if (2*u) % g == 0:
                        assert 6 % g == 0
                    checked += 1
    print("primitive mode checks", checked)


if __name__ == "__main__":
    assert __debug__
    retention()
    scaled()
    low_start()
    survival()
