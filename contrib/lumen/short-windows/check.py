# Contributor: Lumen, model GPT-6
"""Exact controls for the short-window estimates. Standard library only."""
from collections import Counter, defaultdict
from fractions import Fraction as F
from itertools import combinations, product
from math import gcd, isqrt, prod


def primes(b):
    return [p for p in range(2, b + 1) if b % p == 0
            and all(p % j for j in range(2, isqrt(p) + 1))]


def numeric():
    # Upper bounds for sqrt(2), sqrt(3), pi and the first three reciprocal roots.
    h, k, pi = F(1415, 1000), F(1733, 1000), F(22, 7)
    assert h*h > 2 and k*k > 3 and 27/(4*pi*pi) > F(2, 3)
    recip = [F(x, 1000) for x in [708, 578, 448]]
    assert all(u*u*p > 1 for p, u in zip([2, 3, 5], recip))
    assert h * prod(1+u for u in recip) < F(28, 5)
    assert 33 + 3*F(28, 5)*k + 3*pi*pi*h/4 < 75
    assert F(2, 3*400) < F(1, 24)**2
    assert 4 * F(2, 3) < 4 and 2*F(24, 5)+8 < 20
    assert 12 < F(23, 10)**3 and 600*75**2 == 150**3
    assert 44**5 < 1000**3
    for b in range(2, 210):
        assert len(primes(b)) <= 3
    e1 = [b for b in range(2, 210) if ((b+3)//5) % 2]
    short = [b for b in e1 if 2 <= ((b+3)//5)//2 < 8]
    assert len(short) == 30 and short[0] == 22 and short[-1] == 76
    assert all(b in e1 for b in (23, 43, 53, 73, 83, 103, 113, 163, 173))
    print("pinned e=1 with 2 <= s < 8:", short)


def selection():
    # Check all support patterns of an inclusion-minimal cover for up to
    # three active primes. For two columns test every possible pair of
    # nonzero residues at their shared prime, if any. The exclusive
    # primes only test the coefficients for divisibility.
    checks = 0
    for b in range(2, 210):
        P = primes(b)
        for size in range(1, len(P)+1):
            for Q in combinations(P, size):
                for n in range(1, size+1):
                    for masks in product(range(1, 2**n), repeat=size):
                        if not all(1 << j in masks for j in range(n)):
                            continue
                        coeffs = [c for c in product((-1, 1, 2), repeat=n)
                                  if sum(map(abs, c)) <= 3]
                        options = [[row for row in product(range(p), repeat=n)
                                    if sum(1 << j for j, v in enumerate(row) if v) == mask]
                                   if mask not in (1, 2, 4)
                                   else [[int(bool(mask & (1 << j))) for j in range(n)]]
                                   for p, mask in zip(Q, masks)]
                        for rows in product(*options):
                            assert any(all(sum(u*v for u, v in zip(c, row)) % p
                                           for row, p in zip(rows, Q)) for c in coeffs)
                            checks += 1
    # Single-pair substitution is invalid even on the known columns.
    for B, Y in ((30, (2, 11, 27)), (900, (4, 548, 629))):
        diffs = [3*(y-Y[0]) for y in Y[1:]]
        G = gcd(30*B, *diffs)
        assert all(gcd(3*(v-u), 30*B) > G for u, v in combinations(Y, 2))
        assert any(gcd(30*B, i*diffs[0]+j*diffs[1]) == G
                   for i, j in product(range(-2, 3), repeat=2) if abs(i)+abs(j) <= 3)
    print("minimal cover controls:", checks)


def rounded_up_root(n, d, k):
    lo, hi = 0, 1
    while hi**k*d < n:
        hi *= 2
    while hi - lo > 1:
        mid = (hi+lo)//2
        if mid**k*d >= n:
            hi = mid
        else:
            lo = mid
    return hi


def pair_bound(b, B, d, M, count):
    # Round *down* on the RHS to make a passing comparison sufficient.
    scale = 10**6
    u = rounded_up_root(scale**3*d*B, b*M, 3)-1
    v = isqrt(scale**2*b*B//d)
    assert count*10*M*scale <= 23*u*M + 20*v + (20*M+200)*scale


def windows():
    checked = 0
    flat = 0
    for b, s in [(23, 2), (22, 2), (26, 2), (42, 2), (6, 3), (30, 2), (209, 1)]:
        B = b**s
        for x in (B, B+1, b*B//2):
            for d in {400, 401, 512, b*B-x-1, (b*B-x)//2}:
                if not (d >= 400 and x+d < b*B):
                    continue
                den = b*B*B
                hits = [y for y in range(B)
                        if (((x+d)*B+y)**3//den - (x*B+y)**3//den) % B == 0]
                for M in (1, 2, 3, b, B-1):
                    c = Counter(y % M for y in hits)
                    pair_bound(b, B, d, M, max(c.values(), default=0))
                    checked += 1
                flat = max(flat, len(hits))
    print("direct floor/coset tests:", checked, "max common columns:", flat)


def slopes():
    # Construct rational quadratic near-hits including long flat runs.
    # f(z) = (az² + cz + e)/D, tolerance 1/B, z in [0,B/M).
    cases = triples = multiple = 0
    for B, R, M in [(960, 40, 1), (2400, 100, 1), (1200, 40, 2), (600, 20, 3),
                    (3600, 150, 1), (600, 10, 1), (9600, 400, 1)]:
        D = B*R**2*60
        for q, offset, c0 in product((1, 2, 3, 5), (0, 1, B//3), (0, -59, 59)):
            points = []
            for z in range(B//M):
                y = 120*(z-offset)**2 + z*(D//q) + c0*R**2
                u = (y+D//2)//D
                if abs(y-u*D)*B < D:
                    points.append((z, u))
            lines = defaultdict(Counter)
            for (x, u), (y, v), (z, w) in zip(points, points[1:], points[2:]):
                if (v-u)*(z-y) != (w-v)*(y-x):
                    continue
                slope = F(v-u, y-x)
                lines[slope][u-slope*x] += 1
                triples += 1
            for slope, cc in lines.items():
                assert slope.denominator <= R
                assert sum(cc.values())*slope.denominator <= 2*R
                multiple += len(cc) > 1
            assert R*sum(F(1, v.denominator) for v in lines) <= R + F(24, 5*M)
            cases += 1
    assert triples > 0 and multiple == 0
    # Increasing the allowed length beyond 1/epsilon breaks uniqueness.
    # g(z)=2*z^2/(B R^2), R=B/24. The vertex gives a triple at height
    # zero. Choosing B/2 to be a square gives another at height one.
    B, R = 10368, 432
    assert B == 24*R and 72**2 == B//2 and 72*R > B
    for height, center in [(0, 0), (1, 72*R)]:
        assert all(abs(2*z*z-height*B*R**2) < R**2
                   for z in range(center-1, center+2))
    print("quadratics:", cases, "flat triples:", triples, "multi-intercept slopes:", multiple)


if __name__ == "__main__":
    numeric()
    selection()
    windows()
    slopes()
