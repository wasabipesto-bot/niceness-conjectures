"""Contributor: Lumen, model GPT-6. Independent finite controls for the formulas."""
from itertools import product, permutations
from fractions import Fraction
from math import gcd, isqrt
from collections import Counter


def primary():
    ntest = 0
    for p, last in [(2, 7), (3, 5), (5, 3), (7, 2), (11, 2)]:
        for beta in range(1, last+1):
            m, h = p**beta, p**((beta+1)//2)
            for u, v in product(range(m), repeat=2):
                if u % p == v % p == 0:
                    continue
                ntest += 1
                roots = [z for z in range(m) if z*(2*u+3*v*z) % m == 0]
                assert all(z % h == 0 or (2*u+3*v*z) % h == 0 for z in roots)
                assert h*len(roots) <= 4*m
    print("primary survival checks", ntest)


def residue_projection():
    # Check the conditional histogram and its surviving characters.
    tests = 0
    for h, s in [(1, 6), (2, 3), (3, 4), (4, 3), (6, 5), (10, 3), (12, 5)]:
        for m, n in [(2, 1), (3, 2)]:
            b = h*s
            B, H, low = b**m, h**n, b**(m-n)
            step = h**m*s**(m-n)
            assert step == H*low and B == step*s**n
            for r in (0, step-1, step//2):
                raw = list(range(r, B, step))
                assert all(z % low == r % low for z in raw)
                assert [z//low for z in raw] == list(range(r//low, b**n, H))
            for u in range(B):
                removed = u*step % B != 0
                assert removed == (s**n > 1 and u % s**n != 0)
            for a in range(H):
                if a % h:
                    assert len({a*b**i % H for i in range(n)}) == n
            tests += 1
    print("projection and frequency checks", tests)
    # Dropping the coprimality assumption can create repeated rows.
    assert [2*8**i % 4**3 for i in range(3)] == [2, 16, 0]
    assert [2*8**i % 4**4 for i in range(4)] == [2, 16, 128, 0]
    assert len({2*8**i % 4**5 for i in range(5)}) < 5


def inversion(b, h, n, S):
    H = h**n
    hist = Counter()
    shorter = Counter()
    for w in permutations(S, 2*n):
        X, Y = (sum(b**i*w[i+j] for i in range(n)) for j in (0, n))
        hist[X % H, Y % H] += 1
        shorter[X % (H//h), Y % (H//h)] += 1
    # Sum only modes outside h Z x h Z. Group by exponent and
    # evaluate with cyclotomic reduction by direct grouping of roots.

    def poly_div(u, v):
        a = [Fraction(x) for x in u]
        c = [0]*(len(a)-len(v)+1)
        for i in reversed(range(len(c))):
            c[i] = a[i+len(v)-1] / v[-1]
            for j, x in enumerate(v):
                a[i+j] -= c[i]*x
        return c, a
    factors = {}
    for m in range(1, H+1):
        if H % m == 0:
            u = [-1]+[0]*(m-1)+[1]
            for k, v in factors.items():
                if m % k == 0:
                    u, rem = poly_div(u, v)
                    assert not any(rem)
            factors[m] = u
    rows = {}
    for a, t in product(range(H), repeat=2):
        if a % h or t % h:
            row = [0]*H
            for (x, y), k in hist.items():
                row[(a*x+t*y) % H] += k
            rows[a, t] = row
    for u, v in product(range(H), repeat=2):
        vals = [0]*H
        for (a, t), row in rows.items():
            for z, k in enumerate(row):
                vals[(z-a*u-t*v) % H] += k
        vals[0] -= H**2*hist[u, v] - (H//h)**2*shorter[u % (H//h), v % (H//h)]
        assert not any(poly_div(vals, factors[H])[1])
    print("Fourier differences", b, h, n, H*H)


def start():
    for b in range(2, 1001):
        divisors = [i for i in range(1, b+1) if b % i == 0]
        c = max(i for i in range(1, isqrt(b)+1) if b % (i*i) == 0)
        bound = 6*len(divisors)**2*c
        assert sum(u*u*(u-1) % b == 0 for u in range(b)) <= bound
        for slope in [lambda u: 2*u, lambda u: 3*u*u, lambda u: u*(2-3*u)]:
            assert sum(gcd(slope(u), b) for u in range(b)) <= b*bound
    print("initial collision budgets through 1000 OK")


if __name__ == "__main__":
    assert __debug__
    primary()
    residue_projection()
    inversion(12, 3, 2, range(6))
    inversion(12, 4, 2, (0, 1, 4, 6, 8, 11))
    inversion(30, 6, 1, range(7))
    start()
