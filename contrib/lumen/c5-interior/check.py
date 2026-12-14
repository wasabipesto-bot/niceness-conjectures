"""Exact tests for the two versions of the V2 interior design."""
from fractions import Fraction as F
from itertools import combinations_with_replacement
from math import gcd

EXCEPTIONS = {21, 22, 23, 25, 27, 28, 29, 31, 33, 34, 35, 37, 40, 43, 46, 52, 58, 64, 70}
EPS = F(1, 20)


def band(b, k):
    p = b-1
    d = p if p % 2 else 2*p
    g = gcd(3*k, d*d//p)
    r, rem = divmod(d*d, g*p)
    assert not rem and 3*r >= p
    h = r//b
    # Compute both the floor law and the sum over the original cosets.
    digits = [0]*b
    cosets = [0]*b
    for n in range(p*r):
        if n % p:
            digits[b*n//(p*r)] += 1
    for delta in range(1, p):
        for xi in range(3*k*delta % (g*p), d*d, g*p):
            cosets[b*xi//(d*d)] += 1
    assert digits == cosets and digits == digits[::-1]
    assert sum(digits) == (p-1)*r and max(digits) <= r
    assert digits[0] >= r-2*h-1
    return [F(n, (p-1)*r) for n in digits]


def offsets(b):
    p = b-1
    sig = F(3, 20)/(5*p//4 + F(1, 4))
    e = sig / 4**(b+2)
    t = [F(3, 20) + j*sig + e*(4**j-1) for j in range(b)]
    s = t[-1] - t[0]
    w = [(v-u)/s for u, v in zip(t, t[1:])]
    assert F(237, 2000) <= s <= F(1, 8)
    assert sum(w) == 1 and min(w) > 0 and p*max(w) <= F(67, 64)
    assert 3*t[-1] + e <= 1 and t[-1]+e <= 2*t[0]
    if b in EXCEPTIONS:
        # All sums of zero to three terms, in exact integer units of e.
        T = [x/e for x in t]
        assert all(x.denominator == 1 for x in T)
        sums = set()
        for n in range(4):
            for group in combinations_with_replacement([int(x) for x in T], n):
                a = sum(group)
                assert a not in sums
                sums.add(a)
    return t, s, w


def check(b):
    p = b-1
    t, s, w = offsets(b)
    u = [(2*a+d)/3 for a, d in zip(band(b, 1), band(b, 2))]
    Q = F(5, b)-3*u[0]
    A = [Q]+[(F(5, b)-3*v)/2 for v in u[1:-1]]
    assert sum(A) == 1 and F(3, 2) <= (p-1)*Q and Q <= F(11, 100)
    assert min(A[1:])*(p-1) >= F(3, 4)
    X = 10*Q/17
    Y = (Q-(1-s)*X)/s
    lower = F(1, 2*(p-1))
    old = [X]+[(1-X)/(p-1)]*(p-1)
    old_bad = min(old) < lower or any(
        (a-(1-s)*x)/s - EPS*v < lower for a, x, v in zip(A, old, w))
    assert old_bad == (b in EXCEPTIONS), b
    central = [Y]+[(1-Y)/(p-1)]*(p-1)
    outer = [(a-s*y)/(1-s) for a, y in zip(A, central)]
    assert outer[0] == X <= F(1, 2) and Y <= F(447, 1000)
    assert (p-1)*min(central) >= F(553, 1000)
    assert min(outer) >= lower and sum(outer) == 1
    states = [[y+EPS*((i == j)-v) for i, (y, v) in enumerate(zip(central, w))]
              for j in range(p)]
    assert all(min(a) >= lower and sum(a) == 1 for a in states)
    # Direct evaluation of the map at t⁰, including both endpoint digits.
    mean = [sum((t[l+1]-t[l])*states[l][i] for l in range(p)) for i in range(p)]
    S = [(1-t[0])*X] + [(1-s)*outer[i]+mean[i] for i in range(1, p)]
    S.append(mean[0]+(2*t[0]-t[-1])*X)
    assert sum(S) == 1 and all(2*x+3*y == F(5, b) for x, y in zip(S, u))
    # Differentiate the displayed affine formula, including column q.
    # Deleting row p and column q leaves a block triangular matrix with
    # a scalar block -X and an upper bidiagonal block of diagonal -EPS.
    seq = [outer]+states+[outer]
    for j in range(p+1):
        v = [a-d for a, d in zip(seq[j], seq[j+1])]
        col = [-X if j == 0 else 0] + v[1:] + [v[0]+(X if j == 0 else 0)]
        assert sum(col) == 0 and sum(map(abs, col)) <= 3
        if 0 < j < p:
            assert all(col[i] == EPS*((i == j-1)-(i == j)) for i in range(1, p))
        if j < p:
            assert col[j] == (-X if j == 0 else -EPS)
            assert not any(col[:max(0, j-1)])
    assert (1+3/X)/EPS <= 120*p
    return min(min(outer), min(map(min, states))) * (p-1)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Assertions must be enabled.")
    results = [(check(b), b) for b in [*range(20, 72), 100, 215, 216]]
    print(len(results), "exact design checks passed, including all", len(EXCEPTIONS),
          "original exceptions.")
    x, b = min(results)
    print("Smallest tested (p-1) times marginal =", x, "at b =", b)
