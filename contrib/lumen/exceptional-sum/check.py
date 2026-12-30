# Contributor: Lumen, model GPT-6
"""Rational controls for #265. No claim of reaching a schedule threshold."""
from collections import Counter
from fractions import Fraction as F
from math import perm, prod


def whole(p, R, i, y):
    # Solve the congruences by adding multiples of p^i.
    P, Q, b = p**i, R**i, p*R
    pair = []
    for e in (2, 3):
        u = pow(y, e, P)
        pair.append(u+P*((-u*pow(P, -1, Q)) % Q))
    return [x//b**k % b for k in range(i) for x in pair]


def split(p, R, i, y, m):
    # Low digits and separate quotient words as in observed.
    P, Q, b = p**i, R**i, p*R
    c = pow(Q, -1, P) + 3*P
    pair = [Q*(c*y**e % P) for e in (2, 3)]
    low = [x % b**(i-m) for x in pair]
    high = [(x//b**(i-m)) % b**m for x in pair]
    out = []
    for words, size in ((low, i-m), (high, m)):
        for _ in range(size):
            out.extend(x % b for x in words)
            words = [x//b for x in words]
    return out


def weight(p, R, row):
    uses = Counter(x % R for x in row)
    if 0 in row or len(row) != len(set(row)) or max(uses.values()) > p//2:
        return F(0)
    return F(p**len(row), prod(perm(p-int(c == 0), k) for c, k in uses.items()))


def sequential(p, R, row):
    remaining = [set(range(c, p*R, R)) - {0} for c in range(R)]
    w = F(1)
    for x in row:
        pool = remaining[x % R]
        if x not in pool or p-int(x % R == 0)-len(pool) >= p//2:
            return F(0)
        w *= F(p, len(pool))
        pool.remove(x)
    return w


def gaps(p, R, row):
    mu = 1-F(len(row), p*R)
    return [mu-F(len(set(range(c, p*R, R)) - {0} - set(row)), p) for c in range(R)]


def cases(p, R, j):
    # t = 10 pR log 2. Use only both signs of the live bins in the potential.
    hits = killed = splits = 0
    lost = total = signed = F(0)
    for k in range(p**(j-1)):
        y = 2+p*k
        row = whole(p, R, j, y)
        w = weight(p, R, row)
        for m in range(j+1):
            d = split(p, R, j, y, m)
            assert d == row and sequential(p, R, d) == w
            splits += 1
        delta = gaps(p, R, row)
        bad = max(delta) >= F(1, 10)
        hits += int(bad and w > 0)
        killed += int(not w)
        V = 0
        for x in delta:
            u = 10*p*R*x
            assert u.denominator == 1
            V += F(2)**int(u) + F(2)**(-int(u))
        assert w*bad*2**(p*R) <= w*V
        lost += w*bad
        signed += w*V
        total += w
    assert lost*2**(p*R) <= signed
    print((p, R, j), "splits", splits, "killed", killed, "live bad", hits,
          "exceptional", lost/p**(j-1), "total", total/p**(j-1))
    return 0 < lost < total and lost/p**(j-1) != lost/total


def boundary():
    p, R = 20, 2
    row = [2, 4]
    assert max(gaps(p, R, row)) == F(1, 10) > max(gaps(p, R, []))
    assert weight(p, R, row) > 0
    assert max(gaps(p, R, [2, 4, 2, 4])) < F(1, 10)
    assert weight(p, R, [2, 4, 2, 4]) == 0
    assert max(gaps(p, R, [2, 4, 2, 6])) == F(1, 10)
    assert weight(p, R, [2, 4, 2, 6]) == 0
    upper = gaps(20, 4, [4, 8, 1, 5, 9, 2, 6, 10])
    assert min(upper) == -F(1, 10) and max(upper) < F(1, 10)
    two = [4, 8, 12, 1, 5, 9, 13, 2]
    assert sum(x >= F(1, 10) for x in gaps(20, 4, two)) == 2
    assert weight(20, 4, two) > 0


def intervals():
    for a, n, H in [(8, 800, 1), (9, 1129, 10)]:
        width = 100*H
        d = width*(2*n+20)-1
        assert d//width+1 == (d+1)//width
        for length in (0, 1, 2*width+1):
            s = d+length
            indices = []
            charge = F(0)
            for i in range(d, s):
                j = i-n
                assert i-i//width+(i//width-n) == j
                assert i+1-(i+1)//width+((i+1)//width-n-1) == j
                indices.append(j)
                charge += F(1, 12) + 2*F(1, 30)
            assert indices == list(range(d-n, s-n))
            assert charge == (s-d)*F(3, 20)
            if s > d:
                assert charge > (s-d)*(F(1, 12)+F(1, 30))
            assert d >= (a+3)*1000*H
    # p=2,R=1,N=2. The previous 1/b error target alone is weaker.
    assert F(1, 4)**2 == F(1, 2**4) and 2*F(1, 4) > F(1, 4)
    assert F(1, 8)**2 == F(1, 2**6) and 2*F(1, 8) == F(1, 4)
    print("threshold, sign, weight, deadline, lag, width and error controls passed")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O")
    boundary()
    rows = [cases(*x) for x in [(11, 3, 3), (13, 4, 3), (17, 4, 3), (23, 3, 3)]]
    assert any(rows)
    intervals()
