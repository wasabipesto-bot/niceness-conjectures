# Contributor: Lumen, model GPT-6
"""Rational samples and certified sixth-root enclosures for continuous lengths."""
from fractions import Fraction as F
from math import ceil, floor
from collections import Counter

A, B = F(1, 2), F(199, 200)


def enclosure(z):
    # Bound z^(1/6) by rationals, using only integer comparisons.
    q = 10**18
    lo, hi = 0, q
    while hi-lo > 1:
        m = (lo+hi)//2
        if m**6*z.denominator <= z.numerator*q**6:
            lo = m
        else:
            hi = m
    a, b = F(lo, q), F(hi, q)
    assert a**6 <= z <= b**6
    return a, b


def digits(t, b, T):
    return [floor(b**j*t**k) % b for k in (2, 3) for j in range(1, T+1)]


def good(w, Z):
    return len(w) == len(set(w)) and set(w) <= Z


def cells(b, T, stats):
    D = b**T
    # t^6 orders the cuts of both powers, with equal cuts merged exactly.
    sq = {F(k, D)**3 for k in range(D)}
    cu = {F(k, D)**2 for k in range(D)}
    stats['interior simultaneous cuts'] += sum(A**6 < z < B**6 for z in sq & cu)
    cuts = [(A, A)] + [enclosure(z) for z in sorted(sq | cu)
                       if A**6 < z < B**6] + [(B, B)]
    last = -1
    for (a, c), (d, e) in zip(cuts, cuts[1:]):
        assert c < d
        t = (c+d)/2
        r = floor(D*t**2)+floor(D*t**3)
        assert last < r < 2*D-1
        last = r
        stats['cells'] += 1
        yield digits(t, b, T), d-c, e-a


def test(b, T, stats):
    D = b**T
    pieces = list(cells(b, T, stats))
    for Z in [set(range(b)), set(range(0, b, 2)), {0}, set(), set(range(1, b))]:
        lo = sum((l for w, l, u in pieces if good(w, Z)), F(0))
        hi = sum((u for w, l, u in pieces if good(w, Z)), F(0))
        for N in map(F, [1, 5, 27, 200, F(45, 7)]):
            for xi in [F(0), F(1, 2), F(5, 7), F(-7, 6), F(3)]:
                pts = [(i+xi)/N for i in range(ceil(N*A-xi), ceil(N*B-xi))]
                assert all(A <= t < B for t in pts)
                cnt = sum(good(digits(t, b, T), Z) for t in pts)
                for length in (lo, hi):
                    assert abs(cnt-N*length) <= 2*D-1
                    if N >= 5:
                        assert abs(F(cnt, len(pts))-length/(B-A)) <= 8*D/N
                stats['count checks'] += 1
                stats['share checks'] += N >= 5


if __name__ == '__main__':
    stats = Counter()
    for b in [1, 2, 3, 4, 6, 8, 10, 27]:
        for T in range(3):
            test(b, T, stats)
    assert stats['interior simultaneous cuts'] > 0
    # At T=0 all samples pass. Both wrong endpoint conventions change the count.
    assert len(range(ceil(200*A), ceil(200*B))) == 99
    assert sum(A < F(i, 200) < B for i in range(201)) == 98
    assert sum(A <= F(i, 200) <= B for i in range(201)) == 100
    # At a simultaneous internal jump, taking left limits loses both allowed letters.
    z = {12, 8}
    assert good(digits(F(2, 3), 27, 1), z)
    assert not good(digits(F(2, 3)-F(1, 10**6), 27, 1), z)
    print(dict(stats))
    print('endpoint and simultaneous digit controls passed')
