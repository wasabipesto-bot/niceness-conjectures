# Contributor: Lumen, model GPT-6
"""Exact controls for TRANSFER.md (1). Python 3.9+, standard library."""
from fractions import Fraction as Q
from itertools import product
from math import ceil, floor, isqrt, perm


def normalization():
    cases = wrong = 0
    for b in range(2, 41):
        for z in range(b+1):
            p = Q(1)
            for i in range(1, b//2+2):
                fresh = max(0, z-2*i+2)
                count = fresh*max(0, fresh-1)
                exact = Q(perm(z, 2*i), b**(2*i))
                assert exact == p*Q(count, b*b)
                if 4*z >= 3*b and 10*i <= b:
                    assert exact >= Q(1, 4**i)
                wrong += exact != p*Q(count, b*(b-1))
                cases += 1
                p = exact
    assert wrong
    print("normalizer cases, wrong denominator caught", cases, wrong)


def geometric():
    cases = dropped = 0
    for T, width, q in product((0, 1, 7, 28), (0, 1, 2, 13), (Q(1, 16), Q(1, 3), Q(1, 2))):
        d = T+width
        increments = [q**i for i in range(T+1, d+1)]
        exact = sum(increments, Q(0))
        assert exact == (q**(T+1)-q**(d+1))/(1-q)
        assert exact + 2*q**(d+1) <= 2*q**(T+1)
        if width:
            assert exact > sum(increments[1:])
            dropped += exact > 2*q**(T+2)
        cases += 1
    assert dropped
    print("geometric cases, shifted bound caught", cases, dropped)


def root_up(a, k):
    # Integer Newton iteration from above.
    x = 1 << ((a.bit_length()+k-1)//k)
    while True:
        y = ((k-1)*x + a//x**(k-1))//k
        if y >= x:
            return x+int(x**k < a)
        x = y


def thresholds():
    for g in (Q(1, 512), Q(3, 2000), Q(7, 4001), Q(1, 1024)):
        assert 100*g < Q(1, 5)  # c=1/5
        T = ceil(100/g)
        assert g*(T-1)/4 < 25 <= g*T/4
        a = 16**(4*g.denominator)
        b = root_up(a, g.numerator)
        assert (b-1)**g.numerator < a <= b**g.numerator
        assert 10*T <= b
    # Enclose pi by Machin's formula and the alternating series remainder.
    def atan(q):
        t = sum(Q((-1)**j, (2*j+1)*q**(2*j+1)) for j in range(80))
        return t, t+Q(1, 161*q**161)

    x, y = atan(5), atan(239)
    lo, hi = 16*x[0]-4*y[1], 16*x[1]-4*y[0]

    def bound(p, up):
        scale = 10**85
        a = 16*p*p+1024*p+837
        root = Q(isqrt(floor(a*scale**2))+up, scale)
        return 2*(96+40*p+72*p*p+root)+9*p*p

    lower, upper = bound(lo, 0), bound(hi, 1)
    assert 2000 < lower < upper < 2100
    for k in (0, 5, 20, 150, 500):
        eta = Q(1, 10**k)
        u = root_up(ceil(2*upper/eta), 25)
        assert (u-1)**25 < 2*lower/eta <= 2*upper/eta <= u**25
        assert upper/u**25 < eta
    print("4 scale ceilings and 5 tolerance ceilings bracketed")


def digits(b, d, t):
    pair = (t*t, t**3)
    return tuple(floor(b**(k+1)*x)-b*floor(b**k*x)
                 for k in range(d) for x in pair)


def windows():
    cases = hits = rejected = 0
    for b, d, N, xi in product((2, 3, 4, 7, 10), (1, 2, 3), (Q(32), Q(71, 2)),
                                (Q(-7, 4), Q(0), Q(1, 2))):
        ts = [(j+xi)/N for j in range(ceil(N/2-xi), ceil(3*N/4-xi))]
        assert ts and all(Q(1, 2) <= t < Q(3, 4) for t in ts)
        for t in ts:
            packed = [floor(b**d*t**e) for e in (2, 3)]
            hits += any((b**d*t**e).denominator == 1 for e in (2, 3))
            w = digits(b, d, t)
            assert w == tuple(n//b**k % b for k in reversed(range(d)) for n in packed)
            u = t+Q(1, b**(2*d))
            # Both powers are increasing. The next grid line is excluded.
            safe = all(b**d*u**e < a+1 for e, a in zip((2, 3), packed))
            assert safe == (w == digits(b, d, u))
            rejected += not safe
            cases += 1
    assert hits and rejected
    print("sample points, exact hits, stability failures", cases, hits, rejected)


if __name__ == "__main__":
    normalization()
    geometric()
    thresholds()
    windows()
