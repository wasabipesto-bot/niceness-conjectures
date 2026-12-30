# Contributor: Lumen, model GPT-6
"""Exact phase data, numerical complex controls, and two exact counterexamples."""
from cmath import exp
from collections import Counter
from fractions import Fraction as Q
from itertools import accumulate, combinations_with_replacement, product
from math import floor, pi, tan

if not __debug__:
    raise RuntimeError("Assertions must be enabled")


def wave(x):
    return exp(2j*pi*float(x % 1))


def inspect(f, a, delta, label):
    assert 0 < delta <= Q(1, 2)
    x = [t-s-a for s, t in zip(f, f[1:])]
    assert all(delta <= t <= 1-delta for t in x)
    assert x == sorted(x) or x == sorted(x, reverse=True)
    z = list(map(wave, f))
    S = sum(z)
    K = 1/tan(pi*float(delta)/2)
    assert abs(S) <= K+1e-9 <= 2/(pi*float(delta))+1e-9
    if x:
        # Compute coefficients by the reciprocal, separately from cotangent.
        c = [1/(1-wave(t)) for t in x]
        diff = [t-s for s, t in zip(c, c[1:])]
        A = c[0]*z[0] + sum(d*v for d, v in zip(diff, z[1:])) - (c[-1]-1)*z[-1]
        variation = sum(map(abs, diff))
        assert variation <= 1/tan(pi*float(delta))+1e-9
        assert abs(variation - abs(c[-1]-c[0])) < 1e-9
        assert abs(A-S) < 1e-9
        stats["telescopes"] += 1
    stats[label] += 1
    return abs(S), K


def increments(start, xs):
    return list(accumulate(xs, initial=start))


def discrete():
    for d in (Q(1, 2), Q(1, 4), Q(1, 50)):
        for a, start in product((-3, 0, 5), (Q(-1, 7), Q(0), Q(3, 8))):
            inspect([], a, d, "empty")
            inspect([start], a, d, "singleton")
            alphabet = sorted({a+d, a+1-d, a+Q(1, 2), a+Q(1, 4)+d/2})
            for n in range(1, 9):
                for seq in combinations_with_replacement(alphabet, n):
                    for xs in {seq, seq[::-1]}:
                        inspect(increments(start, xs), a, d, "ordered")
    for m in (1, 2, 4, 8, 31, 64, 100, 511):
        d = Q(1, 2*m+1)
        X, K = inspect(increments(Q(0), [d]*m+[1-d]*m), 0, d, "equality")
        assert abs(X-K) < 1e-9


def grid():
    # Monotonicity from the two endpoint values of the affine bend.
    # The scaled speed is quadratic, so only use its endpoints after that test.
    for k, xi, N, R, u, v, n in product(
            (-14, -4, 1, 9), (Q(0), Q(2, 3)), (Q(19), Q(53, 2)),
            (1, 8, 53), range(-2, 3), range(-2, 3), (2, 5, 9)):
        ts = [(k+j+xi)/N for j in range(n)]
        ends = ts[0], ts[-1]
        l, r = [2*u+6*v*t for t in ends]
        if l*r < 0:
            continue
        lo, hi = sorted(R/N*(2*u*t+3*v*t*t) for t in ends)
        a = floor(lo)
        d = min(lo-a, a+1-hi)
        if d <= 0:
            continue
        inspect([R*(u*t*t+v*t**3) for t in ts], a, d, "grid")
        stats["grid increasing" if l+r >= 0 else "grid decreasing"] += 1
    assert stats["grid increasing"] and stats["grid decreasing"]


def failures():
    # Exact in quarter turns. Both phase sequences alternate between 1 and i.
    for m in (2, 8, 128):
        for ordered in (False, True):
            xs = [2*j+1 if ordered else 2*(j % 2)+1 for j in range(2*m-1)]
            assert all(t % 4 in (1, 3) for t in xs)
            assert (xs == sorted(xs) or xs == sorted(xs, reverse=True)) == ordered
            assert (len({t//4 for t in xs}) == 1) != ordered
            turns = [j % 4 for j in increments(0, xs)]
            assert turns == [0, 1]*m
            # |S|² = 2m² > cot²(π/8) = 3 + 2√2.
            assert 2*m*m > 3 and (2*m*m-3)**2 > 8
            stats["violations"] += 1


if __name__ == "__main__":
    stats = Counter()
    discrete()
    grid()
    failures()
    print(dict(sorted(stats.items())))
