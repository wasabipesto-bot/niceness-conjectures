"""Contributor: Lumen, model GPT-6. Exact checks of the slow-unit phase test."""
from fractions import Fraction as Q
from math import floor


def depth(h):
    return Q(31, 100) + Q(3, 10)*h


def edges(h, eps):
    return 1-depth(h-eps), 1+depth(h-eps)-h-eps


def line():
    tests = 0
    for i in range(51):
        h = 1 + Q(i, 100)
        L, R = edges(h, 0)
        assert 0 <= L < R <= 1
        assert 1-(R-L) == Q(2, 5)*h + Q(19, 50)
        for x in [L, R] + [Q(k, 200) for k in range(200)]:
            # Allow every fast cell, including the third one.
            usable = [k for k in range(4)
                      if min(x+h, k+1)-max(x, k) >= depth(h)]
            assert bool(usable) == (x <= L or x >= R)
            if x == L:
                assert usable == [0]
            if x == R:
                assert usable == [1]
            tests += 1
    h, eps = Q(6, 5), Q(1, 100)
    L, R = edges(h, 0)
    x, beta = R-eps/2, h+eps
    assert L < x < R and x+beta >= 1+depth(beta)
    assert x >= edges(h, eps)[1]  # ignoring drift loses a valid child
    print(f"{tests} line tests, 102 endpoint ties, both branch and drift controls passed")


def curved(p, s, b):
    # m=b^2. At t=i/b, the square power is integral in child units.
    m, eps = b*b, Q(16, b)
    successes = drift = later = 0
    for i in range(b//2, b):
        t = Q(i, b)
        if not (t < Q(2, 3) if p == 2 else Q(2, 3) <= t < Q(199, 200)):
            continue
        x, y = m*t**p, m*t**s
        k = floor(y)
        A, r = divmod(k, b)
        if A < Q(b, 8) or A+1 > b:
            continue
        beta = Q(p, s)*t**(p-s)
        end = x+depth(beta)
        if end > floor(x)+1 or end**s > m**s * Q(k+1, m)**p:
            continue
        # Freeze the slope at a different nearby point in this parent if possible.
        u = t + Q(1, 4*m)
        if not (A <= b*u**s <= A+1 and 1 <= Q(p, s)*u**(p-s) <= Q(3, 2)):
            u = t
        h = Q(p, s)*u**(p-s)
        assert 1 <= h <= Q(3, 2) and abs(beta-h) <= eps
        L, R = edges(h, eps)
        assert 0 <= L < R <= 1
        # Compare the potentially irrational left fast coordinate by s-th powers.
        start_power = m**s * Q(b*A+r, m)**p
        lo, hi = 0, m
        while hi-lo > 1:
            mid = (lo+hi)//2
            if mid**s <= start_power:
                lo = mid
            else:
                hi = mid
        assert lo**s <= start_power < (lo+1)**s
        if lo == floor(x):
            assert start_power <= (lo+L)**s
        else:
            assert lo < floor(x) and start_power >= (lo+R)**s
            later += 1
        successes += 1
        drift += h != beta
    assert successes and drift
    print(f"q={p}/{s}, {successes} curved witnesses, {later} later, {drift} shifted slopes")


if __name__ == "__main__":
    line()
    curved(2, 3, 6000)
    curved(3, 2, 6000)
