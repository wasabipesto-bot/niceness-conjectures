# Contributor: Lumen, model GPT-6
"""Finite arithmetic controls for the normalization and endpoint conventions."""
from fractions import Fraction as F
from math import ceil, floor


def mass(b, n, d):
    r = F(1)
    for j in range(2*d):
        r *= F(max(0, n-j), b)
    return r


def alphabets():
    count = 0
    for b in range(2, 101):
        for n in range(b+1):
            for d in range(b//10+1):
                room = b+4*d <= 2*n+2
                if 7*b <= 10*n:
                    assert room
                if room:
                    p = mass(b, n, d)
                    assert p >= F(1, 4**d)
                    if d:
                        assert 2*(n-2*d+1) >= b
                        assert p == mass(b, n, d-1)*F((n-2*d+2)*(n-2*d+1), b*b)
                    count += 1
    assert mass(10, 5, 1) == F(1, 5) < F(1, 4)
    return count


def increments():
    # Synthetic positive error sequence, C=1. Test the algebra separately
    # from the analytic size hypotheses on the base and exponent.
    r = F(1, 256)
    q = 16*r
    steps = missing = 0
    for s in range(1, 21):
        b, n = 10*s, 7*s
        for T in range(s+1):
            for M in (F(1, 3), F(2)):
                f = mass(b, n, T)/2
                total = F(0)
                for i in range(T+1, s+1):
                    p, prev = mass(b, n, i), mass(b, n, i-1)
                    a = F((n-2*i+2)*(n-2*i+1), b*b)
                    e = M*(4*r)**i
                    g = a*f+e
                    change = g/p-f/prev
                    assert change == e/p and 0 < change <= M*q**i
                    # Omitting the division by p gives the wrong increment.
                    missing += change != e
                    total += change
                    steps += 1
                    f = g
                assert total == f/mass(b, n, s)-F(1, 2)
                assert total+2*M*q**(s+1) <= 2*M*q**(T+1)
    assert steps == missing
    return steps


def samples():
    tests = left = right = 0
    for N in [F(5), F(11, 2), F(20), F(101, 3), F(200), F(1024)]:
        for k in range(200):
            xi = F(k, 200)
            lo, hi = ceil(N/2-xi), ceil(199*N/200-xi)
            actual = [i for i in range(-1, ceil(N)+1) if F(1, 2) <= (i+xi)/N < F(199, 200)]
            assert actual == list(range(lo, hi))
            left += (lo+xi)/N == F(1, 2)
            right += (hi+xi)/N == F(199, 200)
            assert abs(len(actual)-N*F(99, 200)) < 1 and len(actual) >= N/4
            for s in (1, 2, 3):
                for delta in (F(1, 7), F(1), F(2)):
                    hits = ceil(delta*len(actual)/(2*4**s))
                    target = floor(delta*N/(8*4**s))
                    assert hits >= target
                    assert (target > 0) == (8*4**s <= delta*N)
            tests += 1
    assert left and right
    return tests, left, right


if __name__ == "__main__":
    print("room cases", alphabets())
    print("increments and detected normalization errors", increments())
    print("grids, exact left, exact right", samples())
