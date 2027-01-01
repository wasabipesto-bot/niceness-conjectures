# Contributor: Lumen, model GPT-6
"""Rational comparisons at scale thresholds. No transcendental approximations."""
from fractions import Fraction as F
from math import ceil, floor


def scales():
    cases = 0
    for r in range(4, 105):
        for m in range(1, r//4+1):
            d = F(m, r)
            e = F(1, 8)-1/(8+d)
            c = F(1, 4)-e/2
            g = e/100
            assert 0 < 100*g < min(c, 1-4*c)
            assert 1-c+6*g < F(3, 4)+e
            T = ceil(100/g)
            assert (T-1)*g < 100 <= T*g
            assert T*e >= 10000 and T >= 64
            # Exact equality case p=10^r, Q=10^(7r+m), b=10^(8r+m).
            # Compare log_b exponents. Replace the loss log_b(b-1) by 1.
            a = F(r, 8*r+m)
            assert a == F(1, 8)-e
            s = 10**(8*r+m-1)
            assert s >= T
            for i in (T, T+1, s):
                assert i-1-2*i*a >= (F(3, 4)+e)*i
            cases += 1
    return cases


def floor_edges():
    cases = 0
    for s in range(1, 31):
        N = 8**s
        for k in (1, 2, 3, 17, 500):
            for a in (-1, 0, 1):
                z = k+F(a, N)
                alpha = z*8*4**s/N
                target = alpha*N/(8*4**s)
                L = floor(target)
                assert L == k-(a < 0)
                if target >= 1:
                    assert L >= 1 and 2*L >= target
                if ceil(8/alpha) <= s:
                    assert L >= 1
                cases += 1
    return cases


def controls():
    # Positive gap but too little depth. p=2, Q=130 and delta=1/64.
    p, Q, s = 2, 130, 26
    b = 10*s
    assert p*Q == b and p**(7*64+1) <= Q**64
    e = F(1, 8)-1/(8+F(1, 64))
    a = (F(3, 4)+e)*s
    raw = F(b**s, p**(2*s))
    assert (raw/(b-1))**a.denominator < b**a.numerator <= raw**a.denominator
    # At delta=0, p=10, Q=p^7, b=p^8. Before the residue loss
    # (b^s/p^(2s))^4 = b^(3s) exactly for all positive depths.
    p = 10
    b = p**8
    assert b**4 == p**8*b**3 and b-1 > 1
    assert F(1, 8)-F(1, 8+0) == 0


if __name__ == "__main__":
    print("rational parameters", scales())
    print("floor edges", floor_edges())
    controls()
    print("residue loss and zero-gap controls passed")
