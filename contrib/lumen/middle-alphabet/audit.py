"""Exact numerical inequalities and finite checks in PROOF.md, Python 3."""
from fractions import Fraction as F
from math import factorial, gcd
from random import Random


def log_bounds(x):
    # 0 < x < 1. Expand -log x via twice atanh, with a geometric tail.
    assert 0 < x < 1
    t = (1-x)/(1+x)
    lo = 2*sum(t**i/i for i in range(1, 101, 2))
    return -lo-2*t**101/101/(1-t*t), -lo


def exp_bounds(x):
    assert 0 < x <= 1
    hi = sum((-x)**i/factorial(i) for i in range(21))
    return hi-x**21/factorial(21), hi


def constants():
    a, b, c = F(1, 5), F(2, 5), F(4, 5)
    la, ua = log_bounds(a)
    lb, ub = log_bounds(b)
    lc, uc = log_bounds(c)
    ld, ud = log_bounds(1-b)
    assert F("0.62314355") < b-(c+b)*uc+b*lb-a*ua
    assert b-(c+b)*lc+b*ub-a*la < F("0.62314356") < F("0.624") < F("0.85")
    assert F("1.4549201") < b-2*b*ub-a*ua
    assert b-2*b*lb-a*la < F("1.4549202") < F("1.455")
    assert F("1.0730116") < b-b*ub-(1-b)*ud
    assert b-b*lb-(1-b)*ld < F("1.0730117") < F("1.074")
    l1, u1 = exp_bounds(F(1))
    l2, u2 = exp_bounds(F(1, 2))
    assert F("0.5573877") < b+b*(1-u2) <= b+b*(1-l2) < F("0.5573878")
    assert F("0.6838118") < b+b*(1-u2)+a*(1-u1)
    assert b+b*(1-l2)+a*(1-l1) < F("0.6838119")
    assert F("0.779272") < 1-(1-b)*u1 <= 1-(1-b)*l1 < F("0.779273")
    # Fixed powers of E in §2, with a factor E for large absolute constants.
    assert 2*2+1 == 5 and 6*2+2*2+1 == 17
    assert 2+5 == 7 and 17+2*7+1 == 32 and 5+8+1 == 14
    assert 14+2 == 16 and 16+2*2+1 == 21 and 14+3+1 < 40
    assert 2*40+1 == 81 and 81-1000 < -1
    print("analytic constant enclosures passed")


def grids():
    grids = proper = shifts = 0
    rng = Random(291)
    for b in range(2, 17):
        for s, m, w in ((1, 2, 3), (1, 3, 4), (2, 3, 4)):
            S, P, W = b**s, b**m, b**w
            for q in range(1, 21):
                K = q*S
                jump = W//gcd(W, K)
                seen = set()
                for h in range(jump, W, jump):
                    k, rem = divmod(K*h, W)
                    assert not rem and 0 < k < K and k not in seen
                    assert K*min(h, W-h) == W*min(k, K-k)
                    seen.add(k)
                # Sum the 1/(2 P ||alpha||) majorants on both grids exactly.
                actual = sum(F(K, 2*P*min(k, K-k)) for k in seen)
                all_grid = sum(F(K, 2*P*min(k, K-k)) for k in range(1, K))
                assert actual <= all_grid
                grids += 1
                proper += W % K != 0
                for _ in range(10):
                    n = rng.randrange(b**5)
                    H = rng.randrange(1, b**2)
                    Q = b-1
                    d = H*S*Q
                    delta = lambda e: ((n+q*Q+d)**e-(n+q*Q)**e)-((n+d)**e-n**e)
                    assert delta(3) % (q*S) == 0
                    assert delta(2) == 2*H*S*Q**2*q
                    shifts += 1
    print("grids", grids, "not dividing original modulus", proper, "strides", shifts)


def masks():
    # Check a concrete positive remaining density at finite sample sizes.
    rng = Random(292)
    checked = stalled = 0
    for b in (60, 72, 90, 96, 120, 180, 210, 300, 420, 600):
        L = (b+3)//5
        for num in (45, 80):
            U = {1, 2, b-1, b-2}
            U.update(rng.sample(sorted(set(range(b))-U), b*num//100-4))
            V = sorted(set(range(b))-U)
            M = set(V[:L])
            assert len(M) == L and not U & M
            # Independent integer reconstruction of the allowed low labels.
            a, B = b-1, b*b
            available = U - {1, 2, b-1, b-2}
            for k in range(2, b//5):
                candidates = []
                for d in range(b):
                    A = (a*a//B-2*d) % b
                    C = (a**3//B+3*d) % b
                    if A != C and A in available and C in available:
                        candidates.append((d, A, C))
                if not candidates:
                    stalled += 1
                    break
                d, A, C = rng.choice(candidates)
                available.difference_update([A, C])
                a += d*B
                B *= b
                low = {a**e//b**i % b for i in range(k+1) for e in (2, 3)}
                assert len(low) == 2*(k+1) and low == U-available and not low & M
                checked += 1
    print("restricted prefix extensions", checked, "naive paths stalled", stalled, "of 20")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Assertions must be enabled.")
    constants()
    grids()
    masks()
