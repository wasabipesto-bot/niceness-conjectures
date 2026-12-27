# Contributor: Lumen, model GPT-6
"""Exact controls for issue 189. Finite tests are separate from the proof."""
from collections import Counter
from fractions import Fraction
from math import gcd
from random import Random

counts = Counter()
rng = Random(189)
if not __debug__:
    raise RuntimeError("Run without -O so that assertions are enabled")


def old_exponent():
    # Test only the proposed implication between upper bounds.
    L = 2_500_000
    assert Fraction(L, 550**2) == Fraction(1000, 121)
    assert 130**8 < Fraction(1000, 121)**40
    r = 10**10
    b, T = r**6, 1600
    K = 4 * (T*T // L)
    assert 0 < K and K**6 <= b
    assert T**24 <= 130**24*b and T**80 <= 550**80*b
    grid = 17 + Fraction((2*b+3)*K*T, r**5)
    wrong = 17 + Fraction(12*T**3, L*r)
    correct = 17 + Fraction(12*T**3*r, L)
    assert wrong < 1000 < grid <= correct
    print("old-power test: wrong < 1000 < raw grid bound <= positive-power bound")


def line_test(b, M, K, A, S):
    assert b**3 % M == 0 and M*max(S) <= b*b
    Q = b**3 // M
    e = {z: (A*z + Q//2)//Q for z in S}
    R = {z: A*z - Q*e[z] for z in S}
    assert all(M*abs(t) <= b*K for t in R.values())
    if not any(R.values()):
        counts["zero only"] += 1
        return
    x = next(z for z in S if R[z])
    assert x > 0
    def det(i, j):
        return i*e[j]-j*e[i]
    for i in S:
        for j in S:
            assert M*abs(det(i, j)) <= 2*K
    y = next((z for z in S if det(x, z)), None)
    if y is not None:
        assert M <= 2*K
        assert len({(det(x,z), det(y,z)) for z in S}) == len(S) <= (4*K+1)**2
        counts["two independent"] += 1
    else:
        v = x // gcd(x, R[x])
        V = M*v
        W = min(b*b//V, b*K//M)
        assert all(z % v == 0 and z//v <= W for z in S)
        assert len({z//v for z in S}) == len(S)
        counts["one line"] += 1
        counts["step above one"] += int(v > 1)
    counts["M does not divide B"] += int(b*b % M != 0)
    counts["closed endpoint"] += int(any(M*abs(t) == b*K for t in R.values()))


def linear_controls():
    for b in range(3, 35):
        for M in range(1, min(14, b*b)):
            if b**3 % M:
                continue
            Q = b**3 // M
            for K in (1, 4):
                for A in (0, 1, -1, 3, Q//2+1, Q//3-1, Q//5, rng.randrange(Q)):
                    hits = [i for i in range(1+b*b//M)
                            if M*min(A*i % Q, -A*i % Q) <= b*K]
                    line_test(b, M, K, A, hits)
                    if len(hits) > 4:
                        line_test(b, M, K, A, hits[::3])
                        line_test(b, M, K, A, hits[:4])
    for key in ("one line", "two independent", "step above one", "closed endpoint",
                "zero only", "M does not divide B"):
        assert counts[key]


def pack(ranks, W, p):
    assert 54*p < len(ranks) <= 108*p
    r = min(range(0, 54*p, 6*p), key=lambda i: ranks[i+6*p]-ranks[i])
    assert 9*(ranks[r+6*p]-ranks[r]) <= W
    assert all(ranks[i+p]-ranks[i] >= p for i in (r+2*p, r+3*p))
    for a in (r, r+4*p):
        gap = min(ranks[j+2]-ranks[j] for j in range(a, a+2*p, 2))
        assert 9*p*gap <= W
    counts["packed lists"] += 1


def scale_controls():
    for n in range(55, 433):
        p = (n-1)//54
        W = 1000*n
        pack(list(range(n-1))+[W], W, p)
        pack(sorted(rng.sample(range(W+1), n)), W, p)
        pack([1000*i for i in range(n)], W, p)
    # Artificial numerical inputs at the first integer beyond the old cutoff
    # and at very large bases. No assumption of realizing a window rectangle.
    cutoff = 1000**40//121**40
    for b in (cutoff+1, 10**60, 10**240):
        for M in (1, 2, 8, 1000):
            for K in (4, 8, 64):
                limit = b**10*M**3
                # Exact floor sixth root by integer bisection.
                lo, hi = 0, 1 << ((limit.bit_length()+5)//6)
                while lo+1 < hi:
                    mid = (lo+hi)//2
                    if mid**6 <= limit:
                        lo = mid
                    else:
                        hi = mid
                m = lo
                lo, hi = 0, b*b
                while lo+1 < hi:
                    mid = (lo+hi)//2
                    if (m*mid)**3 <= 1000**3*b**7:
                        lo = mid
                    else:
                        hi = mid
                n = hi
                assert 55 <= n and m**6 <= b**10*M**3 and K**6 <= b
                assert (m*(n-1))**3 <= 1000**3*b**7 < (m*n)**3
                for V in (M, M*(b//K), M*(b*b//(n*M))):
                    W = min(b*b//V, b*K//M)
                    if W < n-1:
                        continue
                    k = 1 + 8000*b**3//(n*n*V*V)
                    p = (n-1)//54
                    assert 0 < k < m and 2*b**3 < 3*k*V*V*p*p
                    assert 5184*k*V**2*W**3 <= b*b*m*n**3
                    counts["k=1" if k == 1 else "k>1"] += 1
    assert counts["k=1"] and counts["k>1"]


def window_controls():
    for b in range(2, 10):
        B, q = b*b, b**3
        for y in range(B):
            prev = {}
            for u in range(B, q):
                H = (u*B+y)**3 // (b*B**2)
                key = H % B
                if key in prev:
                    x, Hx = prev[key]
                    a = 3*(u-x)
                    L = 3*B*(u*u-x*x)
                    C = B**2*(u**3-x**3)
                    V = rng.randrange(1, B)
                    w, y0 = divmod(y, V)
                    P = a*V**2*w*w + (2*a*y0+L)*V*w + a*y0**2+L*y0+C
                    assert B*P == (u*B+y)**3-(x*B+y)**3
                    assert abs(P-q*B*((H-Hx)//B)) < q
                    counts["recentered pairs"] += 1
                prev[key] = u, H
    assert counts["recentered pairs"]


if __name__ == "__main__":
    old_exponent()
    linear_controls()
    scale_controls()
    window_controls()
    for key in sorted(counts):
        print(key, counts[key])
