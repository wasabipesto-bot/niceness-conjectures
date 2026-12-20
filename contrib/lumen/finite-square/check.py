"""Contributor: Lumen, model GPT-6. Independent exact controls, not proof by sampling."""
from collections import Counter
from fractions import Fraction as F
from math import gcd

M = 16_000_000
# T ≥ m/20 - 4, L ≥ m/40 - 3. sqrt(T) > 894.
assert M // 20 - 4 > 894**2
assert F(1, 20) - F(4, M) > F(1, 4000) / F(5001, 10**6)
assert F(18, 4000) + F(1, 4*894) < F(5001, 10**6)
assert F(1, 40) - F(3, M) > F(2499, 100000) > F(1, 41)
assert F(1, 50) + F(1, M) < F(401, 1000)*(F(1, 20)-F(4, M))
upper = F(5001, 10**6) + F(61, 17*4000)
lower = F(2499, 100000)*(F(2, 5)*F(599, 1000) - F(1, M))
assert upper < F(59, 10000) < lower
print("off-row upper, on-row lower, margin", upper, lower, lower-upper)


def dist(r, n):
    return min(r % n, (-r) % n)


def corr(m, d, L, K, n):
    # Physical pairs versus the inverse transform of the two Fejér factors.
    b = m+1
    A = 2*K*d
    S = [(A*i+j) % n for i in range(L) for j in range(K)]
    direct = Counter((p-q) % n for p in S for q in S)
    inverse = Counter()
    for a in range(1-L, L):
        for u in range(1-K, K):
            inverse[(a*A+u) % n] += (L-abs(a))*(K-abs(u))
    assert direct == inverse
    return direct


checks = 0
for m in range(4, 28):
    for d in range(-min(4, m), min(4, m)+1):
        if gcd(m, d) != 1:
            continue
        L, K = min(6, (m+1)//abs(d)), 2*m
        N = 2*(m+1)*K
        c = corr(m, d, L, K, N)
        z = corr(m, d, L, K, N//m)
        assert c[0] == L*K
        for r in range(N//m):
            assert sum(c[r+i*(N//m)] for i in range(m)) == z[r]
            for h in [1, m//2, m-1]:
                # Pair two input phases differing by h/m².
                q = N//(m*m)*h
                assert (z[r]+z[(r+q) % (N//m)])*m >= 2*L*L*K*(dist(h, m)-1)
                checks += 1
        for j in range(m+1):
            assert c[(d*j*(N//m)) % N]*m >= L*K*m-j*K*m-2*j*abs(d)*L*K
print("paired grid checks", checks)

ends = 0
wraps = 0
# Test square blocks from the two actual rational expansions.
for m in [251, 263, 397, 401, 493, 641, 800, 891, 1001, 2017, 2903]:
    b, E, L = m+1, (m+9)//10, m//40-2
    for x in range(1, m):
        if gcd(x, m) > 1 or dist(x*x, m) > 10:
            continue
        d = (x*x + m//2) % m - m//2
        y = x*x * pow(m*m, -1, b**E) % (b**E)
        for s, A in [(1, 1), (-1, 3)]:
            def digit(a):
                if s == 1:
                    return b**(a+1)*x*x//(m*m) % b
                return y//b**(a-1) % b
            ds = [digit(a) for a in range(A, A+4*L)]
            assert A+4*L-1 <= A+E-5
            breaks = [i for i in range(1, 4*L) if (ds[i]-ds[i-1]-d) % b]
            assert len(breaks) <= 1
            wraps += len(breaks)
            ok = False
            for c in [L-1, 3*L-1]:
                if all(ds[c+i] == (ds[c]+d*i) % b for i in range(1-L, L)):
                    ok = True
            assert ok
            ends += 1
assert wraps
print("actual ends and exceptional steps", ends, wraps)
