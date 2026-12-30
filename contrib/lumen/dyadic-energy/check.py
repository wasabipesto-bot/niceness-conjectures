# Contributor: Lumen, model GPT-6
"""Exact shell tests and a second calculation of the full energy by sample pairs."""
from cmath import exp
from collections import Counter
from fractions import Fraction as F
from itertools import product
from math import ceil, cos, fsum, pi, tau

stats = Counter()


def height(p):
    return max(abs(p[0]), abs(p[1]))


def parts(L):
    # Use the punctured square as an independent specification.
    S = set(product(range(-L, L+1), repeat=2)) - {(0, 0)}
    assert len(S) == (2*L+1)**2 - 1
    seen = set()
    out = []
    for j in range(L.bit_length()):
        K = 2**j
        assert K <= L
        top = min(L, 2*K-1)
        T = {p for p in product(range(-top, top+1), repeat=2) if height(p) >= K}
        assert len(T) == (2*top+1)**2 - (2*K-1)**2
        assert all(height(p).bit_length() == j+1 for p in T)
        assert T.isdisjoint(seen)
        seen.update(T)
        out.append((K, T))
    assert seen == S
    assert sum(K for K, _ in out) == 2**L.bit_length() - 1 <= 2*L
    stats["cutoffs"] += 1
    stats["frequencies"] += len(S)
    return S, out


def wave(x):
    return exp(1j*tau*float(x % 1))


def kernel(x, L):
    return 1 + 2*fsum(cos(tau*float((a*x) % 1)) for a in range(1, L+1))


def pair_total(row, L):
    # Product of the two symmetric Fourier sums, minus the zero character.
    n = len(row)
    diag = n*((2*L+1)**2-1)
    lower = fsum(kernel(x-a, L)*kernel(y-b, L)-1
                 for j, (x, y) in enumerate(row) for a, b in row[:j])
    return (diag + 2*lower)/(n*n)


def energy(L, S, blocks, case):
    m = max(1, 6*L) + case
    w = F(1, 4*m)
    N, xi, beta = [(F(8*m), F(0), F(1)), (10*m+F(3, 7), F(5, 9), F(1, 7)),
                   (F(9*m), F(1500), F(3, 5))][case]
    R = N*beta
    assert 24*L*w <= 1 and N*w >= 2
    rows = [[] for _ in range(m)]
    size = 0
    for j in range(ceil(N/2-xi), ceil(3*N/4-xi)):
        t = (j+xi)/N
        i = int((t-F(1, 2))//w)
        assert 0 <= i < m
        rows[i].append((R*t*t, R*t*t*t))
        size += 1
    weights = [F(len(row), size) for row in rows]
    assert sum(weights) == 1 and all(len(row) >= 2 for row in rows)
    stats["unequal weights"] += len(set(weights)) > 1
    partial = {p: 0.0 for p in S}
    measured, independent = [], []
    for row, weight in zip(rows, weights):
        powers = [{a: (wave(a*x), wave(a*y)) for a in range(-L, L+1)} for x, y in row]
        def square(u, v):
            return abs(sum(z[u][0]*z[v][1] for z in powers)/len(row))**2
        A = {p: square(*p) for p in S}
        direct = fsum(A.values())
        pairs = pair_total(row, L)
        assert abs(direct-pairs) < 1e-8
        measured.append(float(weight)*direct)
        independent.append(float(weight)*pairs)
        for p in S:
            partial[p] += float(weight)*A[p]
    H = sum(F(1, i+1) for i in range(m))
    assert H <= m.bit_length()
    def rate(K, h):
        return ((32448+194688*float(h))/float(w*w*R)
                + 6912*K**(5/3)/float(w*R*R)
                + 61406100*pi*pi/(float(w)*float(R)**(2/3)))
    exact = 2**L.bit_length()-1
    for T in [S, {p for p in S if (3*p[0]+p[1]) % 7 < 2}, set()]:
        sums = []
        for K, modes in blocks:
            assert 24*K*w <= 1
            val = fsum(partial[p] for p in T & modes)
            assert val <= K*rate(K, H) <= K*rate(L, H)
            sums.append(val)
        combined = fsum(sums)
        assert abs(combined-fsum(partial[p] for p in T)) < 1e-8
        if S == T:
            assert abs(combined-fsum(measured)) < 1e-8
            assert abs(combined-fsum(independent)) < 1e-8
        assert combined <= exact*rate(L, H) <= 2*L*rate(L, m.bit_length())
        stats["subsets"] += 1
    stats["grids"] += 1
    stats["cells"] += m
    stats["sample-mode pairs"] += size*len(S)


for L in sorted(set(range(18)) | {2**j+k for j in range(5, 9) for k in [-1, 0, 1]}):
    S, blocks = parts(L)
    if L <= 9 or 15 <= L <= 17:
        for case in range(3):
            energy(L, S, blocks, case)
print(dict(stats))
