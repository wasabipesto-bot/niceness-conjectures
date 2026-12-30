# Contributor: Lumen, model GPT-6
"""Separate finite checks of the cutoffs, signed resonance and weighted energy."""
from cmath import exp
from collections import Counter
from fractions import Fraction as F
from itertools import product
from math import ceil, cos, floor, fsum, isclose, lcm, pi, tau

stats = Counter()


def height(p):
    return max(map(abs, p))


def band(K):
    def box(k):
        return set(product(range(1-k, k), repeat=2))

    S = box(2*K) - box(K)
    test = {p for p in product(range(-2*K, 2*K+1), repeat=2)
            if K <= height(p) < 2*K}
    assert S == test and len(S) == 12*K*K - 4*K
    return S


def hit(K, beta, u, v):
    if not v:
        stats["v=0"] += 1
        return False
    t = F(-u, 3*v)
    X = beta*u*u/(3*v)
    d = min(X % 1, (-X) % 1)
    # d <= 2 min(beta, K^(-1/3)) via rational comparisons.
    vertex = F(1, 4) <= t <= 1
    yes = vertex and d <= 2*beta and K*d**3 <= 8
    # Re-evaluate using the signed phase derivative, without choosing a tie.
    speed = beta*(2*u*t + 3*v*t*t)
    assert speed == -X
    alt = (u*v < 0 and 4*abs(u) >= 3*abs(v) and abs(u) <= 3*abs(v)
           and any(abs(speed-z) <= 2*beta and K*abs(speed-z)**3 <= 8
                   for z in (floor(speed), ceil(speed))))
    assert yes == alt
    stats["endpoints"] += t in (F(1, 4), 1)
    stats["exact hit boundary"] += yes and (d == 2*beta or K*d**3 == 8)
    stats["hit"] += yes
    stats["nonresonant vertex"] += vertex and not yes
    return yes


def grid(m, N, xi, R):
    w = F(1, 4*m)
    total = range(ceil(N/2-xi), ceil(3*N/4-xi))
    rows = [[] for _ in range(m)]
    for j in total:
        t = (j+xi)/N
        i = int((t-F(1, 2))//w)
        assert 0 <= i < m
        rows[i].append((j, R*t*t, R*t*t*t))
    weights = [F(len(row), len(total)) for row in rows]
    assert sum(weights) == 1 and max(weights) <= 12*w
    stats["nonuniform"] += len(set(weights)) > 1
    # Keep exact phase coefficients in a common denominator for each cell.
    out = []
    for i, row in enumerate(rows):
        x = F(1, 2)+i*w
        assert [j for j, _, _ in row] == list(range(ceil(N*x-xi), ceil(N*(x+w)-xi)))
        assert len(row) >= 2
        z = 1
        for _, a, b in row:
            z = lcm(z, a.denominator, b.denominator)
        out.append((z, [(int(a*z), int(b*z)) for _, a, b in row]))
    return out, weights, len(total)


def energy(p, rows, weights, size):
    u, v = p
    cells, pairs = [], []
    for (z, data), weight in zip(rows, weights):
        n = len(data)
        angles = [tau*((u*a+v*b) % z)/z for a, b in data]
        cells.append(abs(sum(exp(1j*x) for x in angles)/n)**2)
        diffs = [cos(tau*((u*(a-c)+v*(b-d)) % z)/z)
                 for i, (a, b) in enumerate(data) for c, d in data[:i]]
        pairs.append((n + 2*fsum(diffs))/(n*size))
    val = fsum(float(q)*a for q, a in zip(weights, cells))
    assert abs(val-fsum(pairs)) < 1e-11
    assert 0 <= val <= 1+1e-12
    return val, cells


def check(K, beta, case):
    S = band(K)
    E = {(u, v) for u, v in S if hit(K, beta, u, v)}
    assert {(-u, -v) for u, v in E} == E
    assert len(E) <= 525*pi*pi*K**(5/3)
    stats["shells"] += 1
    stats["pairs counted"] += len(S)
    stats["threshold equality"] += K*beta**3 == 1
    stats["below"] += K*beta**3 < 1
    stats["above"] += K*beta**3 > 1
    if K > 8:
        return
    m = 6*K + case % 2
    w = F(1, 4*m)
    N, xi = [(F(8*m), F(0)), (10*m+F(1, 3), F(7, 11)),
             (F(9*m), F(1000))][case % 3]
    R = beta*N
    assert 24*K*w <= 1 and N*w >= 2 and beta <= 1
    assert R*K/N**2 <= F(1, 4) and 16*beta*K*w <= 1
    y = 24*beta*K*w*w
    assert y <= beta and y**3*K <= 1 and 4*y <= 1
    rows, weights, size = grid(m, N, xi, R)
    H = fsum(1/n for n in range(1, m+1))
    B = (2704+16224*H)/float(w*w*R*K)
    U = 36*float(w)*(4*K**(1/3)/float(R*w))**2
    V = 36*float(w)*(57/float(w)/float(R*K)**(1/3))**2
    rhs = K*((32448+194688*H)/float(w*w*R) + 6912*K**(5/3)/float(w*R*R)
             + 61406100*pi*pi/(float(w)*float(R)**(2/3)))
    assert isclose(rhs, 12*K*K*(B+U)+525*pi*pi*K**(5/3)*V, rel_tol=1e-13)
    A = {p: energy(p, rows, weights, size) for p in S}
    stats["modes summed"] += len(A)
    stats["samples summed"] += size*len(A)
    for L in [K-1, K, K+K//2, 2*K-1, 2*K]:
        T = {p for p in S if height(p) <= L}
        assert len(T) == (2*min(2*K-1, L)+1)**2 - (2*K-1)**2
        for X in [T, {p for p in T if (p[0]-2*p[1]) % 5 < 2}]:
            total = fsum(float(q)*fsum(A[p][1][i] for p in X) for i, q in enumerate(weights))
            assert abs(total-fsum(A[p][0] for p in X)) < 1e-9
            assert total <= len(X)*B + len(X-E)*U + len(X & E)*V <= rhs
            stats["sets"] += 1
            stats["empty sets"] += not X


for K in (1, 2, 4, 8, 27):
    for idx, beta in enumerate([F(1, 16), F(1, 3), F(1, 2), F(3, 4), F(1)]):
        check(K, beta, idx)
assert all(stats.values())
print(dict(stats))
