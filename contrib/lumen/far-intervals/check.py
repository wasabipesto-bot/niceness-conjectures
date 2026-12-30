# Contributor: Lumen, model GPT-6
"""Compare the rational partition and ranks with direct shifted-grid sums."""
from cmath import exp
from collections import Counter
from fractions import Fraction as Q
from itertools import product
from math import ceil, tau

stats = Counter()
tol = 1e-8
K, D = 8, 2
modes = [(8, 0), (0, 9), (8, 1), (8, -12), (15, -4),
         (9, -12), (12, -4), (9, -6), (15, -8), (9, -4), (11, -6)]


def check(m, N, xi, beta, u, v):
    R, w = beta*N, Q(1, 4*m)
    assert K <= max(abs(u), abs(v)) < 2*K and N*w >= 2
    assert R*K/N**2 <= Q(1, 4) and 16*beta*K*w <= 1
    c = Q(-u, 3*v) if v else None
    vertex = v != 0 and Q(1, 4) <= c <= 1
    x = [Q(1, 2)+i*w for i in range(m)]
    total = list(range(ceil(N/2-xi), ceil(3*N/4-xi)))
    groups = [list(range(ceil(N*y-xi), ceil(N*(y+w)-xi))) for y in x]
    assert sum(groups, []) == total
    assert len(total) == len(set(total)) and len(total) >= N/8
    P = [Q(len(g), len(total)) for g in groups]
    assert sum(P) == 1 and max(P) <= 12*w
    stats["cases"] += 1
    stats["samples"] += len(total)
    stats["different sizes"] += len(set(P)) > 1
    stats["negative index"] += total[0] < 0
    stats["one interval"] += m == 1
    stats["zero v"] += not v
    stats["boundary vertex"] += c in (Q(1, 4), 1)
    stats["partition vertex"] += c in x
    H = sum(Q(1, i+1) for i in range(m))
    denom = w*w*R*K
    E = []
    L, M, U = [], [], []
    direct = [0j]*m
    for j in total:
        t = (j+xi)/N
        k = int((t-Q(1, 2))//w)
        assert 0 <= k < m and j in groups[k]
        direct[k] += exp(1j*tau*float((R*(u*t*t+v*t**3)) % 1))
    for i, g in enumerate(groups):
        y = x[i]
        assert abs(len(g)-N*w) < 1
        val = 0j
        for j in g:
            t = (j+xi)/N
            assert y <= t < y+w
            val += exp(1j*tau*float((R*t**2*(u+v*t)) % 1))
        assert abs(val-direct[i]) < tol
        E.append(float(P[i])*abs(val/len(g))**2)
        if vertex:
            stats["distance w"] += c in (y-w, y+2*w)
            (L if y+2*w <= c else U if c+w <= y else M).append(i)
        for t in (y, y+w):
            assert abs(2*u+6*v*t) <= 16*K
            if not vertex:
                assert abs(2*u+6*v*t) >= Q(K, 4)
                assert not v or c < y or c > y+w
    if not vertex:
        assert sum(E) <= 2704/denom + tol
        return
    assert L+M+U == list(range(m)) and len(M) <= 3
    assert sum(P[i] for i in M) <= 36*w
    for i in M:
        assert x[i]-w < c < x[i]+2*w
    for side in (L[::-1], U):
        cost = Q(0)
        for rank, i in enumerate(side):
            a = (rank+1)*w
            dist = max(c-x[i]-w, x[i]-c)
            assert a <= dist and K*a <= 6*abs(v)*dist
            assert E[i] <= 8112/denom/(rank+1) + tol
            cost += w/dist
        assert cost <= H and sum(E[i] for i in side) <= 8112*H/denom + tol
    base = (2704+16224*H)/denom
    delta = min(beta, Q(1, D))
    X = beta*u*u/(3*v)
    if 24*beta*K*w*w <= delta and min(X % 1, (-X) % 1) > 2*delta:
        stats["off"] += 1
        assert sum(E) <= base+36*w*(4*D/(R*w))**2 + tol
    if 96*beta*K*w*w <= 1:
        stats["cubic"] += 1
        a = float(R*K)**(-1/3)
        assert sum(E) <= base+36*w*(57*a/float(w))**2 + tol


for m, xi, beta, sign, (u, v) in product(
        (1, 2, 5, 8, 24), (Q(0), Q(-5, 7), Q(1000)), (Q(1, 64), Q(1, 32)),
        (-1, 1), modes):
    for N in (Q(8*m), 13*m+Q(4, 7)):
        check(m, N, xi, beta, sign*u, sign*v)
assert all(stats.values())
print(dict(stats))
