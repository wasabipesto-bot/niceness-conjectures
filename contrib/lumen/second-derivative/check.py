# Contributor: Lumen, model GPT-6
"""Rational partition and endpoint tests. Complex sums are numerical only."""
import cmath
from collections import Counter, defaultdict
from fractions import Fraction as Q
from itertools import accumulate, product
from math import floor, pi, tau

stats = Counter()
tol = 1e-8


def wave(x):
    return cmath.exp(1j * tau * float(x % 1))


def check(f, delta):
    n = len(f)
    mu = delta**2
    d = [y-x for x, y in zip(f, f[1:])]
    gaps = [y-x for x, y in zip(d, d[1:])]
    assert mu > 0 and any(all(s*t >= mu for t in gaps) for s in (-1, 1))
    V = max(d, default=0)-min(d, default=0)
    direct = sum(cmath.exp(2j*pi*float(x)) for x in f)
    stats["sums"] += 1
    assert abs(direct) <= n+tol
    if delta > Q(1, 2):
        stats["large"] += 1
        return direct
    pieces = defaultdict(lambda: [[], [], []])
    for j, x in enumerate(d):
        a = floor(x)
        z = x-a
        side = 0 if z < delta else (2 if z > 1-delta else 1)
        pieces[a][side].append(j)
        if z == delta or z == 1-delta:
            assert side == 1
            stats["boundary"] += 1
        if z == 0:
            stats["integer"] += 1
    assert len(pieces) <= V+2
    used = []
    total = 0j
    for a, (lo, mid, hi) in pieces.items():
        assert max(len(lo), len(hi)) <= 1+delta/mu
        if mid:
            assert mid == list(range(mid[0], mid[-1]+1))
            assert all(a+delta <= d[j] <= a+1-delta for j in mid)
        used.extend(lo+mid+hi)
        L, M, H = (sum(wave(f[j]) for j in part) for part in (lo, mid, hi))
        assert abs(M) <= 2/(pi*float(delta))+tol
        assert abs(L+M+H) <= 4/delta+tol
        total += L+M+H
    if n:
        total += wave(f[-1])
        used.append(n-1)
    assert sorted(used) == list(range(n))
    assert abs(total-direct) <= tol
    assert abs(direct) <= 1+(V+2)*4/delta+tol
    return direct


def quadratic(n, delta, sign, r, b):
    curvature = sign*delta**2
    f = [curvature*(r+j)**2/2 + b*(r+j) + Q(2, 7) for j in range(n)]
    S = check(f, delta)
    M = max(1, n-1)
    assert abs(S) <= 4*M*delta+9/delta+tol
    if M*abs(curvature) <= 1 and delta <= Q(1, 2):
        assert abs(S) <= 13/delta+tol
    # Integer linear perturbation and a fixed phase offset.
    T = check([x-4*j+Q(3, 8) for j, x in enumerate(f)], delta)
    assert abs(T-wave(Q(3, 8))*S) <= tol


def grid(n, k, xi, N, R, u, v, B, U, delta):
    t = [(k+j+xi)/N for j in range(n)]
    bend = [2*u+6*v*z for z in t]
    assert min(bend) >= B or max(bend) <= -B
    assert max(map(abs, bend)) <= U
    assert Q(R, N)*(t[-1]-t[0])*U <= 1
    assert delta**2 == R*B/N**2 <= Q(1, 4)
    f = [R*(u*z**2+v*z**3) for z in t]
    for j in range(n-2):
        assert f[j+2]-2*f[j+1]+f[j] == Q(R, N**2)*bend[j+1]
    S = check(f, delta)
    assert abs(S) <= 13/delta+tol
    stats["grid"] += 1


if __name__ == "__main__":
    assert abs(wave(Q(1, 4))-1j) < tol
    for s, delta in product((-1, 1), (Q(1, 8), Q(1, 4), Q(1, 2))):
        ticks = [-256, -240, -129, -128, -127, -112, -96, -64, -32, -16,
                 -1, 0, 1, 16, 32, 64, 96, 112, 127, 128, 129, 1024]
        d = []
        for x in ticks:
            if not d or Q(x, 128)-d[-1] >= delta**2:
                d.append(Q(x, 128))
        check(list(accumulate((s*x for x in d), initial=Q(1, 9))), delta)
        check(list(accumulate((s*j for j in range(100)), initial=Q(0))), delta)
    for args in product((0, 1, 2, 3, 19, 129, 512),
                        (Q(1, 64), Q(1, 8), Q(1, 2), Q(51, 100), Q(1), Q(2)),
                        (-1, 1), (Q(-3), Q(0), Q(7, 4)), (Q(0), Q(1, 7))):
        quadratic(*args)
    for s in (-1, 1):
        grid(128, 2732, Q(1, 3), 4096, 2**18, -2*s, s, Q(1, 1024), Q(1, 4), Q(1, 256))
        grid(101, 2150, Q(3, 4), 4096, 8192, -3*s, s, Q(2), Q(6), Q(1, 32))
    print("checks passed", dict(stats))
