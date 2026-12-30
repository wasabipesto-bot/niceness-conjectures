# Contributor: Lumen, model GPT-6
"""Exact rational cuts and derivative identities, numerical exponential sums."""
from cmath import exp
from collections import Counter
from fractions import Fraction as Q
from itertools import product
from math import ceil, floor, pi, tau

stats = Counter()
tol = 1e-8


def wave(x):
    return exp(1j*tau*float(x % 1))


def check(D, u, v, a, beta, w, offset, xi):
    K = D**3
    R = 1/(K*a**3)
    N = R/beta
    z = Q(-u, 3*v)
    X = beta*u*u/(3*v)
    delta = min(beta, Q(1, D))
    assert K <= max(abs(u), abs(v)) < 2*K
    assert Q(1, 4) <= z <= 1 and K <= 3*abs(v)
    assert 0 < beta <= 1 and R*K*a**3 == 1
    assert 96*beta*K*w*w <= 1 and 24*beta*K*w*w <= delta
    x = z+w*offset
    assert x-w <= z <= x+2*w
    dist = min(X % 1, (-X) % 1)
    off = dist > 2*delta
    if delta >= Q(1, 4):
        assert not off
        stats["large delta"] += 1
    stats["equality"] += dist == 2*delta
    stats["off"] += off
    stats["on"] += not off
    stats["cases"] += 1

    def t(j):
        return (j+xi)/N

    def phase(y):
        return R*(u*y*y+v*y**3)

    def speed(y):
        return beta*(2*u*y+3*v*y*y)

    lo, hi = ceil(N*x-xi), ceil(N*(x+w)-xi)
    js = list(range(lo, hi))
    assert js == [j for j in range(lo-2, hi+2) if x <= t(j) < x+w]
    n = len(js)
    assert abs(n-N*w) < 1
    stats["empty"] += n == 0
    stats["single"] += n == 1
    stats["negative index"] += lo < 0 and n > 0
    stats["outside"] += n > 0 and not t(lo) <= z <= t(hi-1)
    stats["short radius"] += N*a < 1
    stats["samples"] += n
    if N*a <= 2:
        assert 2*w <= a
    if N*w >= 2:
        assert 2*n >= N*w and N*a >= 2
    left, mid, right = [], [], []
    lower, upper = [], []
    raw = 0j
    b = floor(-X)
    for j in js:
        y = t(j)
        d = y-z
        assert abs(d) <= 2*w
        assert speed(y) == -X + 3*beta*v*d*d
        assert 2*u+6*v*y == 6*v*d
        raw += wave(phase(y))
        (lower if d <= 0 else upper).append(j)
        (left if d < -a else right if d > a else mid).append(j)
        stats["at vertex"] += d == 0
        stats["at left cut"] += d == -a
        stats["at right cut"] += d == a
    assert js == left+mid+right == lower+upper
    assert len(mid) <= 1+2*N*a
    stats["both tails"] += bool(left and right)
    stats["empty side"] += not left or not right

    def piece(indices, tail=False):
        if not indices:
            return 0j
        i, k = indices[0], indices[-1]
        assert indices == list(range(i, k+1))
        if tail or off and indices is not mid:
            # The derivative has an extremum at z. Each side stays on
            # one side of z, hence endpoint bounds extend to the span.
            assert (t(i)-z)*(t(k)-z) >= 0
            for y in (t(i), (t(i)+t(k))/2, t(k)):
                if off:
                    assert b+delta <= speed(y) <= b+1-delta
                if tail:
                    assert N*a >= 2
                    assert K*a <= abs(2*u+6*v*y) <= 24*K*w
                    assert R*K*a/N**2 <= Q(1, 4)
        return sum(wave(phase((i+j+xi)/N)) for j in range(k-i+1))

    A, B = piece(lower), piece(upper)
    L, C, U = piece(left, True), piece(mid), piece(right, True)
    assert abs(raw-(A+B)) < tol and abs(raw-(L+C+U)) < tol
    assert max(abs(L), abs(U)) <= 13*N*a+tol
    assert abs(raw) <= 1+28*N*a+tol
    if off:
        assert max(abs(A), abs(B)) <= 2/(pi*float(delta))+tol
        assert abs(raw) <= 4/(pi*float(delta))+tol
    if N*w >= 2:
        assert abs(raw)/n <= 57*a/w+tol
        if off:
            assert abs(raw)/n <= 4*D/(R*w)+tol


if __name__ == "__main__":
    assert abs(wave(Q(1, 4))-1j) < tol
    for sign in (-1, 1):
        for beta in (Q(1, 10), Q(1, 8), Q(1, 6)):
            check(2, -12*sign, 8*sign, Q(1, 36), beta, Q(1, 16), Q(-1, 2), Q(0))
        for xi, offset in product((Q(0), Q(1, 2), Q(19, 3), Q(21, 2), Q(-5, 7)),
                                  (Q(-2), Q(-1), Q(-1, 2), Q(0), Q(1))):
            for u, v, a, beta in [(-12, 8, Q(1, 2), Q(1)),
                                   (-9, 12, Q(1, 8), Q(1, 10)),
                                   (-12, 4, Q(1, 9), Q(1, 4)),
                                   (-12, 8, Q(1, 12), Q(1, 10))]:
                check(2, sign*u, sign*v, a, beta, Q(1, 64), offset, xi)
            check(1, -sign, sign, Q(1, 4), Q(1, 3), Q(1, 32), offset, xi)
    assert all(n > 0 for n in stats.values()), stats
    print("checks passed", dict(stats))
