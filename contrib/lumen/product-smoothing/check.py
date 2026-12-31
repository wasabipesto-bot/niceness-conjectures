"""Contributor: Lumen, model GPT-6

Rational locations and digit addresses. Double precision for exponential sums.
"""
from cmath import exp
from fractions import Fraction as Q
from functools import lru_cache
from itertools import product
from math import ceil, floor, pi, sin, tau

TOL = 2e-9


def address(B, z):
    return tuple(floor(B*(u % 1)) for u in z)


def near(B, x):
    return min(abs(x-Q(k, B)) for k in range(B+1))


@lru_cache(None)
def weights(q, D, x):
    w = []
    for j in range(q):
        y = (x-Q(j, q)) % 1
        t = float(min(y, 1-y))
        ratio = D if y == 0 else sin(pi*D*t)/sin(pi*t)
        w.append(ratio**2/(D*q))
        if D <= 8:
            a = sum(exp(1j*tau*float(h*y % 1)) for h in range(D))
            assert abs(w[-1]-abs(a)**2/(D*q)) < TOL
    assert abs(sum(w)-1) < TOL and min(w) >= 0
    return w


def data(B, constant):
    return [[(1+1j) if constant else 2*1j**(i+3*j+2*i*j)
             for j in range(B)] for i in range(B)]


def evaluate(f, q, D, z):
    B = len(f)
    a = [j*B//q for j in range(q)]
    u, v = (weights(q, D, t) for t in z)
    direct = sum(x*y*f[a[j]][a[k]] for j, x in enumerate(u) for k, y in enumerate(v))
    # Independent cell grouping including unequal numbers of nodes per cell.
    left = [sum(u[ceil(Q(i*q, B)):ceil(Q((i+1)*q, B))]) for i in range(B)]
    right = [sum(v[ceil(Q(i*q, B)):ceil(Q((i+1)*q, B))]) for i in range(B)]
    grouped = sum(x*y*f[i][k] for i, x in enumerate(left) for k, y in enumerate(right))
    assert abs(direct-grouped) < TOL and abs(direct) <= 2+TOL
    return direct


def compare(f, q, D, z, rho):
    B = len(f)
    i, k = address(B, z)
    s = evaluate(f, q, D, z)
    step = Q(1, 1024*D)
    for dx, dy in ((step, -step), (-step, 0), (0, -step)):
        t = evaluate(f, q, D, (z[0]+dx, z[1]+dy))
        assert abs(t-s) <= 8*pi*D*float(abs(dx)+abs(dy))+TOL
    e = s-f[i][k]
    if all(v == f[0][0] for row in f for v in row):
        assert abs(e) < TOL
    hit = [near(B, x) <= rho for x in z]
    if not any(hit):
        assert abs(e) <= 64/(D*rho)+TOL
        for x, y in zip(z, (i, k)):
            for j in range(q):
                r = (x-Q(j, q)) % 1
                if min(r, 1-r) < rho:
                    assert j*B//q == y
    return e, any(hit), all(hit)


def curve_checks():
    trials = uneven = correlated = 0
    for B, D in ((2, 1), (2, 4), (3, 5)):
        rho = Q(1, 12*B)
        for q, const, shift, N in product((D, B*(2*D+1)), (False, True),
                                          (Q(0), Q(-5, 3), Q(1, 2), Q(17)), (Q(24), Q(91, 3))):
            f = data(B, const)
            ts = [(j+shift)/N for j in range(ceil(N/2-shift), ceil(3*N/4-shift))]
            counts = [sum(floor((t-Q(1, 2))*12) == i for t in ts) for i in range(3)]
            assert sum(counts) == len(ts)
            uneven += len(set(counts)) > 1
            results = [compare(f, q, D, (8*t**2 % 1, 8*t**3 % 1), rho) for t in ts]
            errors = [r[0] for r in results]
            hits = sum(r[1] for r in results)
            for phases in ([1j**j for j in range(len(ts))],
                           [e.conjugate()/abs(e) if e else 0 for e in errors]):
                error = abs(sum(g*e for g, e in zip(phases, errors)))/len(ts)
                assert error <= 64/(D*rho)+4*hits/len(ts)+TOL
            assert abs(error-sum(map(abs, errors))/len(ts)) < TOL
            correlated += error > 1e-5
            trials += 1
    assert 0 < uneven < trials and correlated
    print(trials, "curve cases,", uneven, "uneven,", correlated, "nonzero adverse errors")


def edges():
    B, D, q, rho = 3, 5, 33, Q(1, 36)
    one = Q(1, B)
    cases = [0, one-rho, one, one+rho, 1-rho, 1-rho/2, 1-2*rho, Q(5, 6)]
    pairs = [compare(data(B, False), q, D, z, rho) for z in product(cases, repeat=2)]
    assert sum(h for _, h, _ in pairs) == 60 and sum(b for _, _, b in pairs) == 36
    # Large D makes the generic pointwise bound strictly smaller than 4.
    B, D, q, rho = 2, 512, 514, Q(1, 5)
    zs = list(product((Q(1, 4), Q(3, 4)), repeat=2))
    errors = [compare(data(B, False), q, D, z, rho) for z in zs]
    assert all(not h and 0 < abs(e) < 64/(D*rho) < 1 for e, h, _ in errors)
    print(len(pairs), "edge cases, 60 union hits, 36 double hits, four local bounds < 1")


if __name__ == "__main__":
    curve_checks()
    edges()
