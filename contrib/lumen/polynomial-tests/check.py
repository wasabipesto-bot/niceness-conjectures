"""Contributor: Lumen, model GPT-6

Small independent diagnostics for the generic discrepancy inequality.
Use exact rationals up to evaluation of an exponential, then doubles.
"""
from cmath import exp
from fractions import Fraction as Q
from itertools import product
from math import ceil, sqrt, tau

ZERO = (0, 0)
EPS = 1e-10


def wave(x):
    return exp(1j * tau * float(x % 1))


def evaluate(a, x, y):
    return sum(c * wave(u*x + v*y) for (u, v), c in a.items())


def tests(L):
    yield {}
    yield {ZERO: 0.6 - 0.8j}
    if L:
        yield {(L, L): 1j}
        yield {(-L, -L): -1}
        yield {(L, -L): 0.5j, (-L, L): -0.5}
        yield {ZERO: (1+1j)/8, (L, 0): 0.2j, (0, L): -0.2,
               (-L, 0): 0.2, (0, -L): 0.2j}
    if L >= 2:
        # |(1+z) + z^2(1-z)| <= sqrt(8) on the unit circle.
        a = {(k-1, 0): 1j*s/sqrt(8) for k, s in enumerate([1, 1, 1, -1])}
        assert sum(map(abs, a.values())) > 1
        yield a


def grid_check(L, modes, family):
    for q in (2*L+1, 2*L+3):
        assert len({(u % q, v % q) for u, v in modes}) == len(modes)
        nodes = [(Q(x, q), Q(y, q)) for x, y in product(range(q), repeat=2)]
        for a in family:
            vals = [evaluate(a, x, y) for x, y in nodes]
            assert max(map(abs, vals)) <= 1+EPS
            assert abs(sum(vals)/q**2 - a.get(ZERO, 0)) < EPS
            energy = sum(abs(c)**2 for c in a.values())
            assert abs(sum(abs(v)**2 for v in vals)/q**2 - energy) < EPS
            for u, v in modes:
                rec = sum(s*wave(-u*x-v*y) for s, (x, y) in zip(vals, nodes))
                assert abs(rec/q**2 - a.get((u, v), 0)) < EPS
    if L:
        q = 2*L
        # Opposite corners coincide on this grid. Energy 1/2 appears as 1.
        a = {(L, L): Q(1, 2), (-L, -L): Q(1, 2)}
        for x, y in product(range(q), repeat=2):
            assert abs(abs(evaluate(a, Q(x, q), Q(y, q)))**2 - 1) < EPS


def comparison(modes, family, M, N, shift, offset):
    R, left, w = Q(13, 2), Q(1, 2), Q(1, 4*M)
    assert R <= N and N*w >= 2
    coeff = [family[(i+offset) % len(family)] for i in range(M)]
    # Direct computation, fractional coordinates and the actual cell selector.
    samples = [(j+shift)/N for j in range(ceil(N*left-shift), ceil(N*Q(3, 4)-shift))]
    direct = sum(evaluate(coeff[(t-left)//w], R*t**2 % 1, R*t**3 % 1)
                 for t in samples)/len(samples)
    groups, target, grouped, mass = [], 0j, 0j, 0.
    for i, a in enumerate(coeff):
        lo = ceil(N*(left+i*w)-shift)
        hi = ceil(N*(left+(i+1)*w)-shift)
        ts = [(j+shift)/N for j in range(lo, hi)]
        groups.append(ts)
        pr = len(ts)/len(samples)
        # Expand on each interval without reducing the curve coordinates.
        means = {(u, v): sum(wave(R*t*t*(u+v*t)) for t in ts)/len(ts)
                 for u, v in modes if (u, v) != ZERO}
        error = sum(a.get(k, 0)*s for k, s in means.items())
        energy = sum(abs(s)**2 for s in means.values())
        assert abs(error)**2 <= energy+EPS
        target += pr*a.get(ZERO, 0)
        grouped += pr*(a.get(ZERO, 0)+error)
        mass += pr*energy
    assert sum(groups, []) == samples
    assert abs(direct-grouped) < EPS
    assert abs(direct-target)**2 <= mass+EPS
    uneven = len(set(map(len, groups))) > 1
    unequal_target = abs(target-sum(a.get(ZERO, 0) for a in coeff)/M) > EPS
    return uneven, unequal_target


def main():
    cases = uneven = sensitive = 0
    for L in range(4):
        modes = list(product(range(-L, L+1), repeat=2))
        family = list(tests(L))
        grid_check(L, modes, family)
        for M in (1, 3, 5):
            for N, shift, offset in product(
                    (Q(8*M), 10*M+Q(1, 3)), (0, Q(-7, 5), Q(1, 2), Q(64, 3)),
                    range(len(family))):
                u, s = comparison(modes, family, M, N, shift, offset)
                cases += 1
                uneven += u
                sensitive += s
    assert 0 < sensitive <= uneven < cases
    print("L = 0..3, two valid grids each, three deliberate aliases")
    print(f"{cases} comparisons, {uneven} uneven, {sensitive} changed by equal weights")


if __name__ == "__main__":
    main()
