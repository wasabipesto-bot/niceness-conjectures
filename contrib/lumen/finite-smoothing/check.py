"""Contributor: Lumen, model GPT-6

Numerical controls for one-dimensional finite Fejer smoothing.
All node, offset and distance calculations use fractions.
"""
from cmath import exp
from fractions import Fraction as Q
from math import ceil, pi, tau

TOL = 1e-9


def wave(x):
    return exp(1j*tau*float(x % 1))


def dist(x):
    return min(x % 1, (-x) % 1)


def direct(D, q, x):
    return [abs(sum(wave(a*(x-Q(j, q))) for a in range(D)))**2/(D*q)
            for j in range(q)]


def tent(D, q, x):
    return [sum((1-abs(a)/D)*wave(a*(x-Q(j, q))) for a in range(1-D, D))/q
            for j in range(q)]


def check_tail(D, q, x, r, w, ds):
    far = [j for j in range(q) if ds[j] >= r]
    total = sum(w[j] for j in far)
    assert total <= min(1, 8/(D*r))+TOL
    H = ceil(1/r)
    if H <= D:
        for j in far:
            # Pointwise majorization, including the zero-length block.
            z = x-Q(j, q)
            v = 0j
            short = 0.
            for a in range(H):
                short += abs(v)**2
                v += wave(a*z)
            assert w[j]*D*q*H <= 4*short+TOL
    return int(0 < len(far) and 8 < D*r), int(r in ds)


def main():
    count = tail = tight = alias = nontrivial = ties = 0
    for D in (1, 2, 3, 5, 8, 16, 23, 32):
        if D > 1:
            # At q=D-1 the constant and last term coincide at every node.
            assert abs(sum(direct(D, D-1, 0))-(1+2/D)) < TOL
            alias += 1
        for q in (D, D+1, 2*D+1):
            for x in (Q(0), Q(1, q), Q(-1, 2*q), Q(1, 7), 1-Q(1, 3*q)):
                w = direct(D, q, x)
                ds = [dist(x-Q(j, q)) for j in range(q)]
                assert min(w) >= 0 and abs(sum(w)-1) < TOL
                assert max(abs(v-z) for v, z in zip(w, tent(D, q, x))) < TOL
                count += 1
                tight += q == D
                for h in (Q(0), Q(1), Q(-1, 1000*q), Q(1, 2*q), Q(-1, 3)):
                    v = direct(D, q, x+h)
                    assert sum(abs(a-b) for a, b in zip(w, v)) <= 4*pi*D*abs(h)+TOL
                    if h == 1:
                        assert max(abs(a-b) for a, b in zip(w, v)) < TOL
                for r in sorted({Q(1, 2*D), Q(1, D), Q(1, 3), Q(1, 2), Q(2, 3),
                                 max(ds), min(ds)}-{Q(0)}):
                    nonvac, hit = check_tail(D, q, x, r, w, ds)
                    nontrivial += nonvac
                    ties += hit
                    tail += 1
    assert nontrivial and ties
    print(count, "offset cases,", tight, "with q=D,", count*5, "translations")
    print(tail, "tails,", ties, "ties,", nontrivial, "nonempty far sets with bound < 1")
    print(alias, "deliberate aliases at q=D-1")


if __name__ == "__main__":
    main()
