"""Contributor: Lumen, model GPT-6

Rational geometry, optional floating point only for trigonometric estimates.
"""
from cmath import exp
from fractions import Fraction as Q
from itertools import product
from math import ceil, floor, pi, tau

TOL = 1e-9


def e(x):
    return exp(1j*tau*float(x % 1))


def near(t):
    return min(t % 1, 1-t % 1)


def admissible(B, delta, H, L):
    return H > 0 and (H-1)*B <= L and 2*H*B*delta <= 1


def parameters(B, Y, scale):
    delta, H, L = Q(scale, B)/Y, floor(Y/8), ceil(B*Y)
    assert Y >= 16 and H > 0 and 8*H <= Y <= 16*H
    assert 0 < (H-1)*B <= L
    assert admissible(B, delta, H, L)
    # Probe the exact cutoff separately from the sufficient condition B*Y <= L.
    assert admissible(B, delta, H, (H-1)*B)
    assert not admissible(B, delta, H, (H-1)*B-1)
    assert not admissible(B, Q(1, 2*H*B)+Q(1, 1000), H, L)
    return delta, H, L


def distance(B, x):
    # Direct distance including the lattice point at the right-hand endpoint.
    return min(abs(x-Q(a, B)) for a in range(B+1))


def axis_check(xs, B, delta, H):
    hit = {j for j, x in enumerate(xs) if distance(B, x) <= delta}
    assert hit == {j for j, x in enumerate(xs) if near(B*x) <= B*delta}
    moments = []
    for h in range(1, H):
        m = sum(e(h*B*x) for x in xs)
        assert abs(m-sum(e(h*y) for y in (B*x % 1 for x in xs))) < TOL
        moments.append(abs(m))
    # Fejer.count with the actual moments, no small-moment assumption.
    upper = pi**2/(4*H)*(len(xs)+2*sum(moments))
    assert len(hit) <= upper+TOL
    return hit, upper


def shifted():
    cases = uneven = hits = 0
    for M, shift, R in product((1, 3, 5), (0, Q(-4, 3), Q(1, 2), Q(85, 2)), (8, Q(11, 3))):
        for N in (Q(8*M), 10*M+Q(1, 3)):
            grid = [(j+shift)/N for j in range(ceil(N/2-shift), ceil(3*N/4-shift))]
            counts = [sum(floor((t-Q(1, 2))*4*M) == k for t in grid) for k in range(M)]
            assert min(counts) >= 2 and sum(counts) == len(grid)
            x = [R*t**2 % 1 for t in grid]
            y = [R*t**3 % 1 for t in grid]
            for B, Y, a in product((1, 3), (16, Q(63, 2), 64, 129), (1, 4)):
                delta, H, L = parameters(B, Y, a)
                hx, ux = axis_check(x, B, delta, H)
                hy, uy = axis_check(y, B, delta, H)
                total = sum(min(distance(B, u), distance(B, v)) <= delta for u, v in zip(x, y))
                assert total == len(hx | hy) <= ux+uy+TOL
                cases += 1
                uneven += len(set(counts)) > 1
                hits += total > 0
    assert 0 < hits < cases and 0 < uneven < cases
    print(f"{cases} shifted curve cases, {uneven} uneven, {hits} nonempty unions")


def endpoints_and_product():
    cases = 0
    for B, Y, a in product((1, 2, 3), (128, 160, Q(513, 2)), (1, 4)):
        delta, H, L = parameters(B, Y, a)
        unit = Q(1, B)
        tiny = delta/100
        probes = [Q(0), unit % 1, delta, 1-delta, unit-delta,
                  delta+tiny, 1-delta-tiny, unit-delta-tiny]
        assert axis_check(probes, B, delta, H)[0] == set(range(5))
        # Cartesian product. All nonzero modes in the box vanish exactly
        # by the geometric sum since the denominator exceeds the radius.
        n = L+1
        assert all(k % n != 0 for k in range(-L, L+1) if k)
        xs = [Q(j, n) for j in range(n)]
        ys = [(x+delta) % 1 for x in xs]
        hx, _ = axis_check(xs, B, delta, H)
        hy, _ = axis_check(ys, B, delta, H)
        union = n**2 - (n-len(hx))*(n-len(hy))
        assert 0 < union/n**2 <= 9*pi**2/Y < 1
        cases += 1
    print(f"{cases} endpoint and product tests with final bound < 1")


if __name__ == "__main__":
    shifted()
    endpoints_and_product()
