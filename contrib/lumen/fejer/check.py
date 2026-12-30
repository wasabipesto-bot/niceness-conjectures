# Contributor: Lumen, model GPT-6
"""Finite diagnostics for #277. No numerical output is used in a proof."""
from cmath import exp
from collections import Counter
from fractions import Fraction as Q
from math import fsum, pi, sqrt, tau

stats = Counter()


def close(a, b):
    assert abs(a-b) <= 2e-9*max(1, abs(a), abs(b)), (a, b)


def distance(x):
    return min(x % 1, (-x) % 1)


def wave(x):
    return exp(1j*tau*float(x % 1))


def coefficients(H):
    # Ordered pairs include both orientations and the full diagonal.
    diff = Counter(i-j for i in range(H) for j in range(H))
    assert diff == {h: H-abs(h) for h in range(1-H, H)}
    assert diff[0] == H and sum(diff.values()) == H**2
    for h in diff:
        assert Q(diff[h], H**2) <= Q(1, H)
    assert sum((Q(k, H**2) for k in diff.values()), Q(0)) == 1


def family(xs, H, rho, progression=False):
    assert H >= 1 and 0 <= rho <= Q(1, 2*H)
    N = len(xs)
    moments = [0j]*H
    squares = []
    hits = 0
    for x in xs:
        d = distance(x)
        hits += d <= rho
        # Direct summation without the sine quotient, including integers.
        row = [wave(h*x) for h in range(H)]
        for h, z in enumerate(row):
            moments[h] += z
        sq = abs(sum(row))**2
        squares.append(sq)
        expanded = H + 2*fsum((H-h)*row[h].real for h in range(1, H))
        close(sq, expanded)
        if d == 0:
            close(sq/H, H)
            stats["integers"] += 1
        if d <= Q(1, 2*H):
            assert sq/H >= 4*H/pi**2 - 1e-9
            stats["endpoints"] += d == Q(1, 2*H)
        if H == 1:
            close(sq, 1)
    assert moments[0] == N
    if progression:
        for z in moments[1:]:
            close(z, 0)
    total = N*H + 2*fsum((H-h)*moments[h].real for h in range(1, H))
    close(fsum(squares), total)
    assert hits*4*H**2/pi**2 <= total+1e-7
    bound = pi**2/(4*H)*(N+2*fsum(abs(z) for z in moments[1:]))
    assert hits <= bound+1e-7
    stats["families"] += 1
    stats["samples"] += N
    return hits, bound, moments


def fixed_v(J, beta, v, H, rho):
    assert J > 0 and beta > 0 and v != 0
    xs = [beta*u*u/(3*v) for u in range(-J, J+1)]
    a = beta/(3*v)
    assert xs == [a*(j-J)**2 for j in range(2*J+1)]
    hits, bound, moments = family(xs, H, rho)
    subset = sum(distance(x) <= rho and Q(1, 4) <= Q(-u, 3*v) <= 1
                 for u, x in zip(range(-J, J+1), xs))
    assert subset <= hits
    L = 2*abs(a)
    for h in range(1, H):
        t = sqrt(h*L)
        assert abs(moments[h]) <= 4*(2*J)*t+9/t+1e-7
    root = sqrt(H*L)
    cost = pi**2/4*((2*J+1)/H + 8*(2*J)*root + 36/root)
    assert bound <= cost+1e-7
    stats["quadratics"] += 1
    return hits, cost


if __name__ == "__main__":
    close(wave(Q(1, 4)), 1j)
    for H in (1, 2, 3, 4, 7, 10, 16, 31, 64, 101):
        coefficients(H)
        r = Q(1, 2*H)
        eps = r/1000
        assert family([], H, r)[0] == 0
        for z in (-13, 0, 7):
            xs = [z+s*t for s in (-1, 1) for t in (0, r-eps, r, r+eps)]
            xs += [z+r, z+r]
            assert family(xs, H, r)[0] == (10 if H == 1 else 8)
            # At H = 1, r+eps wraps to distance r-eps from the next integer.
            assert family(xs, H, r-eps)[0] == (6 if H == 1 else 4)
        # Complete progression. H divides its length, so no positive
        # frequency below H survives.
        family([Q(i, 3*H)-2 for i in range(3*H)], H, r, True)
        for v in (-5, 5):
            assert fixed_v(21, Q(15), v, H, r)[0] == 43
            fixed_v(53, Q(2, 7), v, H, r/2)
    # A case in which even the coarser analytic cost beats the sample size.
    J = 8192
    hits, cost = fixed_v(J, Q(3, 32), 4096, 16, Q(1, 32))
    assert hits <= cost < 2*J+1
    print("checks passed", dict(stats))
    print("last interval", 2*J+1, "hits", hits, "cost", round(cost, 3))
