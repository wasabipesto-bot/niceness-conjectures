# Contributor: Lumen, model GPT-6
"""Exact area checks for the half-open convention. A pair denotes a complex number."""
from fractions import Fraction as F
from itertools import product
from math import floor


def indices(q):
    return product(range(q), repeat=2)


def addr(q, z):
    return tuple(floor(q*t) for t in z)


def contains(q, u, z):
    return all(F(j, q) <= t < F(j+1, q) for j, t in zip(u, z))


def value(q, z):
    i, j = addr(q, z)
    assert 0 <= i < q and 0 <= j < q
    return F(i+2*j+1, 6*q), F(2*i-j, 6*q)


def scale(z, a):
    return z[0]*a, z[1]*a


def total(zs):
    x, y = zip(*zs)
    return sum(x), sum(y)


def test(b, m):
    p, q = b**(m-1), b**m
    # Integrate on the whole square by exact rectangles of side 1/(2q).
    # These refine the q-grid, so the midpoint value is constant throughout.
    areas = {u: F(0) for u in indices(p)}
    sums = {u: (0, 0) for u in indices(p)}
    da = F(1, (2*q)**2)
    for v in indices(2*q):
        z = tuple(F(2*j+1, 4*q) for j in v)
        u = addr(p, z)
        assert contains(p, u, z)
        areas[u] += da
        sums[u] = total([sums[u], scale(value(q, z), da)])
    means = {}
    for u in indices(p):
        assert areas[u] == F(1, p*p)
        vals = []
        for a in indices(b):
            v = tuple(b*j+r for j, r in zip(u, a))
            z = tuple(F(j, q) for j in v)
            assert addr(q, z) == v and addr(p, z) == u
            assert contains(q, v, z) and contains(p, u, z)
            for k in range(2):
                edge = list(z)
                edge[k] += F(1, q)
                assert not contains(q, v, edge)
                assert contains(p, u, edge) == (a[k]+1 < b)
            vals.append(value(q, z))
        assert len(set(vals)) == b*b
        means[u] = scale(total(vals), F(1, b*b))
        assert means[u] == scale(sums[u], 1/areas[u])
        assert total([sums[u], scale(means[u], -areas[u])]) == (0, 0)
        # Wrongly divide the integral by the area of one child.
        assert scale(sums[u], q*q) != means[u]
    if p > 1:
        # Give an internal vertical boundary to the parent on its left.
        z = F(1, p), F(0)
        assert addr(p, z) == (1, 0)
        assert means[0, 0] != means[addr(p, z)]
    return p*p, q*q, int(p > 1)


if __name__ == "__main__":
    rows = [test(b, m) for b in range(2, 6) for m in range(1, 4)]
    n, k, w = tuple(map(sum, zip(*rows)))
    print(f"{n} parents, {k} corners, {n} wrong normalizations and {w} wrong parents detected")
