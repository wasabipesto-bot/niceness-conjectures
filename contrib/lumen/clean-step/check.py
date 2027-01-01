# Contributor: Lumen, model GPT-6
"""Exact, small checks of C4.37 §4. No asymptotic inference."""
from fractions import Fraction as Q
from itertools import product
from math import ceil, floor


def clean(w, z):
    return len(w) == len(set(w)) and set(w) <= z


def choices(z, n):
    return max(0, len(z)-n)*max(0, len(z)-n-1)


def extensions():
    count = depleted = broken = 0
    for b in range(2, 6):
        pairs = list(product(range(b), repeat=2))
        for mask in range(2**b):
            z = {k for k in range(b) if mask >> k & 1}
            for n in (0, 2, 4):
                for w in product(range(b), repeat=n):
                    direct = sum(clean(w+a, z) for a in pairs)
                    assert direct == choices(z, n)*clean(w, z)
                    count += 1
                    depleted += clean(w, z) and len(z)-n < 2
                    broken += Q(direct, b*b) != Q(direct, b*(b-1))
    assert depleted and broken
    print("extension cases, depleted valid words, wrong denominators", count, depleted, broken)


def read(b, n, pair):
    return tuple(u//b**k % b for k in reversed(range(n)) for u in pair)


def direct_digits(b, n, pair):
    out = []
    for _ in range(n):
        out.extend(floor(b*u) for u in pair)
        pair = [b*u % 1 for u in pair]
    return tuple(out)


def shifted():
    count = hits = lost = nonzero = 0
    for b, i, m, N, shift in product((2, 3, 4, 6, 8, 10), range(1, 4), range(1, 4),
                                      (Q(32), Q(105, 2)), (Q(-5, 4), Q(0), Q(1, 2))):
        if m > i:
            continue
        r = i-m
        ts = [(j+shift)/N for j in range(ceil(N/2-shift), ceil(3*N/4-shift))]
        assert ts and Q(1, 2) <= ts[0] and ts[-1] < Q(3, 4)
        for z in [set(), set(range(b)), set(range(1, b)), set(range(0, b, 2))]:
            now = prev = gap = 0
            for t in ts:
                pair = [t*t, t**3]
                w = direct_digits(b, i, pair)
                full = tuple(floor(b**i*u) for u in pair)
                assert read(b, i, full) == w
                hits += any((b**i*u).denominator == 1 for u in pair)
                p = read(b, r, [floor(b**r*u) for u in pair])
                tail = [b**r*u % 1 for u in pair]
                q = read(b, m, [floor(b**m*u) for u in tail])
                parent = [floor(b**(m-1)*u) for u in tail]
                assert p+q == w and p+read(b, m-1, parent) == w[:-2]
                gap += b*b*clean(p+q, z)
                for a, d in product(range(b), repeat=2):
                    child = [b*parent[0]+a, b*parent[1]+d]
                    redraw = p+read(b, m, child)
                    assert redraw == w[:-2]+(a, d)
                    gap -= clean(redraw, z)
                now += clean(w, z)
                prev += clean(w[:-2], z)
                if w[1] == 0:
                    lost += clean(w, z) != clean(w[:1]+w[2:], z)
            diff = Q(now, len(ts))-Q(choices(z, 2*(i-1)), b*b)*Q(prev, len(ts))
            assert diff == Q(gap, b*b*len(ts))
            nonzero += bool(diff)
            count += 1
    assert hits and nonzero and lost
    print("samples, boundary hits, leading-zero failures, nonzero gaps", count, hits, lost, nonzero)


if __name__ == "__main__":
    extensions()
    shifted()
