"""Contributor: Lumen, model GPT-6. Per-root path and survival controls."""
from collections import Counter
from fractions import Fraction as Q
from itertools import product
from math import perm, prod


def check(p, R, j, n, m, short_m):
    b = p*R
    i = j+n+1
    assert n+1 <= m <= i and n <= short_m <= i-1

    def rep(y, d, e):
        return R**d * (pow(R**d, -1, p**d)*y**e % p**d)

    def weight(path):
        bins = Counter(a % R for a in path)
        if 0 in path or len(set(path)) < len(path) or max(bins.values()) > p//2:
            return Q(0)
        return Q(p**len(path), prod(perm(p-(c == 0), v) for c, v in bins.items()))

    def law(y, d, width):
        r = d-width
        size = p**(d-j)
        rows = []
        for e in (2, 3):
            w, u = divmod(rep(y, d, e), b**r)
            step = b**(j-r)*R**(d-j)
            rows.append([u+b**r*((w+a*step) % b**width) for a in range(size)])
        return Counter(tuple(x//b**h % b for h in range(d) for x in pair)
                       for pair in product(*rows))

    strict = slack = partial = 0
    lost = Q(0)
    for y in range(2, p**j, p):
        prefix = tuple(rep(y, j, e)//b**h % b for h in range(j) for e in (2, 3))
        long = law(y, i, m)
        short = law(y, i-1, short_m)
        assert all(path[:2*j] == prefix for path in long)
        assert all(path[:2*j] == prefix for path in short)
        prev = Counter()
        last = Counter()
        for path, v in long.items():
            prev[path[:-2]] += v
            last[path[:-2]] += weight(path)*v
        assert prev == Counter({d: v*p**2 for d, v in short.items()})
        for d, v in short.items():
            assert last[d] in (0, weight(d)*v*p**2)
        a = sum(weight(d)*v for d, v in short.items()) / p**(2*n)
        z = sum(last.values()) / p**(2*n+2)
        assert 0 <= z <= a <= weight(prefix)
        lost += a-z
        strict += a > z
        partial += 0 < z < a
        if max(Counter(d % R for d in prefix).values())+2*(n+1) <= p//2:
            assert a == z == weight(prefix)
            slack += weight(prefix) > 0
    if (p, R, j, n) == (23, 6, 1, 0):
        assert 20*(n+1) <= p and 8*j <= b and lost == 0
    print((p, R, j, n, m, short_m), strict, partial, slack, lost/p**(j-1))
    return strict, partial, slack


if __name__ == "__main__":
    results = [check(*case) for case in (
        (5, 4, 2, 1, 2, 2), (5, 4, 2, 1, 3, 2), (5, 6, 2, 1, 4, 1),
        (7, 4, 2, 1, 2, 1), (5, 3, 1, 0, 1, 0), (23, 6, 1, 0, 1, 0),
        (13, 4, 1, 1, 2, 2), (5, 6, 1, 2, 3, 2))]
    assert all(any(column) for column in zip(*results))
