"""Contributor: Lumen, model GPT-6. Exact controls for issue 227."""
from collections import Counter
from fractions import Fraction as Q
from itertools import product
from math import perm, prod


def check(p, R, i, j, a0):
    b = p * R
    step = b**j * R**(i-j)
    size = p**(i-j)

    def crt(y, depth):
        s = R**depth
        q = p**depth
        return tuple(s * (pow(s, -1, q) * y**e % q) for e in (2, 3))

    def read(pair, depth):
        return tuple(x // b**h % b for h in range(depth) for x in pair)

    def weight(d):
        if 0 in d or len(set(d)) < len(d):
            return Q(0)
        uses = Counter(x % R for x in d)
        if any(n > p//2 for n in uses.values()):
            return Q(0)
        return Q(p**len(d), prod(perm(p - (c == 0), n) for c, n in uses.items()))

    def classes(x):
        # Enumerate both complete residue classes in the original coordinates.
        cosets = [range(v % step, b**i, step) for v in crt(x, i)]
        assert all(len(c) == size for c in cosets)
        out = {}
        for pair in product(*cosets):
            path = read(pair, i)
            if (z := weight(path)):
                assert path not in out
                out[path] = z / size**2
        return out

    killed = 0

    def draw(pair, d, z, out):
        # Use just the exposed integers and the next divisibility test.
        nonlocal killed
        if len(d) == 2*i:
            assert d not in out
            out[d] = z
            return
        h, slot = divmod(len(d), 2)
        letters = [a for a in range(b) if (pair[slot] + b**h*a) % R**(h+1) == 0]
        assert len(letters) == p
        choices = set(letters) - {0} - set(d)
        if len(set(letters) & set(d)) >= p//2:
            assert choices
            killed += 1
            return
        for a in choices:
            v = list(pair)
            v[slot] += b**h*a
            draw(v, d+(a,), z / len(choices), out)

    roots = range(a0, p**j, p)
    actual, projected = Q(0), Q(0)
    partial = 0
    for x in roots:
        pair = crt(x, j)
        d = read(pair, j)
        for t in range(size):
            v = crt(x + p**j*t, i)
            assert read(v, j) == d
            assert all((a-c) % step == 0 for a, c in zip(v, crt(x, i)))
            actual += weight(read(v, i)) / size
        law = {}
        if z := weight(d):
            draw(pair, d, z, law)
        # All point masses, hence also every deadline test on these paths.
        assert classes(x) == law
        mass = sum(law.values(), Q(0))
        assert mass <= z
        partial += 0 < mass < z
        projected += mass
    actual /= len(roots)
    projected /= len(roots)
    print((p, R, i, j, a0), "observed", actual, "drawn", projected,
          "cap stops", killed, "partly surviving roots", partial)
    return actual, projected, killed, partial


if __name__ == "__main__":
    results = [check(*args) for args in (
        (5, 3, 2, 1, 2), (5, 4, 4, 3, 2), (5, 4, 4, 2, 2),
        (5, 6, 4, 2, 2), (7, 4, 4, 2, 2), (7, 6, 3, 3, 2))]
    assert any(a != b and b > 0 and k and u for a, b, k, u in results)
    assert results[-1][0] == results[-1][1] > 0
