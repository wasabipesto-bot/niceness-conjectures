"""Contributor: Lumen, model GPT-6. Exact enumeration, Python 3.10+."""
from collections import Counter
from fractions import Fraction as Q
from itertools import product
from math import gcd, perm, prod

if not __debug__:
    raise SystemExit("Do not disable assertions")


def check(p, R, m, k, lower, roots, n, expect_cross=False):
    b = p * R
    l = n + 1
    assert gcd(p, R) == 1 and k + l <= m
    assert all(0 <= x < b**m for x in roots) and len(lower) % 2 == 0
    previous = lower + tuple(x // b**i % b for i in range(k) for x in roots)
    used = Counter(z % R for z in previous)
    assert len(previous) == len(set(previous)) and all(0 < z < b for z in previous)
    assert max(used.values(), default=0) <= p // 2
    assert 3 * (p // 2 + 2 * l) <= 2 * p
    sizes = [p - (s == 0) - used[s] for s in range(R)]
    starts = tuple(x // b**k for x in roots)

    def shifted(x):
        words = []
        wrapped = False
        for a in range(p**l):
            raw = x + b**k * R**(m-k) * a
            y = raw % b**m
            wrapped |= raw != y
            assert x % b**k == y % b**k
            w = y // b**k % b**l
            words.append(tuple(w // b**i % b for i in range(l)))
        C = x // b**k
        assert sorted(sum(z*b**i for i, z in enumerate(t)) for t in words) == list(
            range(C % R**l, b**l, R**l))
        hits = Counter(t[-1] for t in words)
        for z in range(b):
            a = (C - b**n * z) % R**l
            assert hits[z] == len(range(a, b**n, R**l))
            assert abs(hits[z] * R - p**n) < R
        return words, wrapped

    # One simultaneous shift for each entire word. Compute probabilities
    # from the endpoint multiplicities, without simulating intermediate draws.
    (left, wrap1), (right, wrap2) = map(shifted, roots)
    reference = Counter()
    for u, v in product(left, right):
        digits = u + v
        if 0 in digits or len(set(previous + digits)) != len(previous) + 2*l:
            continue
        counts = Counter(z % R for z in digits)
        den = prod(perm(sizes[c], t) for c, t in counts.items())
        assert den * 3**(2*l) >= p**(2*l)
        reference[u[-1], v[-1]] += Q(1, den)

    # Independently grow the actual square-first, without-replacement law.
    # At digit i, solve for its offset from the previously written digits.
    direct = Counter()
    crossed = False

    def draw(prefix, residues, mass):
        nonlocal crossed
        slot = len(prefix) % 2
        i = len(prefix) // 2
        if i == l:
            direct[prefix[-2:]] += mass
            return
        x = residues[slot]
        assert x % R**i == 0
        c = x // R**i * pow(p**i, -1, R) % R
        spare = [z for z in range(c, b, R) if z and z not in previous + prefix]
        assert len(spare) * 3 >= p
        if p - (c == 0) - len(spare) + 1 > p // 2:
            crossed = True
        prob = mass / len(spare)
        for z in spare:
            nxt = list(residues)
            nxt[slot] -= z * b**i
            draw(prefix + (z,), nxt, prob)

    draw((), starts, Q(1))
    assert sum(direct.values()) == 1 and direct == reference
    assert all(z != y for z, y in direct)
    if expect_cross:
        assert crossed and wrap1 and wrap2 and k > 0 and starts[0] % R == starts[1] % R
    C = 3**(2*l)
    q = Q(2, b)
    marginals = [Counter(), Counter()]
    for (z, y), mass in direct.items():
        marginals[0][z] += mass
        marginals[1][y] += mass
    maxima = [max(row.values()) for row in marginals] + [max(direct.values())]
    if R <= p**n:
        assert max(maxima[:2]) <= C*q and maxima[2] <= C*q*q
    print(f"p={p} R={R} m={m} k={k} n={n} width={R <= p**n} crossed={crossed}"
          f" pairs={len(direct)} maxima", *maxima)


check(9, 1, 1, 0, (), (0, 0), 0)
check(11, 4, 2, 1, (2, 3), (1, 4), 0)  # exact counting only, width fails
check(23, 4, 4, 1, tuple(range(4, 41, 4)),
      (92**4 - 4*92 + 44, 92**4 - 8*92 + 3), 1, expect_cross=True)
check(25, 6, 4, 2, (7, 11),
      (1 + 2*150 + 31*150**2, 3 + 4*150 + 35*150**2), 1)
