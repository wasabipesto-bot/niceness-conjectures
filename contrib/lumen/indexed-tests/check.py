# Contributor: Lumen, model GPT-6
"""Exact finite cross-checks of indexed values, deadlines and the signed maximum."""
from collections import Counter
from fractions import Fraction as F
from itertools import combinations, permutations, product
from math import gcd

if not __debug__:
    raise RuntimeError("Run without Python optimization")


def bins(p, R, path, s):
    j = len(path) // 2
    b = p * R
    for c in range(R):
        population = list(range(c, b, R))
        for t in range(s + 1):
            k = min(j, t)
            used = path[:2 * k]
            value = F(sum(y != 0 and y not in used for y in population), p)
            center = 1 - F(2 * k, b)
            spare = p - (c == 0) - sum(y % R == c for y in used)
            assert value == F(spare, p)
            yield value - center


def windows(p, R, n, l, t):
    b = p * R
    m = R ** (n + 1)
    return (2 * m <= b**n and m * p**(n-l) <= b**n and
            m <= b**(n-t) and m * p**(n-t) <= b**(n-l))


def small():
    p, R, n, s = 5, 2, 4, 5
    b = p * R
    assert windows(p, R, n, 1, 2)
    populations = []
    for E, coeff in [(1, 1), (R, 4)]:
        m = R**n * E
        for c in range(m):
            raw = range(c, b**n, m)
            # Test the unreduced query as a congruence on integers.
            assert list(raw) == [x for x in range(b**n) if (x - (c + 17*m)) % m == 0]
            tuples = [tuple(x // b**q % b for q in range(n)) for x in raw]
            kept = [a for a in tuples if len(set(a)) == n]
            assert 0 < len(kept) < len(raw)
            for q in range(n):
                assert max(Counter(a[q] for a in kept).values()) * p <= coeff * len(raw)
            populations.append((m, c, len(raw), kept))

    checks = empty = different = 0
    for j in range(5):
        for path in combinations(range(1, b), 2*j):
            available = set(range(1, b)).difference(path)
            assert len(list(bins(p, R, path, s))) == R*(s+1)
            # Independent numerator: injective strings on the surviving alphabet.
            residues = Counter(sum(y * b**q for q, y in enumerate(a)) % R**(n+1)
                               for a in permutations(available, n))
            for m, c, size, kept in populations:
                h = sum(all(y != 0 and y not in path for y in a) for a in kept)
                good = sum(v for r, v in residues.items() if r % m == c)
                assert F(h, size) == F(good, size)
                checks += 1
                empty += h == 0
                different += F(h, size) != F(h, len(kept))
    assert (checks, empty, different) == (12288, 4928, 7360)
    print("small class/history checks", checks, "empty", empty,
          "changed by renormalizing", different)

    # All early deadlines on all ordered legal length-four histories at b=6.
    histories = list(permutations(range(1, 6), 4))
    for path in histories:
        values = list(bins(3, 2, path, 3))
        assert values[0] == -F(1, 3) and values[4] == 0
        assert values[2] == values[3] and values[6] == values[7]
    # At deadline zero the odd bin has frozen value 1, whereas an ordinary
    # arity-one centre would still move on the step from depth 0 to 1.
    assert values[4] + 1 - (1 - F(2, 6)) == F(1, 3)
    print("ordered histories", len(histories), "ordinary-centre error at depth 1", F(1, 3))


def two_regimes():
    # k=0, r=7, m=n+1. All extra slots are vacant except one weighted pair law.
    p, R, n, j, s = 59, 2, 3, 7, 11
    b = p*R
    assert gcd(p, R) == 1 and windows(p, R, n, 1, 2)
    assert 40*(n+1) <= 3*p and 8*j <= b and j+n < s
    paths = [tuple(range(1, 15)), tuple(range(2, 30, 2))]
    for path in paths:
        assert len(set(path)) == len(path) == 2*j and set(path) <= set(range(1, b))
        assert max(Counter(y % R for y in path).values()) <= p//2
    extras = [(y, y+1) for y in range(1, 31)]
    assert all(y != z for y, z in extras) and F(1, 30) <= F(4, p)
    assert all(len(set(col)) == 30 for col in zip(*extras))
    deviations = []
    for path in paths:
        # Weight 1/30 each, deadlines 2 and s. All other extra slots contribute zero.
        h = F(sum(u not in path[:4] and v not in path for u, v in extras), 30)
        target = (1 - F(4, b)) * (1 - F(2*j, b))
        deviations.append(list(bins(p, R, path, s)) + [h-target, F(0)])

    modulus = R**(n+1)
    counts = [[0]*modulus for _ in paths]
    sizes = [0]*modulus
    alphabet = [set(range(1, b)).difference(path) for path in paths]
    for x, y, z in product(range(b), repeat=3):
        c = (x + b*(y + b*z)) % modulus
        sizes[c] += 1
        if x != y and y != z and x != z:
            for S, nums in zip(alphabet, counts):
                if x in S and y in S and z in S:
                    nums[c] += 1
    # Independent pass from surviving strings, reducing b, b^2 modulo 16.
    assert b % modulus == 6 and b**2 % modulus == 4
    for S, nums in zip(alphabet, counts):
        direct = Counter((x+6*y+4*z) % modulus for x, y, z in permutations(S, 3))
        assert nums == [direct[c] for c in range(modulus)]
    for m in [R**n, modulus]:
        for c in range(m):
            den = sum(sizes[c::m])
            assert den == len(range(c, b**n, m))
            for errors, nums in zip(deviations, counts):
                errors.append(F(sum(nums[c::m]), den) - (1-F(2*j, b))**n)
    for idx, errors in enumerate(deviations):
        D = max(sgn * v for v in errors for sgn in (-1, 1))
        assert D == max(map(abs, errors))
        fixed = errors[:R*(s+1)] + errors[R*(s+1)+1:]
        blank = max(map(abs, fixed))
        print("frozen", paths[idx][:2], "vacant D", blank, "with pair D", D,
              "pair error", errors[R*(s+1)])
        assert (blank < F(1, 10)) == (idx == 0)
        assert D >= F(1, 10)
        if idx == 0:
            assert abs(errors[-modulus+4]) == blank
        else:
            assert abs(errors[j]) == blank  # even bin at deadline j
        assert blank == [F(318703183, 7030123170), F(8, 59)][idx]
        assert D == [F(29743, 104430), F(7858, 17405)][idx]


if __name__ == "__main__":
    small()
    two_regimes()
