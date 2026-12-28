"""Contributor: Lumen, model GPT-6. Exact checks independent of the Lean build."""
from fractions import Fraction as Q
from functools import cache
from itertools import permutations, product
from math import prod


@cache
def weight(p, m, k):
    if k > p // 2:
        return Q(0)
    return Q(p**k, prod(range(m-k+1, m+1)))


@cache
def mixture(p, m, n, a, b):
    """Enumerate every possible row and sign, including the all-tails leaf."""
    def f(k):
        return weight(p, m, k) / 5**k

    assert a <= n
    total = f(a) * f(b) / 2**n
    for t in range(1, n+1):
        cov = f(t+b) - f(t)*f(b)
        for sign in (-1, 1):
            g = f(a) + sign * Q(3, 5) * (a == t)
            h = f(b) + sign * Q(5, 3) * 2**t * cov
            assert abs(g) <= 1 and abs(h) <= 1
            total += g*h / 2**(t+1)
    assert total == f(a+b)
    return total


def direct(p, R, U, w):
    if len(set(w)) != len(w) or (set(w) & (U | {0})):
        return Q(0)
    # Sequential probability ratios instead of falling factorials.
    used = [0] * R
    result = Q(1)
    for d in w:
        c = d % R
        used[c] += 1
        if used[c] > p//2:
            return Q(0)
        result *= Q(p, p - (c == 0) - used[c] + 1)
    return result


@cache
def sign_mean(a, b):
    def side(k, positive):
        return Q(1) if k == 0 else Q(2*positive, 2**k)

    return sum(side(a, s) * side(b, 1-s) for s in (0, 1)) / 2


def separated(p, R, U, x, y):
    if any(len(set(v)) != len(v) or set(v) & (U | {0}) for v in (x, y)):
        return Q(0)
    signs = prod(sign_mean(x.count(d), y.count(d)) for d in set(x+y))
    assert sign_mean(0, 0) == 1
    a, b = [tuple(d % R for d in side) for side in (x, y)]
    bins = prod(mixture(p, p - (c == 0), len(x), a.count(c), b.count(c))
                for c in range(R))
    return signs * bins * 10**(len(x)+len(y))


def words(p, R, r, m, l, U):
    b, i = p*R, r+m
    c = pow(R**i, -1, p**i)
    step, size = b**(m-l) * R**l, b**m

    def read(u, v, length):
        return tuple(t // b**j % b for j in range(length) for t in (u, v))

    base, redrawn = Q(0), Q(0)
    for root in range(2, p**i, p):
        u, v = [R**i * (c*root**e % p**i) for e in (2, 3)]
        a, d = u // b**r, v // b**r
        x = read(u, v, r)
        y = read(a, d, m)
        assert x + y == read(u, v, i)
        score = direct(p, R, U, x + y)
        assert score == separated(p, R, U, x, y)
        base += score
        for j, k in product(range(p**l), repeat=2):
            y = read((a+step*j) % size, (d+step*k) % size, m)
            score = direct(p, R, U, x + y)
            assert score == separated(p, R, U, x, y)
            redrawn += score
    return (base - redrawn/p**(2*l)) / p**(i-1)


def deadlines():
    # Three pairs, with cuts after pair one and pair two. Test both halves
    # against the direct definition using the unused alphabet after each prefix.
    alphabet = set(range(4))
    tuples = list(permutations(range(4), 2))
    checks = changes = 0
    for word in product(range(4), repeat=6):
        unused = [alphabet - {0} - set(word[:2*d]) for d in range(5)]
        for r in (1, 2):
            left = [alphabet - {0} - set(word[:2*min(r, d)]) for d in range(5)]
            right = [alphabet - {0} - set(word[2*r:2*d]) for d in range(5)]
            for a, b in product(range(5), repeat=2):
                for u, v in tuples:
                    direct_pass = u in unused[a] and v in unused[b]
                    split = (u in left[a] and v in left[b] and
                             u in right[a] and v in right[b])
                    assert direct_pass == split
                    checks += 1
                    if a == r and direct_pass and u not in unused[r+1]:
                        changes += 1
    assert changes > 0
    # Unit mass split into 12 atoms, or a subprobability by omitting atoms.
    # t = +/- 12 log(2), center = 1/3. All values are rational.
    for sign in (-1, 1):
        for size in range(13):
            for hits in range(size+1):
                factors = (1 + (Q(2)**sign - 1)*(j < hits) for j in range(size))
                assert Q(2)**(-4*sign) * prod(factors) == Q(2)**(sign*(hits-4))
    print(checks, "deadline checks passed,", changes, "changes at the cut")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Assertions required")
    deadlines()
    for p in (2, 3, 5, 7, 11, 17):
        for m in (p-1, p):
            for a, b in product(range(10), repeat=2):
                mixture(p, m, 9, a, b)
    print("1,200 count pairs passed")
    for w in product(range(10), repeat=4):
        for U in (set(), {3, 8}):
            assert direct(5, 2, U, w) == separated(5, 2, U, w[:2], w[2:])
    print("20,000 word and forbidden set cases passed")
    cases = [((5, 3, 1, 1, 1, set()), Q(0)),
             ((7, 3, 1, 1, 1, {1}), Q(-7, 40)),
             ((5, 4, 2, 2, 1, set()), Q(-5, 256))]
    for args, expected in cases:
        result = words(*args)
        assert result == expected
        print("weighted difference", args, result)
