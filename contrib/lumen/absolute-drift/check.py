"""Contributor: Lumen, model GPT-6. Exact controls for issue #255."""
from collections import Counter
from fractions import Fraction as F
from math import gcd, perm, prod

if not __debug__:
    raise RuntimeError("Run with assertions enabled")


def paths(p, R, n, frozen, offsets, names):
    """Enumerate the first n shifts in both words, aggregating the last pair.

    k=1 and m=n+3, so the last position has an unused digit above it.
    When R=1 there is no offset state, so group from the outset.
    """
    b = p*R
    m = n+3
    roots = tuple(b**m - (b-c)*b + a for a, c in zip(frozen[-2:], offsets))
    assert all(0 <= w < b**m for w in roots)
    prefix = set(frozen) | {0}
    groups = Counter()

    def visit(words, digits, den):
        side = len(digits) % 2
        depth = 1 + len(digits)//2
        if depth == 1+n:
            assert tuple(w//b**j % b for j in range(depth) for w in words) == frozen[-2:]+digits
            assert all((w-w0) % (b*R**n) == 0 for w, w0 in zip(words, roots))
            last = tuple(w//b**depth % R for w in words)
            projected = tuple(y if y in names else None for y in digits)
            counts = tuple(sum(y % R == c for y in frozen+digits) for c in range(R))
            groups[projected, counts, last, den] += 1
            return
        options = {}
        for a in range(p):
            w = (words[side] + b**depth * R**(m-depth)*a) % (b**m)
            options[w//b**depth % b] = w
        assert len(options) == p and len({y % R for y in options}) == 1
        choices = options.keys() - prefix - set(digits)
        assert choices
        for y in choices:
            out = list(words)
            out[side] = options[y]
            visit(tuple(out), digits+(y,), den*len(choices))

    if R == 1:
        groups[(), (len(frozen),), (0,)*(2*(n+1)), 1] = 1
    else:
        visit(roots, (), 1)

    # Within a bin, count every untracked nonzero letter by multiplicity.
    # Each draw updates the count before the next slot, even in the same bin.
    def finish(digits, counts, slots, num, den):
        if not slots:
            yield frozen+digits, counts, num, den
            return
        c = slots[0]
        size = p-int(c == 0)-counts[c]
        available = [y for y in names if y % R == c and y not in digits]
        assert size > 0 and len(available) <= size
        nxt = list(counts)
        nxt[c] += 1
        for y in available:
            yield from finish(digits+(y,), nxt, slots[1:], num, den*size)
        if len(available) < size:
            yield from finish(digits+(None,), nxt, slots[1:], num*(size-len(available)), den*size)

    for (digits, counts, slots, den), num in groups.items():
        for path, end, mult, denom in finish(digits, counts, slots, num, den):
            prior = list(end)
            for c in slots[-2:]:
                prior[c] -= 1
            yield path, max(prior) <= p//2, max(end) <= p//2, slots[-1] == slots[-2], mult, denom


def check(p, R, n, frozen, offsets, regime):
    b = p*R
    j = len(frozen)//2
    i = j+n
    assert gcd(p, R) == 1 and R <= p**n and 3*(p//2+2*(n+1)) <= 2*p
    assert len(set(frozen)) == 2*j == len(frozen) and all(0 < y < b for y in frozen)
    assert max(Counter(y % R for y in frozen).values()) <= p//2 and 2*(i+1) <= b
    x, y, z = names = (b-1, b-2, b-3)
    assert set(names).isdisjoint(frozen)
    # Shared letters between atoms, repeated coordinates, zero, and cutoffs.
    tests = {
        "mixed": ((j+1, i+1), [((x, y), F(1, 3)), ((x, z), F(1, 6))]),
        "repeat": ((i+1, i+1), [((x, x), F(1, 2)), ((0, z), F(1, 4))]),
        "stale": ((0, i+1), [((1, y), F(1, 4))]),
        "fixed": ((i, j), [((x, z), F(1, 2))]),
        "open": ((i+1, i+2), [((x, z), F(2, 5)), ((z, y), F(1, 2))]),
        "empty": ((), [((), F(1))]),
        "zero_mass": ((i+1,), []),
    }
    outcomes = list(paths(p, R, n, frozen, offsets, names))
    total = sum(F(u, v) for *_, u, v in outcomes)
    assert total == 1
    survive = sum(F(u, v) for _, J, _, _, u, v in outcomes if J)
    end = sum(F(u, v) for _, _, ok, _, u, v in outcomes if ok)
    if regime == "cross":
        assert 0 < end < survive < 1
    if regime == "overfull":
        assert end == 0 < survive < 1
    if regime == "killed":
        assert survive == end == 0
    if regime == "last":
        assert 0 == end < survive == 1
    if R > 1:
        assert {same for _, _, _, same, _, _ in outcomes} == {False, True}

    def density(l):
        return 1-F(2*l, b)

    def deviation(path, l):
        H = sum(w for tup, w in atoms if all(
            d and d not in path[:2*min(c, l)] for c, d in zip(due, tup)))
        center = (sum(w for _, w in atoms)*prod(density(min(c, l)) for c in due)
                  if weighted else density(l)**a)
        return H-center

    fine = 0
    for label, (due, atoms) in tests.items():
        a = len(due)
        M = F(p)*max((sum(w for tup, w in atoms if tup[q] == letter)
                   for q in range(a) for letter in {tup[q] for tup, _ in atoms}), default=F(0))
        cap = 2*a*(M+1)/p
        coarse = F((2+4*9**(n+1))*a, b)
        for weighted in [True, False]:
            start = deviation(frozen, j)
            mean = signed = second = wrong = F(0)
            for path, J, ok, _, u, v in outcomes:
                before, after = deviation(path, i), deviation(path, i+1)
                change = after-before
                assert -2*a*M/p <= change <= F(2*a, b)
                assert abs(change) <= cap and abs(before-start) <= n*cap
                mean += F(u, v)*abs(change)
                second += F(u, v)*change**2
                signed += F(u, v)*J*change
                wrong += F(u, v)*ok*change
            assert abs(signed) <= mean <= coarse and second <= cap*coarse
            assert abs(signed) <= 10*coarse*(F(1, 10)+F(1, p))
            if label == "zero_mass" and not weighted and R == 1:
                assert mean == cap == F(2, p)
            if p == 53 and label == "open" and weighted:
                assert abs(start) == F(1836, 14045) > F(1, 10)
            if label == "open" and not weighted:
                if regime in ("last", "cross"):
                    assert signed != wrong
                print("open ordinary E|Z|, E[JZ], final-mask variant", mean, signed, wrong)
            if regime == "fine" and (label in ("open", "empty") or (weighted and label == "mixed")):
                # R=1, so the ordinary and narrow tests coincide. Use l=t=0.
                h = 2*(n+1)
                spare, U = p-1-2*j, density(j)
                D = max(abs(start), abs(F(spare, p)-U), abs(F(perm(spare, n), p**n)-U**n))
                assert R == 1 and 2 <= p**n and F(3, 4) <= U <= 1
                assert 20*h <= 3*p and D < F(1, 10), (label, weighted, D)
                assert a <= n and (weighted or all(c > i for c in due))
                assert all(len(set(tup)) == a for tup, _ in atoms)
                K = (8*(F(3, 2)**h-1)*h+4+6*n*n+2*n+1)*F(4, 3)**(2*n+1)
                rate = 3*n*(K+1)+4*n*n*(9**(n+1)+n+1)
                assert abs(signed) <= rate*(D+F(1, p))/b
                if p > 10**9 and label == "mixed":
                    assert rate*(D+F(1, p))/b < mean/100
                    print("mixed signed/absolute below 1/100 by the small-D bound")
                fine += 1
    print(regime, "groups", len(outcomes), "paths", sum(u for *_, u, v in outcomes),
          "survival", survive, end, "fine", fine)


if __name__ == "__main__":
    check(9, 1, 0, (1, 2, 3, 4), (0, 0), "last")
    check(21, 2, 1, tuple(range(1, 16))+(17,), (1, 1), "killed")
    check(33, 2, 2, tuple(range(1, 24))+(25, 27, 29), (1, 0), "cross")
    check(33, 2, 2, tuple(range(1, 28))+(29,), (1, 0), "overfull")
    check(53, 1, 2, (1, 2, 3, 4), (0, 0), "coarse")
    check(73, 1, 2, (1, 2, 3, 4), (0, 0), "fine")
    check(10**9+7, 1, 2, (1, 2, 3, 4), (0, 0), "fine")

    n = 800
    h = 2*(n+1)
    K = (8*(F(3, 2)**h-1)*h+4+6*n*n+2*n+1)*F(4, 3)**(2*n+1)
    rate = 3*n*(K+1)+4*n*n*(9**(n+1)+n+1)
    coarse = (2+4*9**(n+1))*n
    assert 10*coarse < rate and 10**770 < rate < 10**771
    print("n = a = 800, coarse digits", len(str(coarse)), "drift digits", 771)
