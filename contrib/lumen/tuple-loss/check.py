"""Contributor: Lumen, model GPT-6. Exact finite controls for issue 249."""
from collections import Counter
from fractions import Fraction as Q
from math import perm, prod

if not __debug__:
    raise RuntimeError("Run with assertions enabled")


def direct(offset):
    # Two lower letters and one frozen pair. The words have a digit
    # above the three new pairs. Explore every positive-mass branch.
    p, R, m = 9, 2, 5
    b = p*R
    roots = (b**m-offset*b+3, b**m-8*b+4)
    wrapped = equal = different = False

    def walk(words, path, den):
        nonlocal wrapped, equal, different
        a = len(path)
        if a == 6:
            read = tuple((w//b**j) % b for j in range(4) for w in words)
            assert read == (3, 4) + path
            assert all((x-y) % (b*R**3) == 0 for x, y in zip(words, roots))
            equal |= path[-1] % R == path[-2] % R
            different |= path[-1] % R != path[-2] % R
            yield (1, 2) + read, 1, den
            return
        side = a % 2
        j = 1+a//2
        options = {}
        for c in range(p):
            raw = words[side] + b**j * R**(m-j)*c
            wrapped |= raw >= b**m
            v = raw % b**m
            letter = v // b**j % b
            options[letter] = v
        assert len(options) == p and len({x % R for x in options}) == 1
        choices = options.keys() - {0, 1, 2, 3, 4, *path}
        assert choices
        for x in choices:
            out = list(words)
            out[side] = options[x]
            yield from walk(out, path+(x,), den*len(choices))

    yield from walk(roots, (), 1)
    assert wrapped and equal and different


def grouped(p, n):
    # R=1. Every spare letter has the same probability at a slot.
    # All other letters are exchangeable and never equal a tested one.
    t = 2*(n+1)
    den = perm(p-5, t)
    names = frozenset((5, 6, 7))

    def walk(path, available, multiplicity):
        if len(path) == t:
            yield (1, 2, 3, 4)+path, multiplicity, den
            return
        for d in available:
            yield from walk(path+(d,), available-{d}, multiplicity)
        other = p-5-len(path)-len(available)
        yield from walk(path+(8+len(path),), available, multiplicity*other)

    yield from walk((), names, 1)


def alive(path, depth, letters, due):
    return all(d and d not in path[:2*min(depth, end)] for d, end in zip(letters, due))


def check(paths, n, p, R, *, upper_strict=True):
    j, i, b = 2, 2+n, p*R
    cases = {
        "dead": ((3, 6), (j, i+1)),
        "expired": ((3, 6), (j-1, i+1)),
        "frozen": ((5, 6), (j+1, i)),
        "middle": ((5, 6), (j+1, i+1)),
        "middle2": ((5, 7), (j+1, i+1)),
        "both": ((5, 6), (i+1, i+1)),
        "samebin": ((5, 7), (i+1, i+1)),
    }
    if n == 3:
        cases["mixed"] = ((5, 6, 7), (j+1, i+1, i+1))
    counts = Counter()
    leaves = 0
    for path, mult, den in paths:
        leaves += 1
        counts["total", den] += mult
        assert len(path) == len(set(path)) == 2*(i+1)
        for label, (letters, due) in cases.items():
            start, before, after = (alive(path, depth, letters, due) for depth in (j, i, i+1))
            assert start >= before >= after
            active = {d for d, end in zip(letters, due) if end > i}
            hits = len(active.intersection(path[-2:]))
            actual = before - after
            assert actual == (before and hits > 0)
            if actual:
                counts[label, den] += mult
            if before and hits == 2:
                counts[label+" double", den] += mult
            for d in active:
                for pos in (-2, -1):
                    low = start and path[pos] == d and set(letters).isdisjoint(path[2*j:-2])
                    event = before and path[pos] == d
                    high = start and path[pos] == d and d not in path[2*j:-2]
                    assert low <= event <= high
                    if label == "middle":
                        counts["low strict", den] += (low < event)*mult
                        counts["high strict", den] += (event < high)*mult

    def mass(label):
        return sum((Q(num, den) for (k, den), num in counts.items() if k == label), Q(0))

    assert mass("total") == 1
    assert mass("dead") == mass("frozen") == 0 < mass("expired")
    assert mass("low strict") > 0 and (mass("high strict") > 0) == upper_strict
    assert mass("both double") and mass("samebin double")
    print("p R n leaves", p, R, n, leaves)
    print("middle, both, double", mass("middle"), mass("both"), mass("both double"))
    print("strict gaps", mass("low strict"), mass("high strict"))
    if R != 1:
        return

    # Check the hypotheses of (5) and the two centred bounds at R=1.
    # The ordinary and narrow classes both contain all p^n words.
    u = 1-Q(2*j, b)
    t = 2*(n+1)
    D = max(abs(Q(p-5, p)-u), abs(Q(perm(p-5, n), p**n)-u**n))
    assert Q(3, 4) <= u <= 1 and D <= Q(1, 10) and 20*t <= 3*p
    assert 2 <= p**n and 2*(i+1) <= b  # l=t_window=0
    K = (8*(Q(3, 2)**t-1)*t + 4 + 6*n*n + 2*n+1)*Q(4, 3)**(2*n+1)
    C = 3*n*(K+1) + 4*n*n*(9**(n+1)+n+1)
    for label, (letters, due) in cases.items():
        A = sum(end > i for end in due)
        start = int(alive((1, 2, 3, 4), j, letters, due))
        lead = Q(2*A, b)/u
        tol = lead*K*(D+Q(1, p)) + Q(4*A*A*9**(n+1), b*b)
        assert abs(mass(label)-lead*start) <= tol
        assert mass(label+" double") <= Q(4*A*A*9**(n+1), b*b)
    # Two atoms with identical deadlines, weights summing to 3/4.
    for weighted in (True, False):
        due = cases["middle" if weighted else "both"][1]
        weights = (Q(1, 2), Q(1, 4)) if weighted else (Q(1, 2), Q(1, 2))
        # 6 and 7 have the same law in one bin, even after swapping
        # the second letter of the middle-deadline test.
        assert mass("middle") == mass("middle2")
        loss = (weights[0]*mass("middle")+weights[1]*mass("middle2")) if weighted else (
            weights[0]*mass("both") + weights[1]*mass("samebin"))
        def center(depth):
            return sum(weights)*prod(1-Q(2*min(depth, end), b) for end in due)
        dev = sum(weights)-center(j)
        change = center(i)-center(i+1)-loss
        A = sum(end > i for end in due)
        lead = Q(2*A, b)/u
        tol = lead*K*(D+Q(1, p)) + Q(4*A*A*9**(n+1), b*b)
        budget = Q(4*A*(n+1), b*b)*sum(weights)
        assert -tol-budget <= change+lead*dev <= tol
        # Allow a discrepancy large enough to cover the actual starting test too.
        DD = max(D, abs(dev))
        assert DD <= Q(1, 10)
        bound = C*(DD+Q(1, p))/b
        assert abs(change) <= bound < loss/100
        assert abs(center(i)-center(i+1)-2*loss) > bound
        print("weighted", weighted, "bound/loss <", Q(1, 100))


if __name__ == "__main__":
    check(direct(4), 2, 9, 2, upper_strict=False)
    check(direct(5), 2, 9, 2)
    check(grouped(10**10+19, 3), 3, 10**10+19, 1)

    # Sizes at the paper's block length. Exact powers of ten.
    n = 800
    t = 2*(n+1)
    K = (8*(Q(3, 2)**t-1)*t + 4 + 6*n*n + 2*n+1)*Q(4, 3)**(2*n+1)
    C = 3*n*(K+1) + 4*n*n*(9**(n+1)+n+1)
    for name, value in (("K", K), ("rateK", C)):
        power = len(str(value.numerator // value.denominator))
        assert 10**(power-1) < value < 10**power
        print("n = 800,", name, "has", power, "digits before the decimal point")
