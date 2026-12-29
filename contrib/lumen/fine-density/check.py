"""Contributor: Lumen, model GPT-6. Rational controls for the relative bound."""
from collections import Counter
from fractions import Fraction as Q
from itertools import product
from math import gcd, perm, prod

if not __debug__:
    raise SystemExit("Assertions required")


def setup(p, R, history, t):
    assert gcd(p, R) == 1 and 20*t <= 3*p and len(history) % 2 == t % 2 == 0
    assert len(set(history)) == len(history) and all(0 < z < p*R for z in history)
    used = Counter(z % R for z in history)
    spare = [p - (c == 0) - used[c] for c in range(R)]
    u = 1 - Q(len(history), p*R)
    D = max(abs(Q(s, p) - u) for s in spare)
    assert u >= Q(3, 4) and D <= Q(1, 10)

    def err(i):
        return 4 * (Q(3, 2)**i - 1) * (D + Q(t, p))

    # Check every possible sequence of bins, including sequences the
    # two particular roots below may never request. For the positive
    # product, choose a fresh letter at every step.
    for offsets in product(range(R), repeat=t):
        left = spare.copy()
        likelihood = Q(1)
        for i, c in enumerate(offsets, start=1):
            likelihood *= Q(p, left[c])
            left[c] -= 1
            assert 2 * min(left) >= p
            assert abs(likelihood * u**i - 1) <= err(i)
        counts = Counter(offsets)
        den = prod(perm(spare[c], a) for c, a in counts.items())
        assert likelihood == Q(p**t, den)
    return spare, u, D, err(t)


def check(p, R, history, roots, l):
    t, b = 2*l, p*R
    spare, u, D, error = setup(p, R, history, t)
    # Independent endpoints in the modular proposal. Group by bin
    # sequence to keep all probability calculations rational.
    def row(x):
        for a in range(p**l):
            v = (x + R**l * a) % b**l
            yield tuple(v // b**i % b for i in range(l))

    bad = Counter()
    events = [Counter() for _ in range(4)]
    for xs, ys in product(*map(row, roots)):
        letters = tuple(z for pair in zip(xs, ys) for z in pair)
        seen = set(history)
        factors = []
        for z in letters:
            c = z % R
            if not z or z in seen:
                bad['repeat' if z else 'zero'] += 1
                factors.append(0)
                break
            factors.append(p - (c == 0) - sum(w % R == c for w in seen))
            seen.add(z)
        legal = 0 not in letters and len(set(history + letters)) == len(history)+t
        assert bool(prod(factors)) == legal
        if not legal:
            continue
        counts = Counter(z % R for z in letters)
        den = prod(perm(spare[c], a) for c, a in counts.items())
        assert den == prod(factors)
        for event, f in zip(events, (1, xs[-1] == b-R, int(xs[-1] < ys[-1]),
                                     1 + sum((a+1)*z*z for a, z in enumerate(letters)))):
            event[den] += f

    assert bad['repeat'] and bad['zero']
    assert sum(events[0].values()) + sum(bad.values()) == p**t
    for idx, event in enumerate(events):
        M = Q(sum(event.values()), p**t)
        actual = sum(Q(a, den) for den, a in event.items())
        assert abs(u**t * actual - M) <= error*M
        if idx == 0:
            assert actual == 1
        if idx == 1:
            assert 0 < M < 1
    print(f"p={p} R={R} t={t} u={u} D={D} legal={sum(events[0].values())}"
          f" zero={bad['zero']} repeat={bad['repeat']}")


check(16, 3, (3, 1, 2, 4), (0, 0), 1)
check(27, 4, tuple(range(1, 21)), (0, 0), 2)
# Endpoint of all three thresholds. Six new letters in bin 1 bring
# its 14 used letters exactly to the cap of 20.
boundary = tuple(3*i for i in range(1, 9)) + tuple(3*i+1 for i in range(14)) + tuple(
    3*i+2 for i in range(8))
sizes, u, D, _ = setup(40, 3, boundary, 6)
assert u == Q(3, 4) and D == Q(1, 10) and sizes[1]-6 == 20
print("Boundary, all 729 offset sequences passed")
