"""Contributor: Lumen, model GPT-6. Exact controls for continued draws."""
from collections import Counter
from fractions import Fraction as Q
from itertools import product
from math import gcd, perm, prod

if not __debug__:
    raise SystemExit("Use Python without -O")


def check(p, r, start, h, seeds, exhausted=False):
    """start is the retained path, seeds give the two ordinary classes."""
    b = p*r
    cap = p//2
    assert gcd(p, r) == 1 and len(start) % 2 == 0
    assert len(set(start)) == len(start) and all(0 < z < b for z in start)
    initial = Counter(z % r for z in start)
    assert max(initial.values(), default=0) <= cap
    if not exhausted:
        assert cap+2*h+1 <= p

    def safe(z):
        return max(Counter(x % r for x in start+z).values(), default=0) <= cap

    def score(z):
        return 1+sum((i+1)*x*x for i, x in enumerate(z))

    # Generate all proposals at once by modular shifts. Weight distinct fresh
    # histories by falling factorials, stopping the cap check at "stop".
    def proposals(t, stop):
        rows = [[(w+r**t*a) % (b**t) for a in range(p**t)] for w in seeds]
        law = Counter()
        for pair in product(*rows):
            z = tuple(w//b**i % b for i in range(t) for w in pair)
            if 0 in z or len(set(start+z)) < len(start+z) or not safe(z[:2*stop]):
                continue
            uses = Counter(x % r for x in z)
            den = prod(perm(p-(s == 0)-initial[s], count) for s, count in uses.items())
            assert den and z not in law
            law[z] = Q(1, den)
        return law

    # Independently calculate offsets from the growing prefix. Enumerate
    # spare letters in order, including after the prefix exceeds the cap.
    def extend(law, i):
        out = Counter()
        for z, q in law.items():
            slot = i % 2
            j = i//2
            u = sum(x*b**a for a, x in enumerate(z[slot::2]))
            assert (seeds[slot]-u) % r**j == 0
            c = ((seeds[slot]-u)//r**j * pow(p**j, -1, r)) % r
            choices = [x for x in range(c, b, r) if x and x not in start+z]
            if not exhausted:
                assert len(choices) >= 2*h-i
            for x in choices:
                out[z+(x,)] += q / len(choices)
        return out

    law = Counter({(): Q(1)})
    for i in range(2*h):
        law = extend(law, i)
    assert law == proposals(h, 0)
    if exhausted:
        assert sum(law.values()) == 0
        print("no spare cube", p, r, start, seeds)
        return False

    assert sum(law.values()) == 1
    masses = []
    for stop in range(h+1):
        marked = Counter({z: q for z, q in law.items() if safe(z[:2*stop])})
        assert marked == proposals(h, stop)
        killed = proposals(stop, stop)
        marginal = Counter()
        for z, q in marked.items():
            marginal[z[:2*stop]] += q
        assert marginal == killed
        for i in range(2*stop, 2*h):
            killed = extend(killed, i)
        assert marked == killed
        masses.append(sum(marked.values(), Q(0)))
    if h:
        full = sum(q*score(z) for z, q in proposals(h, h).items())
        old = sum(q*score(z) for z, q in proposals(h-1, h-1).items())
        change = sum(q*(score(z)-score(z[:-2])) for z, q in proposals(h, h-1).items())
        assert full-old <= change
        assert (full-old < change) == (masses[-1] < masses[-2])
    print((p, r, start, h, seeds), "paths", len(law), "survival", *masses)
    return h and 0 < masses[-1] < masses[-2]


if __name__ == "__main__":
    results = [check(*case) for case in (
        (2, 1, (), 0, (0, 0)),
        (5, 2, (2, 1), 1, (0, 0)),
        (5, 2, (2, 4), 1, (0, 1)),
        (7, 4, (3, 4), 1, (3, 3)),
        (9, 2, (2, 4), 2, (0, 0)),
        (9, 2, (1, 3, 5, 7), 2, (1, 3)),
        (11, 2, (2, 4, 6, 1), 2, (0, 2)),
        (11, 4, (3, 4), 2, (7, 15)),
        (3, 2, (2, 1), 1, (0, 0), True))]
    assert any(results)
