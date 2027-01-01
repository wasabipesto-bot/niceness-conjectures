# Contributor: Lumen, model GPT-6
"""Exact word/color identities and redraw checks, independent of the Lean proof."""
from fractions import Fraction as Q
from functools import lru_cache
from itertools import product
from math import ceil, floor


def clean(w, forbidden):
    return len(set(w)) == len(w) and not set(w) & forbidden


@lru_cache(None)
def accepts(b, word, forbidden, positive):
    if not clean(word, forbidden):
        return frozenset()
    return frozenset(mask for mask in range(1 << b)
                     if all(((mask >> d) & 1) == positive for d in word))


def word_tests():
    cases = broken = 0
    for b in range(1, 5):
        words = [w for n in range(4) for w in product(range(b), repeat=n)]
        for bits in range(2**b):
            forbidden = frozenset(d for d in range(b) if bits >> d & 1)
            for x, y in product(words, repeat=2):
                left = accepts(b, x, forbidden, True)
                right = accepts(b, y, forbidden, False)
                scale = 2**(len(x)+len(y))
                expected = (1 << b)*clean(x+y, forbidden)
                assert scale*len(left & right) == expected
                broken += scale*len(left)*len(right) != (1 << b)*expected
                cases += 1
    assert broken > 0
    print("word tests, independent-color failures", cases, broken)


def block(b, k, t):
    return tuple(floor(b**h*u) % b for h in range(1, k+1) for u in t)


def decode(b, k, xy):
    return tuple((u//b**h) % b for h in reversed(range(k)) for u in xy)


def sample_tests():
    cases = hits = changes = 0
    for b, r, m in [(2, 0, 1), (3, 1, 1), (4, 1, 1), (6, 1, 2), (8, 2, 1)]:
        for N, shift, forbidden in product([Q(32), Q(103, 2)], [Q(-2), Q(-1, 4)],
                                            [frozenset(), frozenset({0})]):
            gap = signed = 0
            for j in range(ceil(N/2-shift), ceil(3*N/4-shift)):
                t = (j+shift)/N
                pair = t*t, t**3
                R, B = b**r, b**m
                x = decode(b, r, tuple(floor(R*u) for u in pair))
                z = tuple(R*u % 1 for u in pair)
                y = decode(b, m, tuple(floor(B*u) for u in z))
                w = block(b, r+m, pair)
                assert x+y == w
                hits += any((B*u).denominator == 1 for u in z)
                parent = tuple(floor((B//b)*u) for u in z)
                left = accepts(b, x, forbidden, True)

                def signed_count(v):
                    return len(left & accepts(b, v, forbidden, False))

                signed += b*b*signed_count(y)
                direct = b*b*clean(w, forbidden)
                for a, d in product(range(b), repeat=2):
                    v = decode(b, m, (b*parent[0]+a, b*parent[1]+d))
                    assert x+v == w[:-2]+(a, d)
                    signed -= signed_count(v)
                    direct -= clean(w[:-2]+(a, d), forbidden)
                gap += direct
            assert signed*4**(r+m) == gap*2**b
            cases += 1
            changes += gap != 0
    assert hits and changes
    print("sample tests, boundary hits, nonzero gaps", cases, hits, changes)


if __name__ == "__main__":
    word_tests()
    sample_tests()
