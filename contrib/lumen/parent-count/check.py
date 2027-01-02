"""Contributor: Lumen, model GPT-6. Exact finite controls for both projections."""
from fractions import Fraction as F
from itertools import product
from math import ceil, floor


def row_checks():
    total = overlap = 0
    for B in range(10, 60):
        o = (B+7)//8
        assert [i for i in range(B+1) if B <= 8*i and i+1 <= B] == list(range(o, B))
        n = B-o
        pairs = [(p, B-1-(p-o)) for p in range(o, B)]
        sets = [set(), {0}, {n-1}, {0, n-1}, set(range(0, n, 2)), set(range(n))]
        for E, G in product(sets, repeat=2):
            lost = sum(p-o in E or q-o in G for p, q in pairs)
            overlap += lost < len(E)+len(G)
            assert lost <= len(E)+len(G)
            total += 1
    assert overlap
    # One bad label can cost two parents if injectivity is discarded.
    for pairs in [[(2, 3), (2, 4)], [(3, 2), (4, 2)]]:
        assert sum(2 in pair for pair in pairs) > len({2})
    for b in range(2, 101):
        assert b*3+(b-1) < b*4+0
        assert b*3+b == b*4+0
    print(f"{total} row tests, {overlap} with overlap, 99 radix controls")


def slow(m, p, f):
    # For a fast origin p, take only spans of width .76 fitting a slow unit.
    def value(x):
        return m**f * F(x, m)**(5-f)

    lo, hi = 0, m
    v = value(p)
    while lo+1 < hi:
        q = (lo+hi)//2
        if q**f <= v:
            lo = q
        else:
            hi = q
    if value(p+F(19, 25)) <= (lo+1)**f:
        return lo
    return None


def sample(f):
    families = hits = 0
    cut = F(2, 3)
    L, R = ((F(1, 2), cut-F(1, 1000)) if f == 2
            else (cut+F(1, 1000), F(199, 200)))
    for b in (53, 64, 101, 132, 237, 253):
        seen = set()
        kids = []
        for P in range(ceil(b*L**f), floor(b*R**f)):
            Q = slow(b, P, f)
            if Q is None or Q*8 < b or Q == P:
                continue
            assert Q not in seen
            seen.add(Q)
            families += 1
            last = -1
            for i in range(floor(b*F(19, 25))):
                k = b*P+i
                h = slow(b*b, k, f)
                if h is None:
                    continue
                s = h-b*Q
                assert last < s < b
                last = s
                if len({P, Q, i, s}) == 4:
                    kids.append((k, h))
        for a in (0, 1):
            assert len({z[a] for z in kids}) == len(kids)
        hits += len(kids)
    assert families and hits
    print(f"fast t^{f}, {families} parents, {hits} sampled children")


if __name__ == "__main__":
    row_checks()
    sample(2)
    sample(3)
