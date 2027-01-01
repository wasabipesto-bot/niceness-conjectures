# Contributor: Lumen, model GPT-6
"""Compare shifted sampling with the exact row test, using no floating point."""
from collections import Counter
from fractions import Fraction as F
from math import ceil


def digits(b, n):
    out = []
    while n:
        n, r = divmod(n, b)
        out.append(r)
    return out[::-1]


def floor_letters(b, t, s, k):
    u = t**k
    return [int(u*b**(j+1))-b*int(u*b**j) for j in range(s)]


def low(b, n, s):
    return {n//b**j % b for j in range(s)}


def case(p, q, stats):
    b = p*q
    s = b//10
    assert s*10 == b and s > 0
    B, P, M = b**s, p**s, p**(2*s)
    D = (b-1)*M
    N = F(B, D)
    direct = {}
    for x in range(B):
        if B <= 2*x and 200*x < 199*B:
            word = []
            for k in [2, 3]:
                block = digits(b, (x*B)**k)
                assert len(block) == 2*s*k
                word += block[:s]
            direct[x] = word
    # All residue pairs, including the nonzero translates.
    for h in range(P):
        by_r = {r: [] for r in range(b-1)}
        for x in direct:
            if x % M == P*h:
                by_r[x % (b-1)].append(x)
        sampled = {}
        for r in by_r:
            a = P*h + M*((r-P*h)*pow(M, -1, b-1) % (b-1))
            assert 0 <= a < D and a % M == P*h and a % (b-1) == r
            xi = F(a, D)
            first, stop = ceil(N/2-xi), ceil(199*N/200-xi)
            assert F(first-1+xi)/N < F(1, 2) <= F(first+xi)/N
            assert F(stop-1+xi)/N < F(199, 200) <= F(stop+xi)/N
            stats["left_equal"] += F(first+xi)/N == F(1, 2)
            stats["right_equal"] += F(stop+xi)/N == F(199, 200)
            points = {}
            for j in range(first, stop):
                t = (j+xi)/N
                x = a+j*D
                assert j >= 0 and x == B*t
                blocks = [floor_letters(b, t, s, k) for k in [2, 3]]
                assert blocks[0]+blocks[1] == direct[x]
                # Reverse the pairs but keep square then cube within each pair.
                written = [v for pair in zip(blocks[0][::-1], blocks[1][::-1]) for v in pair]
                assert sorted(direct[x]) == sorted(written)
                stats["bad_order"] += blocks[0][::-1]+blocks[1][::-1] != direct[x]
                stats["zero"] += 0 in written
                stats["repeat"] += len(set(written)) < 2*s
                points[x] = written
            assert list(points) == by_r[r]
            stats["samples"] += len(points)
            stats["shifts"] += bool(h and points)
            stats["bad_residue"] += by_r[(r+1) % (b-1)] != list(points)
            sampled[r] = points
        for eta in range(P):
            y = q**s*eta
            r = -y % (b-1)
            E = low(b, y**2, s) | low(b, y**3, s)
            W = low(b, y**3//B**2 + q**s*3*eta**2*h, s)
            Z = set(range(b))-(E | W)
            assert len(Z) >= 7*s
            wanted = [x for x in by_r[r] if len(set(direct[x])) == 2*s
                      and not (set(direct[x]) & E or set(direct[x]) & W)]
            found = [x for x, w in sampled[r].items() if len(set(w)) == 2*s and set(w) <= Z]
            assert found == wanted
            stats["mask_tests"] += 1
            stats["overlap"] += bool(E & W and by_r[r])
            stats["success"] += len(found)
            stats["shift_success"] += len(found) if h else 0


if __name__ == "__main__":
    counts = Counter()
    for p, q in [(2, 5), (5, 2), (2, 10), (5, 4), (2, 15), (3, 10)]:
        case(p, q, counts)
    assert min(counts.values()) > 0
    print(dict(counts))
