"""Contributor: Lumen, model GPT-6. Exact finite controls for #253."""
from collections import Counter
from fractions import Fraction as F
from itertools import combinations, permutations
from math import comb, factorial, perm


def placements(b, d, a):
    # Suppress orders inside Z and T, of multiplicity z! l! in every case.
    z, m, p = 3*b//4, b//5, 5
    l, Q = b-z-d, b//p
    k = l-m+a
    digits = set(range(b))
    E = set(range(1, m+1))  # a fixed list, with one letter in each bin
    C = digits-E
    schedules = list(map(frozenset, combinations(E, a)))
    seen = Counter()
    total = 0
    for markers in permutations(range(b), d):
        V = frozenset(markers[:a])
        for letters in combinations(digits-set(markers), l):
            T = set(letters)
            for slots in schedules:
                total += 1
                if slots == V and E-slots <= T:
                    seen[slots, frozenset(T-E)] += 1
    hits = sum(seen.values())
    assert total == perm(b, d)*comb(b-d, l)*comb(m, a)
    assert F(hits, total) == F(factorial(a)*perm(l, m-a), perm(b, m))
    if k < 0:
        assert hits == 0
        print((b, d, a), "trials", total, "impossible match")
        return
    assert len(seen) == comb(m, a)*comb(b-m, k)
    assert set(seen.values()) == {factorial(a)*perm(b-m-k, d-a)}
    # Fix each schedule before testing either exposure law, including
    # complement samples and the bin containing zero.
    for slots in schedules:
        samples = [W for V, W in seen if V == slots]
        assert all(len(W) == k and W <= C for W in samples)
        for Wlist in (samples, [C-W for W in samples]):
            size = len(Wlist[0])
            for i in range(Q):
                B = C.intersection(range(i, b, Q))
                hist = Counter(len(B & W) for W in Wlist)
                for j in range(len(B)+1):
                    want = 0 if size < j else comb(len(B), j)*comb(len(C-B), size-j)
                    assert hist[j] == want
                for j in range(len(B)):
                    for subset in combinations(B, j):
                        D = set(subset)
                        left = [W for W in Wlist if D <= W]
                        for x in C-D:
                            n = sum(x in W for W in left)
                            assert (len(C)-j)*n == len(left)*max(0, size-j)
    print((b, d, a), "trials", total, "matches", hits, "distinct pairs", len(seen))


def falling_moments():
    # At large p, compare the exact two falling-factorial moment ratios
    # to the geometric estimate using the extreme allowed densities.
    p, Q = 10**6, 10
    t, N, B = p//1000, 8*p, 802*p//1000
    ratio = F(199, 200)**t
    for r, count in [(64, 56*p//1000), (950, 768*p//1000)]:
        k = r*N//1000
        bound = F(perm(B, t)*perm(k, t), perm(count, t)*perm(N, t))
        assert bound < ratio
    assert 2*Q*ratio < F(14, 100)
    print("moment ratios passed, union bound below 0.14")


def shared():
    # Three nonuniform rows. The prefix is less likely on successful shifts.
    p, L, d = 5, 2, 3
    weights = [F(1, 2), F(1, 3), F(1, 6)]
    total = product = 0
    for i, w in enumerate(weights):
        H = range(p**d)
        good = {h for h in H if (h-7*i) % (p**d) < L**d+i}
        prefix = [F(1, 7) if h in good else F(5, 7) for h in H]
        total += w*sum(prefix[h] for h in good)/len(H)
        product += w*sum(prefix)/len(H)*F(len(good), len(H))
    assert sum(weights) == 1 and F(L, p)**d*F(1, 7) <= total < product
    print("joint lower bound", F(L, p)**d/7, "actual", total, "row products", product)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Assertions required")
    for b in (10, 20):
        for d in range(1+b//10):
            for a in range(d+1):
                placements(b, d, a)
    falling_moments()
    shared()
