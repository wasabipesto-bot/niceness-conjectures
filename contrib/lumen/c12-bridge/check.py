"""Deterministic exact regression checks for the new arguments in PROOF.md."""
from collections import Counter
from itertools import product
from math import gcd
from random import Random


def signed(n, m):
    return (n + m//2) % m - m//2


def congruences():
    rng = Random(2300)
    total = nonunit = exceptional = 0
    for m in range(2, 151):
        for x in range(m+1):
            assert gcd(x*x, m)**3 % gcd(x**3, m)**2 == 0
        for a in range(m+1):
            for c in range(m+1):
                q, r = rng.randint(1, m), rng.randint(1, m)
                U = signed(q*a**3, m) or m
                V = signed(q*c**3, m) or -m
                if 27*U == 8*V:
                    exceptional += 1
                    a, c, U, V = c, a, V, U
                z = 27*U - 8*V
                assert z and z % gcd(3*a-2*c, m) == 0
                X = c*c*(3*a-2*c)
                assert gcd(X, m) <= gcd(c*c, m)*abs(z)
                K = signed(r*X, m)
                C = q*K + 2*r*V
                D = 9*q*r*r*V
                assert (C*c - 3*r*V*a) % m == 0
                assert (D*a**3 - 9*r*r*V*U) % m == 0
                assert (D*a*a*c - C*C) % m == 0
                assert (D*a*c*c - 3*r*V*C) % m == 0
                assert (D*c**3 - 9*r*r*V*V) % m == 0
                nonunit += gcd(D, m) > 1
                total += 1
    assert nonunit and exceptional
    print("congruences", total, "nonunit multipliers", nonunit, "exchanges", exceptional)


def junctions():
    total = short = 0
    for u, v in product(range(1, 17), repeat=2):
        L, w = u+v, min(u, v)
        # Expand with a symbolic coefficient vector ordered by degree in c.
        # Keep potential exponents even when individual terms cancel.
        terms = [(L, 0, 1), (v, 1, 1), (v, 0, -1), (0, 1, -1)]
        Z = {}
        for factors in product(terms, repeat=3):
            j, k, s = zip(*factors)
            coeffs = Z.setdefault(sum(j), [0]*4)
            coeffs[sum(k)] += s[0]*s[1]*s[2]
        exps = sorted(Z)
        assert exps[:3] == [0, v, v+w]
        assert exps[-3:] == [2*L+v-w, 2*L+v, 3*L]
        lengths, X = [], []
        for low, high in zip(exps, exps[1:]):
            lengths.append(high-low)
            row = [sum(Z[j][k] for j in Z if j > low) for k in range(4)]
            assert sum(map(abs, row)) <= 64
            X.append(row)
        assert X[0] == [0, 0, 0, 1] and X[-1] == [1, 0, 0, 0]
        assert X[1] == [0, 0, 3, -2] and X[-2] == [-2, 3, 0, 0]
        if 3*w < L:
            group = lambda j: j//L if v == w else -(-j//L)
            inter = [group(lo) != group(hi) for lo, hi in zip(exps, exps[1:])]
            assert sum(k for k, keep in zip(lengths, inter) if not keep) <= 12*w
            target = X[-1] if v == w else X[0]
            assert [row for row, keep in zip(X, inter) if keep] == [
                target, [-2*d for d in target], target]
            short += 1
        total += 1
    print("junction pairs", total, "including separated groups", short)


def spacing():
    total = 0
    for q in range(1, 301):
        for h in (-13, 1, q//2+1):
            prev = None
            for j in range(-2*q, 2*q+1):
                d = q//gcd(h+j, q)
                if d**8 >= q**3:
                    continue
                if prev is not None:
                    i, e = prev
                    assert (j-i)*d*e >= q and (j-i)*d*e % q == 0
                    total += 1
                prev = j, d
    print("spacings across periods", total)


def cancellation():
    total = 0
    for m in range(2, 151):
        for r in range(2, m+1):
            if m % r:
                continue
            p = 1-r
            for x in range(m):
                if gcd(x*x, m) >= r:
                    continue
                # Residues run over a translate of a nontrivial subgroup,
                # each equally often. Hence the complex exponential sum is zero.
                for step in (x*x, -x*x):
                    counts = Counter(p*((17+i*step) % m) % r for i in range(r))
                    g = gcd(step, r)
                    assert len(counts) == r//g > 1
                    assert all(k % g == 17*p % g and f == g for k, f in counts.items())
                    total += 1
    print("anchor periods", total)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Assertions must be enabled.")
    congruences()
    junctions()
    spacing()
    cancellation()
