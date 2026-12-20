"""Contributor: Lumen, model GPT-6. Finite exact model diagnostics."""
from fractions import Fraction as F
from itertools import product
from math import factorial, prod
from collections import Counter


def require(test, name):
    if not test:
        raise ArithmeticError(name)


def occupied(m, n):
    """Integer counts by number occupied, via the add-one recurrence."""
    row = Counter({0: 1})
    for _ in range(n):
        nxt = Counter()
        for a, mass in row.items():
            nxt[a] += mass*a
            nxt[a+1] += mass*(m-a)
        row = +nxt
    return {k: F(v, m**n) for k, v in row.items()}


def model(sizes):
    parts = [tuple(range(sum(sizes[:i]), sum(sizes[:i+1]))) for i in range(len(sizes))]
    b = sum(sizes)
    # Two edge records with nonuniform, correlated prior. Retain exact weights.
    prior = {(0, 0): F(1, 2), (0, 1): F(1, 3), (1, 1): F(1, 6)}
    labels = [i for i, p in enumerate(parts) for _ in p]
    N = b-2
    z = F(0)
    direct, mixture = Counter(), Counter()
    rows = hits = 0
    for y, weight in prior.items():
        n = [size-y.count(i) for i, size in enumerate(sizes)]
        B = F(factorial(N), prod(factorial(u) for u in n))
        B *= prod(F(sizes[i], b)**u for i, u in enumerate(n))
        z += weight*B
        # Direct enumeration on the full alphabet also checks B_y.
        passed = Counter()
        for w in product(range(b), repeat=N):
            if all(sum(labels[a] == i for a in w) == u for i, u in enumerate(n)):
                passed[len(set(w))] += 1
        require(F(sum(passed.values()), b**N) == B, "completion mass")
        for a, cnt in passed.items():
            direct[a] += weight*F(cnt, b**N)
        law = {0: F(1)}
        for m, u in zip(sizes, n):
            nxt = Counter()
            for a, x in law.items():
                for j, q in occupied(m, u).items():
                    nxt[a+j] += x*q
            law = nxt
        for a, q in law.items():
            mixture[a] += weight*B*q
        for seq in product(range(len(parts)), repeat=N):
            if any(seq.count(i) != u for i, u in enumerate(n)):
                continue
            # Central positions are the first N-2. Check the new-label mean.
            inc, num = 0, 0
            for w in product(*(parts[i] for i in seq)):
                inc += len(set(w)) - len(set(w[:-2]))
                num += 1
            mean = sum(m*(1-F(1, m))**seq[:-2].count(i) *
                       (1-(1-F(1, m))**seq[-2:].count(i)) for i, m in enumerate(sizes))
            require(F(inc, num) == mean, "increment")
            rows += 1
            for a, c in product(range(b), repeat=2):
                # Shared list with position-dependent deletions and repetitions.
                S = {a, c}
                probs = [F(len(set(parts[i]) & (S if j%2 else {a})), sizes[i])
                         for j, i in enumerate(seq)]
                require(sum(probs) <= len(S), "shared list")
                coef = [F(1)]
                for q in probs:
                    coef = [u+q*v for u, v in zip(coef+[0], [0]+coef)]
                require(all(v*factorial(j) <= len(S)**j for j, v in enumerate(coef)),
                        "factorial bound")
                avoid = prod(1-q for q in probs)
                partial = F(0)
                for j, val in enumerate(coef):
                    partial += (-1)**j * val
                    require((-1)**j*(partial-avoid) >= 0, "bracket")
                require(partial == avoid, "avoidance")
                hits += 1
    require(z > 0 and sum(direct.values()) == z, "conditioning")
    require(direct == mixture, "conditioned occupancy law")
    return rows, hits


if __name__ == "__main__":
    results = [model(m) for m in ((2, 2), (2, 3), (3, 3), (2, 2, 2), (3, 2, 2))]
    print(len(results), "conditional laws,", sum(x for x, _ in results),
          "increment means,", sum(y for _, y in results), "avoidance checks passed")
