"""Contributor: Lumen, model GPT-6. Finite checks of the offset-word identities."""
from collections import Counter
from fractions import Fraction as F
from itertools import product
from math import gcd, prod


def digits(w, b, m):
    return tuple(w // b**j % b for j in range(m))


def power(y, k, p, R, d):
    # y denotes the chosen p-adic representative of the root itself.
    return R**d * (y**k * pow(R, -d, p**d) % p**d)


def tree():
    nodes = lines = 0
    for p, R, i, m in [(5, 2, 5, 2), (7, 3, 4, 2), (11, 4, 4, 2),
                        (5, 6, 6, 3), (7, 10, 5, 2)]:
        b = p*R
        for y in range(2, p**i, p):
            eta = y * pow(R, -i, p**i) % p**i
            x, z = y % p**(i-m), y // p**(i-m)
            for k in (2, 3):
                v = power(y, k, p, R, i)
                assert v == pow(R**i * eta, k, b**i)
                assert v % b**(i-1) == power(y, k, p, R, i-1)
                c = power(x, k, p, R, i) // b**(i-m)
                shift = R**m * pow(R, -i, p**m) * k * x**(k-1) * z
                assert v // b**(i-m) == (c+shift) % b**m
                lines += 1
            nodes += 1
    print("tree nodes, lines", nodes, lines)


def roots():
    tested = 0
    for p, k in [(5, 2), (7, 2), (11, 1)]:
        P = p**k
        for u, v in product(range(P), repeat=2):
            if u % p == v % p == 0:
                continue
            assert sum(a % p != 0 and (a*(2*u+3*v*a)) % P == 0
                       for a in range(P)) <= 1
            tested += 1
    # At p=3, u=0,v=1 the same primitive assertion would fail.
    assert sum((3*a*a) % 3 == 0 for a in (1, 2)) == 2
    print("primitive pairs", tested)


def weight(word, p, R):
    if 0 in word or len(set(word)) != len(word):
        return F(0)
    counts = Counter(a % R for a in word)
    if max(counts.values(), default=0) > p//2:
        return F(0)
    return prod((F(p, p-(c == 0)-j)
                 for c, k in counts.items() for j in range(k)), start=F(1))


def projected():
    checks = killed = 0
    for p, R, i, l in [(5, 3, 3, 1), (7, 4, 3, 2), (5, 4, 4, 2),
                        (7, 2, 3, 1), (7, 5, 4, 1)]:
        b, j = p*R, i-l
        for y in range(2, p**j, p):
            old = sum((digits(power(y, k, p, R, j), b, j) for k in (2, 3)), ())
            w = weight(old, p, R)
            if not w:
                continue
            classes = [power(y, k, p, R, i) // b**j % R**l for k in (2, 3)]
            pools = [[digits(c + t*R**l, b, l) for t in range(p**l)] for c in classes]
            direct = F(0)
            mass = F(0)
            for u, v in product(*pools):
                direct += weight(old+u+v, p, R) / (w * p**(2*l))
                used = set(old) | {0}
                prob = F(1)
                for pair in zip(u, v):
                    for a in pair:
                        if a in used:
                            prob = F(0)
                            break
                        n = sum(x % R == a % R for x in used)
                        if n - (a % R == 0) >= p//2:
                            prob = F(0)
                            break
                        prob /= p-n
                        used.add(a)
                    if not prob:
                        break
                mass += prob
            assert direct == mass <= 1
            checks += 1
            killed += mass < 1
    assert 0 < killed < checks
    print("projected parents, losing mass", checks, killed)


def patterns():
    checks = 0
    for p, R, n in [(5, 3, 4), (7, 4, 3), (5, 6, 3)]:
        b = p*R
        for C in range(R**(n+1)):
            # Tables for the n letters just before the last.
            full = [C % R**n + t*R**n for t in range(p**n)]
            hist = Counter()
            for w in full:
                assert (C-w) % R**n == 0
                c = ((C-w)//R**n * pow(p, -n, R)) % R
                assert (w + b**n*c - C) % R**(n+1) == 0
                hist[c] += 1
            for c in range(R):
                A = (C-b**n*c) % R**(n+1)
                assert hist[c] == len(range(A, b**n, R**(n+1)))
                assert abs(hist[c]*R-p**n) < R
                checks += 1
    # Picking an offset does change the law before the block is long.
    assert len(range(35, 5*6, 6**2)) == 0  # p=5, R=6, n=1, C=35 and c=0
    print("next-offset counts", checks)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("enable assertions")
    tree()
    roots()
    projected()
    patterns()
