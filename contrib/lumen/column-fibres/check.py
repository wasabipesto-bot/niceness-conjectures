# Contributor: Lumen, model GPT-6
"""Integer controls for issue 165. No floating point window comparisons."""
from collections import Counter, defaultdict
from itertools import combinations
from math import gcd, prod


def support(b):
    return [p for p in range(2, b + 1)
            if b % p == 0 and all(p % d for d in range(2, p))]


def strip(b, p):
    while b % p == 0:
        b //= p
    return b


def selector(b, B, Y):
    diffs = [3 * (y-Y[0]) for y in Y[1:]]
    G = gcd(b*B, *diffs)
    q = b*B//G
    coeff = [strip(b, p) for p in support(b) if q % p == 0]
    total = sum(strip(b, p) * next(d for d in diffs if d//G % p)
                for p in support(b) if q % p == 0)
    assert sum(coeff) <= b*b
    assert gcd(total, b*B) == G
    M = G//gcd(3, G)
    assert all((y-Y[0]) % M == 0 for y in Y)
    return G, M


def window(b, B, x, y):
    return (x*B+y)**3 // (b*B*B) % B


def rows(b, B, Y):
    X = defaultdict(list)
    for x in range(B, b*B):
        X[tuple(window(b, B, x, y) for y in Y)].append(x)
    return X


def adversarial():
    # M17 section 4. Gcd equality for single pairs fails in actual rectangles.
    for b, s, Y in [(30, 1, [2, 11, 27]), (30, 2, [4, 548, 629])]:
        B = b**s
        X = rows(b, B, Y)
        G, M = selector(b, B, Y)
        pair = min(gcd(3*(z-y), b*B) for y, z in combinations(Y, 2))
        assert pair > G and M == 1 and max(map(len, X.values())) >= 2
        print("actual", b, s, Y, "max m", max(map(len, X.values())),
              "min pair G", pair, "joint G", G)
    # Perfect matchings modulo three prime powers.
    for k in range(1, 4):
        B = 30**k
        bits = [(0, 0, 0), (0, 1, 1), (1, 0, 1), (1, 1, 0)]
        Y = sorted(next(y for y in range(B)
                        if tuple(y % (p**k) for p in (2, 3, 5)) == v)
                   for v in bits)
        assert selector(30, B, Y) == (3, 1)
        assert all(gcd(z-y, B) >= 2**k for y, z in combinations(Y, 2))
    # In M17's corrected example a column gap smaller than B can hit the cap.
    assert selector(6, 36, [0, 32]) == (24, 8)
    assert gcd(3*32, 216) != 96


def rotations():
    tested = repeated = 0
    for b, s in [(b, 1) for b in range(2, 14)] + [(b, 2) for b in range(2, 9)]:
        B = b**s
        for y, z in combinations(range(B), 2):
            G, _ = selector(b, B, [y, z])
            q, a = b*B//G, 3*(z-y)//G
            D = B//gcd(B, a*(z+y))
            T = B//gcd(B, y, z)
            assert (6*q*a*D) % T == 0
            for X in rows(b, B, [y, z]).values():
                tested += 1
                if len(X) < 2:
                    continue
                repeated += 1
                K = defaultdict(set)
                for x in X:
                    K[x % q].add((x//q) % D)
                    if b*T**3 <= B:
                        for v in (y, z):
                            A = v*T//B
                            assert ((T*x+A)**3-(T*X[0]+A)**3) % (b*T**3) == 0
                assert max(map(len, K.values())) <= 2
                assert len(X)*D <= 3*(q*D+b*B)
    print("two-column classes", tested, "with repeats", repeated)


def local_cubes():
    count = 0
    for p in (2, 3, 5, 7, 13):
        for E in range(1, 14):
            N = p**E
            if N > 20000:
                break
            roots = Counter(pow(z, 3, N) for z in range(N))
            assert roots[0] == p**(2*E//3)
            for u, c in roots.items():
                if u:
                    assert c**3 <= 27*(u//strip(u, p))**2
            for r in range((E+2)//3+1):
                d = p**r
                pairs = Counter((pow(z, 3, N), pow(z+d, 3, N)) for z in range(N))
                assert max(pairs.values()) <= 3*d*d
                count += 1
    assert sum(pow(z, 3, 27) == 1 for z in range(27)) == 3
    print("prime-power pair tests", count)


def simultaneous():
    tested = 0
    for b in (2, 3, 4, 6, 7, 10, 12, 15, 21, 30, 42):
        P = support(b)
        for T in range(2, 17):
            if not set(support(T)) <= set(P):
                continue
            for d in range(1, T):
                for A in {0, T-1-d}:
                    counts = Counter((pow(T*x+A, 3, b*T**3), pow(T*x+A+d, 3, b*T**3))
                                     for x in range(b*T*T))
                    part = prod(d//strip(d, p) for p in P)
                    assert max(counts.values()) <= 3**len(P)*part**2
                    tested += 1
    print("full periods of simultaneous cubes", tested)


def scales():
    tested = 0
    for b in range(2, 3001):
        w = len(support(b))
        f, g = 3**max(w-2, 0), 2**max(w-2, 0)
        assert f**3 <= b*g**3 and (2*3**w*g)**3 <= (48*f)**3*b
        for S in (1, 2, 4, 8, 16, 32):
            A = 32//S
            s = 8
            while b**(3*s) < S**36*b**19:
                s += 1
            B = b**s
            if B < 171*b or (b*B)**3*g**6 < (16*f*S*S)**6*b**8:
                assert ((b-1)*B*g)**3 <= (1000*A*f)**3*b
            assert 27*B**3*A**12 >= (4*1024**2)**3*b**5
            tested += 1
    print("threshold checks", tested)


if __name__ == "__main__":
    adversarial()
    rotations()
    local_cubes()
    simultaneous()
    scales()
