"""Contributor: Lumen, model GPT-6. Exact finite diagnostics for #173."""
from collections import Counter, defaultdict
from itertools import combinations
from math import gcd, lcm

counts = Counter()


def omega(b):
    return sum(b % p == 0 and all(p % i for i in range(2, p))
               for p in range(2, b + 1))


def reduced(y, B):
    g = gcd(y, B)
    return y // g, B // g


def window(b, B, y, x):
    return ((x*B + y)**3 // (b*B**2)) % B


def profiles(b, s):
    B, w = b**s, omega(b)
    for y in range(B):
        u, t = reduced(y, B)
        outside = b
        while gcd(outside, t) > 1:
            outside //= gcd(outside, t)
        N = b*t*t
        targets, classes = Counter(), defaultdict(set)
        for x in range(N):
            cube = (t*x + u)**3
            j = t*t*x**3 + 3*t*u*x*x + 3*u*u*x
            assert cube == u**3 + t*j
            d = gcd(outside, cube)
            targets[d, j % N] += 1
            digit = window(b, B, y, x)
            assert digit == window(b, B, y, x + N)
            classes[d, digit].add(j % N)
            counts["normalized classes"] += 1
            counts["zero cubes"] += cube % (b*t**3) == 0
        for (d, j), number in targets.items():
            assert number**3 <= 3**(3*w)*d**2
        for (d, digit), js in classes.items():
            assert len(js) <= (N + B*d - 1) // (B*d)
            assert len({j % d for j in js}) == 1
            counts["unique regime"] += B*d > N
            counts["boundary"] += B*d == N
        # Representatives over the actual half-open prefix range.
        for r in range(N):
            number = (b*B-1-r)//N - (B-1-r)//N
            assert 0 <= number*t*t <= t*t+B
            counts["empty classes"] += number == 0


def two_targets_and_difference(b, s):
    B, w = b**s, omega(b)
    for y, z in combinations(range(B), 2):
        T = lcm(reduced(y, B)[1], reduced(z, B)[1])
        U, V = y*T//B, z*T//B
        mod = b*T**3
        hist = Counter((pow(T*x+U, 3, mod), pow(T*x+V, 3, mod))
                       for x in range(b*T*T))
        most = max(hist.values())
        assert most <= 3**w*(V-U)**2
        assert most**3 <= 3**(3*w)*b*b
        A, Q = reduced(3*(z-y), b*B)
        K, D = reduced(A*(z+y), B)
        assert (6*A*D*(Q//gcd(Q,b))) % T == 0
        hist = Counter((A*D*x*x + K*x) % (Q*D) for x in range(Q*D))
        assert max(hist.values())**2 <= 4**w*Q
        counts["column pairs"] += 1


def rotations(b):
    for y in range(b):
        u, t = reduced(y, b)
        nonzero = Counter()
        for r in range(b):
            for j in range(1, b):
                k = (r + j) % (b-j)
                x = r + b*k
                actual = (t*(x+b*j)+u)**3 - (t*x+u)**3
                z = (3*j*u*(2*r*t+u)) % (t*t)
                assert (actual-b*t*z) % (b*t**3) == 0
                assert (z == 0) == (3*j % (t*t) == 0)
                if z*2 > t*t:
                    z -= t*t
                if 0 < abs(z)*b < t*t:
                    nonzero[z] += 1
                    assert z % gcd(j,t) == 0
                if k and window(b,b,y,x) == window(b,b,y,x+b*j):
                    assert abs(z)*b < t*t
                    counts["bin collisions"] += 1
                counts["rotations"] += 1
        for z, number in nonzero.items():
            assert number*t*t <= 18*gcd(z,t)*b*b


def rounding(b):
    for u in range(1, b*b + 1):
        t = b // gcd(b, u)
        D = b // gcd(b, u**3)
        assert t**3 <= b*b*D
        for delta in (1, 2, b//2, b-1, t, t*t):
            a = 3*D*delta
            r = a*u*u % (b*b)
            err = min(r, b*b-r)
            if err*t*t < b*b:
                assert err == 0 and a % (t*t) == 0
            counts["strict cutoff equality"] += err*t*t == b*b
            counts["rounding"] += 1



def selector(b, s, cols):
    B = b**s
    offsets = [3*(y-min(cols)) for y in cols]
    G = gcd(b*B, *offsets)
    q, M = b*B//G, G//gcd(G, 3)
    primes = [p for p in range(2, b+1) if q % p == 0 and
              all(p % i for i in range(2, p))]
    us = sorted({a//G for a in offsets})
    chosen = sorted({next(u for u in us if u % p) for p in primes})
    assigned = {p: max(i for i,u in enumerate(chosen) if u % p)
                for p in primes}
    total = 0
    for i, u in enumerate(chosen):
        c = next(c for c in range(1, 4**omega(b)+1)
                 if all((total+c*u) % p for p in primes if assigned[p] == i))
        total += c*u
    assert gcd(total*G, b*B) == G
    assert all((y-min(cols)) % M == 0 for y in cols)
    counts["selectors"] += 1
    counts["M not dividing B"] += B % M != 0
    counts["saturated primes"] += gcd(b, q) != b


if __name__ == "__main__":
    for b in (6, 10, 12, 18, 30, 36, 60, 210):
        for y in range(1, b*b):
            selector(b, 2, [0,y])
        for y,z in combinations(range(1, min(b*b, 80)), 2):
            selector(b, 2, [0,y,z])
    for b in range(2, 17):
        profiles(b, 1)
        two_targets_and_difference(b, 1)
    for b in range(2, 9):
        profiles(b, 2)
        two_targets_and_difference(b, 2)
    profiles(3, 3)
    for b in [18, 24, 25, 27, 30, 32, 36]:
        profiles(b, 1)
    for b in range(2, 46):
        rotations(b)
    for b in range(2, 101):
        rounding(b)
    assert all(counts.values())
    for name in sorted(counts):
        print(name, counts[name])
