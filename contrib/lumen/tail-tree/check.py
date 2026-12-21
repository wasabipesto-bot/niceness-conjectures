"""Contributor: Lumen, model GPT-6. Independent-of-recurrence controls."""
from collections import Counter
from math import prod
from fractions import Fraction as F
from random import Random


def factors(b):
    ans = {}
    for p in range(2, b+1):
        while b % p == 0:
            ans[p] = ans.get(p, 0) + 1
            b //= p
    return ans


def valuation(n, p, limit):
    v = 0
    while v < limit and n % p == 0:
        n //= p
        v += 1
    return v


def parameters(b, k, fac, n):
    v = {p: valuation(n, p, e*k) for p, e in fac.items()}
    D = prod(p**(v[p]+(p == 2)) for p in fac)
    start = max((2*v[p]+2*(p == 2))//e+1 for p, e in fac.items())
    return D, start


def tails(b, n, k, skip=0):
    return tuple(z//b**i % b for z, length in [(n*n, k), (n**3, k-skip)]
                 for i in range(length))


def groups():
    checks = Counter()
    rng = Random(156)
    for b in range(2, 101):
        fac = factors(b)
        for i in range(1, 8):
            # Both exact classes at small i and rare high valuations.
            for _ in range(24):
                n = rng.randrange(b**(i+1))
                p = rng.choice(list(fac))
                if rng.randrange(2):
                    n -= n % p**rng.randrange(1, i+1)
                D, start = parameters(b, i+1, fac, n)
                if start > i:
                    continue
                J = b**i // D
                r = n % J
                skip = int(b % 2 == 0 and n % 2 == 1)
                seen = set()
                for t in range(b):
                    x = r+J*t
                    assert x*x % b**i == n*n % b**i
                    assert x**3 % b**(i-skip) == n**3 % b**(i-skip)
                    seen.add(x*x//b**i % b)
                assert len(seen) == b
                checks['groups'] += 1
                checks['even base odd n'] += skip
                checks['nontrivial D'] += (D > 1)
    print(checks)


def direct():
    checks = Counter()
    for b in range(2, 41):
        fac = factors(b)
        prev = None
        for k in range(1, 4+int(b <= 16)):
            total = 0
            counts, children = Counter(), Counter()
            for n in range(b**k):
                checks['words'] += 1
                word = tails(b, n, k)
                if len(set(word)) < 2*k:
                    continue
                total += 1
                children[n % b**(k-1)] += 1
                if len(fac) == 1:
                    p, e = next(iter(fac.items()))
                    counts[valuation(n, p, e)] += 1
            if (b, k) == (10, 3):
                assert children[82] == 8
            if (b, k) == (16, 2):
                assert children[6] == 16
            if (b, k) == (32, 3):
                assert total == 16811
            if len(fac) == 1:
                p, e = next(iter(fac.items()))
                if k == 1:
                    assert total == b-p**(e//2)-1
                else:
                    for v, z in counts.items():
                        assert z <= prev[v]*(b-2*(k-1))
                prev = counts
                checks['prime power levels'] += 1
            if 2*k > b:
                assert total == 0
                continue
            # Exact valuation mixture via its empirical multiplicities.
            # Every residue is counted before filtering.
            hist = Counter()
            for n in range(b**k):
                _, start = parameters(b, k, fac, n)
                hist[min(start, k), int(b % 2 == 0 and n % 2 == 1)] += 1
            bound = sum(mult * prod(F(b-2*i+skip, b) for i in range(t, k))
                        for (t, skip), mult in hist.items())
            assert total <= bound
            checks['mixtures'] += 1
    print(checks)


def first():
    for m in range(3, 16):
        b = 2**m
        v = (m-1)//2
        a = m-2*v
        # Each odd class mod 2^(m+a) occurs equally often among n/2^v.
        entries = Counter()
        for u in range(1, 2**(m+a), 2):
            sq0, sq1, cb0, _ = tails(b, (2**v)*u, 2)
            assert sq0 == 4**v
            assert cb0 == (2**(m-1) if m == 4 else 0)
            entries[sq1] += 1
        assert entries == Counter({i: 4 for i in range(0, b, 2**(3-a))})
    print('first transitions m=3..15')


if __name__ == "__main__":
    groups()
    direct()
    first()
