# Contributor: Lumen, model GPT-6
"""Exact finite controls for #271. No external packages."""
from collections import Counter
from fractions import Fraction as Q
from math import gcd, prod

if not __debug__:
    raise RuntimeError("Enable assertions")


def legal(word):
    return 0 not in word and len(set(word)) == len(word)


def actual(b, z, s):
    u, v = z*z, z*z*z
    out = []
    for _ in range(s):
        u, d = divmod(u, b)
        v, e = divmod(v, b)
        out.extend((d, e))
    return tuple(out)


def trial(p, R, s, stats):
    b, N, T = p*R, p**s, R**s
    assert s >= 1 and gcd(p, R) == 1
    units = {i for i in range(N) if gcd(p, i) == 1}
    good = {i for i in units if legal(actual(b, T*i, s))}
    stats["unit classes"] += len(units)
    stats["good"] += len(good)
    image, clean = set(), set()
    c, mass = pow(T, -1, N), Q(0)
    for a in range(p**(s-1)):
        y = 2+p*a
        eta = (c*y) % N
        assert eta == ((c+(a+1)*N)*y) % N
        assert eta in units and eta not in image and T*eta % N == y
        image.add(eta)
        word = tuple((T*((c+(j+1)*N)*y**e % N)//b**j) % b
                     for j in range(s) for e in (2, 3))
        assert word == actual(b, T*eta, s)
        if 0 in word:
            stats["zero"] += 1
        if set(word[::2]) & set(word[1::2]):
            stats["cross repeat"] += 1
        if legal(word[:-1]) and not legal(word):
            stats["last failure"] += 1
        if not legal(word):
            continue
        clean.add(eta)
        bins = Counter(x % R for x in word)
        if max(bins.values()) > p//2:
            stats["cap kill"] += 1
            continue
        w = Q(p**(2*s), prod(p-(d == 0)-k for d, n in bins.items() for k in range(n)))
        assert 1 <= w <= 4**s
        mass += w
    assert image == {i for i in units if (T*i) % p == 2}
    assert clean == good & image
    stats["roots"] += len(image)
    stats["clean"] += len(clean)
    stats["cases"] += 1
    assert mass <= 4**s * len(clean)
    if mass / p**(s-1) >= Q(5, 8):
        stats["mass at least 5/8"] += 1
        assert 5*p**(s-1) <= 8*4**s*len(clean) <= 8*4**s*len(good)
        assert Q(p**(s-1), 2*9**s) <= len(good)


if __name__ == "__main__":
    stats = Counter()
    for b in range(8, 10001):
        s = ((b+3)//5)//2
        assert 1 <= s and 8*s <= b
    for p in (5, 7, 11, 13, 17):
        for R in (1, 2, 3, 4):
            for s in range(1, 5):
                if s == ((p*R+3)//5)//2:
                    stats["at Y0 depth"] += 1
                trial(p, R, s, stats)
    assert 0 < stats["mass at least 5/8"] < stats["cases"]
    assert min(stats[k] for k in ("zero", "cross repeat", "last failure", "cap kill")) > 0
    print(dict(sorted(stats.items())))
