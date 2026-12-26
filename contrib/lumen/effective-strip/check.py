"""Contributor: Lumen, model GPT-6. Exact checks for issue 179."""
from collections import Counter, defaultdict
from fractions import Fraction as F
from itertools import combinations
from math import gcd, lcm
from random import Random


counts = Counter()
rng = Random(179)


def budget():
    # Work in exponents, never build b0 or K.
    H, U = 48000, 2**40
    assert 17 * 96000 <= 2**32 and H * 40 <= 2**32
    assert 96032 + 3 == 96035
    for s in range(2, 8):
        assert 11 + F(9, 4) * H < (s+1) * H  # Q D < bB
        t = 18 + H * (2 - F(3, 2*(s+1)))
        assert 5 + 1 + max(s*H, H+2*t-s*H) <= 42 + s*H
        assert 42 < H//4
        assert 5 + H*(F(5,6) - F(s,2) + F(1,36)) < -100
    for exponent in (-F(H,12), 27+H*(F(49,108)-F(1,2)),
                     7+H*(F(49,36)-F(3,2))/3, -F(H,72)):
        assert exponent < -501
    assert U > 160*H
    for start, amax in [(0, H-7), (24, H+5)]:
        for j in range(start, H+1):
            assert 4*H - 3*amax + 3*j - 9 > 2*j+2
            assert 2*amax - 2*H - j + 11 <= -3
            counts["scale checks"] += 1
    for l, r, length, i, err in [(3,447,H//4,3,4100),
                                 (3,447,H//4,2,4100),
                                 (1,1780,H*9//10,1,3600)]:
        p = l*(l+1)//2
        assert length-r >= 2 and p*(r+1) + 1 + l*length <= H-1
        assert p*(r+1) + l*r + 2 <= err
        assert 2*(l+1)**2 * 2**l * 8**p < U
        assert (l+1)*2**(l+1) * 8**l < U
        assert 2**(i+1) < U
    assert 4100 + 2*(2*H//3 + 900) < H*3//2
    assert 4501 + H//10 < H//3 - 6


def cover(length, a, h, c, den, err):
    # f = (az² + hz + c)/den, epsilon = err/den, R² = 2err/a
    assert 2*err < den and 24**2 * 2*err**3 <= den**2*a
    J = (length*err+den-1)//den
    cells = defaultdict(list)
    hits, flat = [], set()
    for z in range(length):
        value = a*z*z+h*z+c
        m = (value+den//2)//den
        if abs(value-den*m) < err:
            hits.append(z)
            cells[z*err//den].append((z,m))
            counts["points at cuts"] += z > 0 and z*err % den == 0
    for points in cells.values():
        middle = []
        for (x,r), (y,s), (z,t) in zip(points,points[1:],points[2:]):
            if (s-r)*(z-y) == (t-s)*(y-x):
                middle.append(y)
        # Greedy minimum cover by closed intervals of length R.
        first, number = None, 0
        for y in middle:
            if first is None or (y-first)**2*a > 2*err:
                first = y
                number += 1
        assert number <= 12
        flat.update(middle)
    counts["flat middles"] += len(flat)
    counts["nonflat or endpoint"] += len(hits)-len(flat)
    # Check the localized estimate with the same global collection.
    for p in [1, 3, 12]:
        ends = sorted(rng.randrange(length+1) for _ in range(2*p))
        intervals = list(zip(ends[::2],ends[1::2]))
        V = sum(y-x for x,y in intervals)
        out = sum(z not in flat and any(x <= z < y for x,y in intervals) for z in hits)
        left = (out-2*p-2*J)*den - 8*V*err
        assert left**3 <= (2*V)**3*a*den**2
        counts["union checks"] += 1


def pairs(b, s):
    B = b**s
    words = [[(x*B+y)**3//(b*B*B) % B for x in range(B,b*B)]
             for y in range(B)]
    for y,z in combinations(range(B),2):
        top = max(Counter(zip(words[y],words[z])).values())
        G = gcd(b*B, 3*(z-y))
        M = G//gcd(G,3)
        A, Q = 3*(z-y)//G, b*B//G
        D = B//gcd(B,A*(y+z))
        T = lcm(B//gcd(y,B), B//gcd(z,B))
        assert (6*A*D*(Q//gcd(Q,b))) % T == 0
        assert gcd(Q,b)**(s+1) >= Q
        assert (z-y) % M == 0
        assert top**3 * 8 <= 1000**3*b*B**3
        counts["pair tests"] += 1
        counts["M not dividing B"] += B % M != 0
        counts["dropping D fails"] += T > 1 and (6*A*Q//gcd(Q,b)) % T != 0
        counts["multiple grid targets possible"] += 2*Q*D >= B


if __name__ == "__main__":
    budget()
    for N in (128, 257, 512, 1024, 2048):
        for err in (1, 4, 9, 16, 64):
            for C in (1, 2, 3):
                for a in (1, 2, 8, 64, 512):
                    den = N*err//C
                    if 24**2*2*err**3 > den**2*a:
                        continue
                    for h,c in [(0,0),(-a*N, a*(N//2)**2),
                                (rng.randrange(den),rng.randrange(den))]:
                        cover(N,a,h,c,den,err)
    for s, cap in [(1, 45), (2, 12), (3, 5), (4, 3), (5, 2), (6, 2), (7, 2)]:
        for b in range(2,cap+1):
            pairs(b,s)
    assert all(counts.values())
    for name in sorted(counts):
        print(name, counts[name])
