# Contributor: Lumen, model GPT-6
"""Integer and rational diagnostics for issue 171. No numerical oracle."""
from collections import Counter, defaultdict
from fractions import Fraction as F
from itertools import combinations
from math import gcd, prod


def factors(q):
    p = 2
    while p * p <= q:
        if q % p == 0:
            e = 0
            while q % p == 0:
                q //= p
                e += 1
            yield p, e
        p += 1
    if q > 1:
        yield q, 1


def valuation(u, p):
    assert u
    v = 0
    while u % p == 0:
        v += 1
        u //= p
    return v


def det(x, y, z):
    a, c = y-x, z-y
    return a*c*(a+c)//gcd(a, c)


def cover(X, q):
    # X has at least two elements, sorted and distinct.
    width, classes = 1, 1
    for p, e in factors(q):
        v, i = min((valuation(x-X[0], p), i) for i, x in enumerate(X) if i)
        if 2*v >= e:
            L = p**((e+1)//2)
            reps = {X[0] % L}
        else:
            L = p**(e-v)
            reps = {X[0] % L, X[i] % L}
        assert all(x % L in reps for x in X)
        width *= L
        classes *= len(reps)
    assert q*(classes**2) <= 4*width**2
    assert classes <= 2**len(list(factors(q)))
    assert len(X)*width <= classes*(width + X[-1]-X[0])


def classes():
    # Every subset of up to 5 points containing zero, small diameters.
    tested = 0
    for n in range(3, 6):
        for X in combinations(range(25), n):
            if X[0] != 0:
                continue
            g = gcd(*(det(*v) for v in combinations(X, 3)))
            for q in range(1, 81):
                if g % q == 0:
                    cover(X, q)
                    tested += 1
    # At q = 2*3, x²-x vanishes on four residues, requiring a
    # constant larger than one in the coefficient of interval length.
    X = [x for x in range(600) if (x*x-x) % 6 == 0]
    assert (len(X)-4)**2 * 6 > 600**2
    cover(X, 6)
    # Without dividing the triple product by the gcd, this progression
    # would pass at p³, though the proposed p² cover misses a point.
    X = [0, 5, 10]
    assert 5*5*10 % 125 == 0 and det(*X) % 125 != 0
    assert len({x % 25 for x in X}) == 3
    print("normalized triple covers", tested)


def approx(a, c, b):
    seen = {}
    for i in range(b+1):
        z, r = divmod(i*a, c)
        key = b*r//c
        if key in seen:
            l, v = seen[key]
            k, j = i-l, z-v
            assert 0 < k <= b and 0 <= j <= b and b*abs(k*a-j*c) < c
            return k, j
        seen[key] = i, z
    raise AssertionError("missing collision")


def collisions():
    counts = Counter()
    for b in (2, 3, 6, 30, 210, 330, 2310):
        for c in range(1, 150):
            for a in range(1, c+1):
                k, j = approx(a, c, b)
                counts["exact" if k*a == j*c else "nonzero"] += 1
        t = b**12
        for a, c in [(t, t), (t, t+1), (1, t), (2*t, 3*t), (2*t, 3*t-1)]:
            k, j = approx(a, c, b)
            if c == t+1:
                assert abs(k*a-j*c) == 1
            if a == 1:
                assert j == 0
    print("gap collisions", dict(counts))


def packet_test():
    # Rational near-integer samples for long collinear runs. Use cells
    # of width 1/eps. R is an exact integer, 24 eps R <= 1.
    totals = Counter()
    for R in (4, 16, 64, 128):
        T = 24*R
        for k in (1, 2, 3, 7):
            for offset in (0, T-1, T+1):
                for shift in (0, 3, -3):
                    den = T*R*R*k*4
                    cells = defaultdict(list)
                    for x in range(8*T):
                        a = 8*k*(x-offset)**2 + x*(den//k) + shift*R*R*k
                        y = (a+den//2)//den
                        if abs(a-y*den)*T < den:
                            cells[x//T].append((x, y))
                    for points in cells.values():
                        lines = defaultdict(set)
                        for (x, u), (y, v), (z, w) in zip(points, points[1:], points[2:]):
                            if (v-u)*(z-y) != (w-v)*(y-x):
                                continue
                            h = F(v-u, y-x)
                            lines[h].add(u-h*x)
                            totals["flat"] += 1
                        assert len(lines) <= 6
                        for slope, levels in lines.items():
                            assert len(levels) == 1
                            level, = levels
                            col = [x for x, y in points if y-slope*x == level]
                            assert all(min(x-col[0], col[-1]-x) < R for x in col)
                        totals["cells"] += 1
    assert totals["flat"] > 0
    print("quadratic packets", dict(totals))


def exact_windows():
    # Capped gcd, normalized prefix triple and open arc on direct floors.
    count = 0
    for b, s in [(2, 5), (3, 3), (4, 2), (5, 2), (6, 2), (10, 2), (12, 2), (30, 1)]:
        B = b**s
        den = b*B*B
        rows = [[(x*B+y)**3//den % B for y in range(B)] for x in range(B, b*B)]
        for y, z in combinations(range(B), 2):
            groups = defaultdict(list)
            for x, row in enumerate(rows, B):
                groups[row[y], row[z]].append(x)
            for X in groups.values():
                if len(X) < 3:
                    continue
                for i, j, k in zip(X, X[1:], X[2:]):
                    P = (k-i)//gcd(j-i, k-j)
                    v = 3*det(i, j, k)*(z-y) % (b*B)
                    assert min(v, b*B-v) < 2*P*b
                    count += 1
    assert count > 0 and gcd(6*36, 3*32) == 24
    # Strict inequality matters at a grid step.
    assert F(1, 8)*2 == F(1, 4)
    assert sum(F(-1, 8) < F(2*i+1, 8) < F(1, 8) for i in range(-4, 4)) == 0
    print("direct floor triple tests", count)


def constants():
    primorial = 1
    for j, p in enumerate((2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37), 1):
        primorial *= p
        b = max(210, primorial)
        assert F(3, 2)**(6*max(0, j-2)) <= b
        assert (2*2**j)**3 <= b*b
        assert (3**j)**3 <= 33**3*b
    assert (32*2)**2 < 75**2
    assert 6*F(1, 2)*F(3, 2)*F(1, 8) == F(9, 16)
    assert 48**2 < 200*210
    assert 4*24 < 210**2
    assert 6400**6 <= 32**6*210**7
    assert 4536**9 <= 22**9*210**11
    assert 36*64 < 210**3
    assert 2*192 < 8**3
    print("constant controls passed")


if __name__ == "__main__":
    constants()
    classes()
    collisions()
    packet_test()
    exact_windows()
