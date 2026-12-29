# Contributor: Lumen, model GPT-6
"""Check the lower-root measure and formal exponential coefficients by two routes."""
from collections import Counter
from fractions import Fraction as F
from functools import cache
from math import perm, prod

if not __debug__:
    raise RuntimeError("Run with assertions enabled")

p, R, n, s = 11, 2, 2, 8
b = p*R


def split_path(y, r, m, multiple):
    depth = r+m
    c = pow(R**depth, -1, p**depth) + multiple*p**depth
    def digits(e):
        rep = R**depth * (c*y**e % p**depth)
        low, high = rep % b**r, rep // b**r
        return [low//b**q % b for q in range(r)] + [high//b**q % b for q in range(m)]
    return tuple(z for pair in zip(digits(2), digits(3)) for z in pair)


def direct(y, j):
    # Solve for the multiple of p^j instead of the multiple of R^j.
    def word(e):
        a = y**e % p**j
        return a+p**j*((-a * pow(p**j, -1, R**j)) % R**j)
    return tuple(word(e)//b**q % b for q in range(j) for e in (2, 3))


def serial(path):
    left = set(range(1, b))
    w = F(1)
    for z in path:
        if z not in left:
            return F(0)
        count = sum(y % R == z % R for y in left)
        if p - int(z % R == 0) - count >= p//2:
            return F(0)
        w *= F(p, count)
        left.remove(z)
    return w


def grouped(path):
    if 0 in path or len(path) != len(set(path)):
        return F(0)
    counts = Counter(y % R for y in path)
    if any(q > p//2 for q in counts.values()):
        return F(0)
    return prod((F(p**q, perm(p-(c == 0), q)) for c, q in counts.items()), start=F(1))


@cache
def errors(d):
    lam = lambda j: 1-F(2*j, b)
    j = len(d)//2
    H = []
    for c in range(R):
        for t in range(s+1):
            l = min(j, t)
            H.append(F(sum(z != 0 and z not in d[:2*l] for z in range(c, b, R)), p)-lam(l))
    for m in (R**n, R**(n+1)):
        for c in range(m):
            raw = range(c, b*b, m)
            good = sum(x % b != x//b and x % b not in (0, *d) and
                       x//b not in (0, *d) for x in raw)
            H.append(F(good, len(raw))-lam(j)**n)
    return tuple(H)


def test(j):
    slots = R*(s+1)+R**n+R**(n+1)
    count = p**max(0, j-1)
    a0 = 2
    i = j+n
    by_root = Counter()
    rows = []
    dead = 0
    for a in range(count):
        y = a0+p*a
        d = direct(y, j)
        w = grouped(d)
        assert w == serial(d)
        dead += not w
        # All legal long splits, then short and original splits.
        for depth, minimum in ((i+1, n+1), (i, n), (j, 0)):
            for m in range(minimum, depth+1):
                path = split_path(y, depth-m, m, m+1)
                assert path[:2*j] == d
        if w:
            values = errors(d)
            assert len(values) == slots
            D = max(map(abs, values))
            hist = Counter(values)
            hist.update(-x for x in values)
            hist[0] += 2*b**40
            assert sum(hist.values()) == 2*(slots+b**40)
            for v, multiplicity in hist.items():
                by_root[v] += w*multiplicity*(1+D)/count
        # Read the same depth through the long word across a different split.
        e = split_path(y, j//2, i+1-j//2, 0)[:2*j]
        rows.append((serial(e), errors(e)))

    by_slot = Counter()
    for sign in [1, -1]:
        for slot in range(slots+1):
            multiplicity = b**40 if slot == slots else 1
            for w, values in rows:
                D = max(max(values), -min(values))
                v = 0 if slot == slots else sign*values[slot]
                by_slot[v] += w*multiplicity*(1+D)/count
    # Each key v stands for exp(v) at unit temperature.
    assert +by_root == +by_slot
    assert all(by_root[-v] == weight for v, weight in by_root.items())
    print("j", j, "roots", count, "positive", count-dead, "zero", dead,
          "distinct exponents", len(+by_root))
    return dead


if __name__ == "__main__":
    killed = [test(j) for j in range(5)]
    assert killed[0] == 0 and any(killed)
    assert any(0 < k < p**(j-1) for j, k in enumerate(killed))
