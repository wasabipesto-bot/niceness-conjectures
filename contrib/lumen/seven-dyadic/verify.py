"""Contributor: Lumen, model GPT-6. Reconstruct the list and replay by modular powers."""
import sys
from collections import Counter
from math import gcd

counts = Counter()


def candidates(i):
    m = 7 << i
    out = set()

    def add(h, q, T):
        c = (49 if h == 7 else 1)*q
        f = gcd(c, 1 << i)
        P = (1 << i)//f
        assert f < (1 << i)
        inv = pow(c//f, -1, P)
        exponent = pow(3, -1, P//2)
        # y = r+jP in (0,m/h). Check the residual congruence modulo seven.
        for t in range(-T, T+1):
            if t % f or (t//f) % 2 == 0 or t % gcd(7, c):
                continue
            r = pow(t//f*inv, exponent, P)
            for y in range(r, m//h, P):
                if (h == 7 or y % 7) and (c*y**3-t) % 7 == 0:
                    assert (c*y**3-t) % m == 0 and y % 2
                    out.add(h*y)
    for h in (1, 2, 7):
        K = 56 if h == 2 else 7
        for q in {j//gcd(j, 1 if h == 7 else 7) for j in range(1, 2*K)}:
            add(h, q, 46 if h == 7 else 164)
    if i <= 23:
        add(7, 2, 1086500)
    return out


def cube(m, x, k):
    return (m+1)*(x**3*pow(m+1, k, m**3) % m**3)//m**3


def square(m, x, side, p):
    return (m+1)*(side*x*x*pow(m+1, side*p-1, m*m) % (m*m))//(m*m)


def four(m, x, side, E):
    # q = 1 and D = 7, either type of centre. Return unsigned indices
    # with the second negated to denote a cube.
    t = (x**3 + m//2) % m-m//2
    H = (x**3-t)//m
    assert abs(t) == 8 and H % 4 == 0
    for half in (0, 1):
        slope = t if half else 2*t
        rhs = -H if half else t-2*H
        if rhs % slope:
            continue
        P = m//(7*abs(slope))
        z = (rhs//slope) % P
        for c in range(z-8*P, z+8*P, P):
            s = 2*c+half
            for j in ((1, 3) if half else (2, 4)):
                k, l = (s-7*j)//2, (s+7*j)//2
                if 2 <= min(k*side, l*side) and max(k*side, l*side) <= E-5:
                    if cube(m, x, k) == cube(m, x, l):
                        return side*k, -side*l
    raise AssertionError((m, x, side))


def seven(m, x, side, E):
    s = x*x % m
    assert gcd(s, m) == 7
    # Half-integral centre, D=q=1.
    t = (x**3+7*m//2) % (7*m)-7*m//2
    if abs(t) == 49:
        A = (x**3-t)//(7*m)
        P = m//7
        c = side*((-side*A*pow(t//7, -1, P)) % P)
        for j in (1, 7):
            k, l = c+(1-j)//2, c+(1+j)//2
            if 2 <= min(k*side, l*side) and max(k*side, l*side) <= E-5:
                if cube(m, x, k) == cube(m, x, l):
                    return side*k, -side*l
    inv = pow(s//7, -1, m//7)
    cut = s if side < 0 else m-s
    offset = side*(x*x//m-s)-(side < 0)
    for r in range(5000):
        k = 2+r*(E-8)//5000
        digit = cube(m, x, side*k)
        z = (digit-(digit > cut)-offset) % m
        if z % 7:
            continue
        p = z//7*inv % (m//7)
        if 2 <= p <= E-3 and square(m, x, side, p) == digit:
            return k, p
    return None


def replay(m, x, side, E, u, w):
    def label(j):
        assert (2 <= j <= E-5 if side == 1 else 1 <= j <= E)
        return cube(m, x, side*j)
    if w < 0:
        assert u != -w and label(u) == label(-w)
        counts['cube repeats'] += 1
    else:
        assert 2 <= w <= E-3 and label(u) == square(m, x, side, w)
        counts['square-cube'] += 1


def verify(i):
    m = 7 << i
    E, L = (9*m+99)//100, (92*m+999)//1000
    assert 2*L-2 < (m+5)//5
    expected = candidates(i)
    j, count = map(int, next(sys.stdin).split())
    assert j == i and count == len(expected), (j, i, count, len(expected))
    counts['digits'] += count
    longer = []
    for _ in range(count):
        x, k, p, j, v = map(int, next(sys.stdin).split())
        expected.remove(x)
        for side, u, w in ((1, k, p), (-1, j, v)):
            bound = E
            if u == w == 0:
                if gcd(x*x, m) == 4:
                    u, w = four(m, x, side, E)
                    counts['extra four'] += 1
                else:
                    found = seven(m, x, side, E)
                    if not found:
                        bound = L
                        longer.append((x, side))
                        found = seven(m, x, side, L)
                    assert found, (m, x, side)
                    u, w = found
                    counts['extra seven'] += 1
            replay(m, x, side, bound, u, w)
    assert not expected
    assert longer == ([(122067316497, -1)] if i == 36 else [])
    counts['using 9.2 percent'] += len(longer)
    print(i, count, longer, flush=True)


if __name__ == '__main__':
    assert __debug__
    for exponent in range(22, 44):
        verify(exponent)
    assert not sys.stdin.read()
    print(dict(counts))
