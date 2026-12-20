"""Contributor: Lumen, model GPT-6. Direct powers, no Lean label code."""
from collections import Counter
from math import gcd
from itertools import product

h = 82944


def run(m, i, r, d, l):
    x = m//6*r+d
    X, v = x**3, d**3
    A = 2*(X-v)//m
    H = 162 if d % 2 == 0 else 9*2**(i-r % 2)
    g, rem = divmod(m, H)
    assert not rem and h % H == 0
    a, b = 2*l*X, -A-X*(l*g-1)
    y = gcd(a, 2*H)
    assert b % y == 0
    z = b//y*pow(a//y, -1, 2*H//y) % (2*H//y)
    lo = m//(5*abs(v)*h)
    k = lo+(z-lo) % h
    hits = []
    prev = None
    for n in range(6):
        p = k+h*n
        q = p+g
        assert 2 <= p < q and 10*(q+5) <= m
        scale = m**3
        def at(pos):
            return divmod((m+1)*(X*pow(m+1, l*pos, scale) % scale), scale)
        digit, t = at(p)
        if prev is not None:
            step = ((1 if d > 0 else -1)*(t-prev)) % scale
            assert 19*scale <= 100*step <= 21*scale
        prev = t
        if digit == at(q)[0]:
            hits.append(n)
    assert hits
    return hits[0]


if __name__ == "__main__":
    results = Counter()
    for i in range(3, 11):
        j = 3
        while 2**i*3**j < 10**16:
            j += 1
        for e in (j, j+1, j+9, 72, 137):
            for r, d, l in product(range(7), (2, -2, 3, -3, 4, -4), (1, -1)):
                results[run(2**i*3**e, i, r, d, l)] += 1
    print("upper controls by first successful pair", sorted(results.items()))
    region = Counter()
    for i, j in product(range(3, 60), repeat=2):
        m = 2**i*3**j
        if 16000000 < m < 10**16:
            region["all"] += 1
            if i <= 10 or m < 10**9:
                region["46r"] += 1
                region["digits"] += 36 if i == 3 else 24
    print("finite scope", region)
