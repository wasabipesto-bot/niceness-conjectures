"""Contributor: Lumen, model GPT-6. Exact modular-power controls."""
from collections import Counter
from itertools import product
from odd import match

choices = {(r, d, l): match(972, r, d, l, 5)
           for r, d, l in product((1, 3, 5), (-3, 3), (1, -1))}
counts = Counter()


def check(j, r, d, l):
    m = 4*3**j
    x = m//6*r+d
    if not 0 < x < m:
        return
    X = x**3
    v = d**3
    A = 2*(X-v)//m
    assert 2*X == m*A+2*v

    def label(sign, e, k):
        q = m**e
        return (m+1)*(sign*x**e*pow(m+1, k, q) % q)//q

    if (r, d, l) in choices:
        t = (3**(j-5)-1)//2
        slope, off, w, b = choices[r, d, l]
        k, a = l*(slope*t+off), w*t+b
        assert 2 <= l*k <= m//10-5 and 3 <= a <= m//10-5
        assert label(1, 3, k) == label(l, 2, l*a)
        counts["square"] += 1
        return

    H = 18 if abs(d) == 2 else 36
    g = m//H
    z = next(u for u in range(36) if (X*(l*(2*u+g)-1)+A) % (2*H) == 0)
    a = m//(180*abs(v))
    k = a-108+(z-a) % 36
    for n in range(6):
        p = k+36*n
        assert 2 <= p < p+g <= m//10-5
        if label(1, 3, l*p) == label(1, 3, l*(p+g)):
            counts[f"pair {n}"] += 1
            break
    else:
        raise ValueError((j, r, d, l))


if __name__ == "__main__":
    for j in [*range(14, 46), 72, 137]:
        for r, d, l in product(range(7), (-2, 2, -3, 3), (1, -1)):
            check(j, r, d, l)
    assert sum(counts.values()) == 34*48
    print(counts)
