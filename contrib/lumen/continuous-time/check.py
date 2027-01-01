# Contributor: Lumen, model GPT-6
"""Exact count tests and independent small numerical diagnostics for #327."""
from cmath import exp
from fractions import Fraction as Q
from math import ceil, pi, sin, tau

half, end = Q(1, 2), Q(3, 4)


def counts(n, shift, m):
    n = Q(n)
    w = Q(1, 4*m)
    whole = [j for j in range(-6, ceil(n) + 7) if half <= (j + shift)/n < end]
    assert whole == list(range(ceil(n*half - shift), ceil(n*end - shift)))
    cs = [0]*m
    for j in whole:
        t = (j + shift)/n
        s = (t-half)//w
        assert 0 <= s < m and abs(t - half - (s+Q(1, 2))*w) <= w/2
        cs[s] += 1
    for s, c in enumerate(cs):
        left = n*(half + s*w) - shift
        assert c == ceil(left+n*w) - ceil(left)
    return cs


uneven = total = 0
for m in range(1, 11):
    w = Q(1, 4*m)
    for i in range(12):
        n = 8*m + Q(5*i, 3)
        for shift in (0, Q(1, 3), Q(-7, 4), Q(13, 5), n*half % 1, n*end % 1):
            cs = counts(n, shift, m)
            total += 1
            uneven += len(set(cs)) > 1
            delta = [Q(c, sum(cs)) - 4*w for c in cs]
            assert sum(delta) == 0 and max(map(abs, delta)) <= 16/n
            assert sum(map(abs, delta)) <= 4/(n*w)
            # Pick the signs maximizing the error over real tests bounded by four.
            assert sum(d * (4 if d >= 0 else -4) for d in delta) <= 16/(n*w)
assert counts(24, 0, 3) == [2, 2, 2]
assert counts(28, 0, 3) == [3, 2, 2]
assert 3*Q(1, 7) != Q(1, 3)
print(total, "exact grids,", uneven, "unequal count vectors")


def energy(t, h, beta, k):
    u, v = k
    return abs(sum(exp(1j*tau*j*beta*(2*u*t+3*v*t*t)) for j in range(h))/h)**2


def quad(f, m):
    return sum(f(0.5+(j+0.5)/(4*m)) for j in range(m))/m


# H = 2 and k = (1,0) gives (1+cos(4 pi beta t))/2.
for beta in (-1.25, 0.5, 1.75):
    def one(t):
        return energy(t, 2, beta, (1, 0))
    x = 4*pi*beta
    exact = 0.5 + 2*(sin(0.75*x)-sin(0.5*x))/x
    assert abs(quad(one, 4096) - exact) < 4e-8
    assert abs(quad(one, 16) - exact) <= abs(x)/(16*16)
assert quad(lambda t: energy(t, 1, -1, (2, 1)), 19) == 1
assert quad(lambda t: energy(t, 5, 0, (-1, 2)), 10) == 1
assert abs(quad(lambda t: 1, 8)/4 - 1) > 0.5

# Directly translate F on a 5 by 5 spatial grid, then integrate in time.
terms = {(0, 0): 0.5j, (-2, 1): 0.3-0.1j, (1, 0): -0.4, (1, -1): 0.2j}
h, beta = 3, -0.375


def direct(t):
    def at(x, y):
        return sum(a*exp(1j*tau*(u*x+v*y)) for (u, v), a in terms.items())
    return sum(abs(sum(at(x/5+2*j*beta*t, y/5+3*j*beta*t*t)
                       for j in range(h))/h)**2 for x in range(5) for y in range(5))/25


def diag(t):
    return sum(abs(a)**2 * energy(t, h, beta, k) for k, a in terms.items())


spectrum = sum(abs(a)**2 * quad(lambda t: energy(t, h, beta, k), 256)
               for k, a in terms.items())
assert abs(quad(direct, 256) - spectrum) < 1e-12
assert abs(quad(diag, 8192) - spectrum) < 2e-6
vs = [diag(0.5+(j+0.5)/12) for j in range(3)]
assert abs(sum(c*v for c, v in zip(counts(28, 0, 3), vs))/7 - sum(vs)/3) > 1e-5
print("constant, axis, mixed, wrong normalization and wrong weight controls passed")
