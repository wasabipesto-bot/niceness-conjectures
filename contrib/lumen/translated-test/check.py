# Contributor: Lumen, model GPT-6
"""Checks of the floor, high-mode range and finite spectral split."""
from cmath import exp
from fractions import Fraction as Q
from itertools import product
from math import ceil, floor, tau

tol = 2e-9


def record():
    # c*i = 12500 + 1/2. With b = 10^6, all needed powers are integral.
    b, i, d = 10**6, 100000, 100000
    c, gamma = Q(25001, 200000), Q(1, 1000)
    assert 100*gamma < min(c, 1-4*c) and ceil(100/gamma) <= i <= d <= b//10
    m, g = floor(c*i), b**int(gamma*i)
    assert gamma*i == 100 and m == 12500
    r, cutoff, radius = b**(i-m), b**m*g, 10**(2*m)
    assert radius**3 == b**m
    assert 6*(1-c+6*gamma)*d == 528597
    n0 = b**88100
    for offset in (-1, 0, 1):
        n = n0+offset
        assert 10**528597 <= n
        assert g**5*r <= n and 16*cutoff <= n
        h = n//(g*r)
        assert h == b**500 - int(offset < 0)
        assert g**3 <= h and g*h*r <= n <= 2*g*h*r
        assert 2*g**7 <= radius < cutoff
        for k in (radius+1, cutoff):
            assert g**6*n <= h*r*k
            assert 16*h*r*k <= n*n
    print("record: three exact floor cases, six endpoint modes")


def floors():
    count = 0
    for g in (Q(16), Q(33, 2), Q(100)):
        for p in (ceil(g**4)+1, ceil(2*g**4)):
            for e in (Q(-1, 997), Q(0), Q(1, 997)):
                beta = 1/(g*(p+e))
                h = floor(1/(g*beta))
                assert g**5*beta <= 1 and h == p-int(e < 0)
                assert g**3 <= h and g*h*beta <= 1 <= 2*g*h*beta
                k = ceil(2*g**7)
                assert g**6 <= h*beta*k
                count += 1
    print(f"{count} rational floor tests")


def wave(x):
    return exp(1j*tau*float(x % 1))


def avg(seq):
    terms = list(seq)
    return sum(terms)/len(terms)


def split(n, xi, beta, h, a):
    # Independent spatial average on a grid exact for the squared polynomial.
    d, low = 2, 1
    assert all(max(abs(u), abs(v)) <= d for u, v in a)
    assert sum(abs(c)**2 for c in a.values()) <= 1
    q = 2*d+1
    times = [(j+xi)/n for j in range(ceil(n/2-xi), ceil(3*n/4-xi))]
    assert all(Q(1, 2) <= t < Q(3, 4) for t in times)

    def direct(t, x, y):
        return avg(sum(c*wave(u*(x+j*beta*2*t)+v*(y+j*beta*3*t*t))
                       for (u, v), c in a.items()) for j in range(h))

    def response(u, v):
        return avg(abs(avg(wave(j*beta*(2*u*t+3*v*t*t))
                           for j in range(h)))**2 for t in times)

    grid = avg(abs(direct(t, Q(x, q), Q(y, q)))**2
               for t in times for x, y in product(range(q), repeat=2))
    rho = {k: response(*k) for k in a}
    spectral = sum(abs(c)**2*rho[k] for k, c in a.items())
    small = sum(abs(c)**2 for k, c in a.items() if max(map(abs, k)) <= low)
    high = max(rho[k] for k in a if max(map(abs, k)) > low)
    assert abs(spectral-grid) < tol and spectral <= small+high+tol
    return abs(spectral-grid), spectral-high


if __name__ == "__main__":
    record()
    floors()
    trials = [split(n, xi, beta, h, a)
              for n, xi in [(Q(32), Q(-2)), (Q(119, 3), Q(-1, 7)), (Q(35), Q(2, 3))]
              for h, beta in [(1, Q(1, 9)), (3, Q(1, 5)), (5, Q(1, 7))]
              for a in [{(0, 0): .9j, (-2, 1): .2+.2j},
                        {(1, -1): .2-.3j, (2, -2): .3j, (-2, 0): -.5}]]
    err, gaps = zip(*trials)
    assert max(gaps) > .1
    print(f"{len(trials)} spectral cases, maximum discrepancy {max(err):.3g}")
    print(f"omitting low energy fails by up to {max(gaps):.6f}")
