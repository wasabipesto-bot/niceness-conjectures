"""Contributor: Lumen, model GPT-6. Direct-power controls for the accepted keys."""
from collections import Counter
from math import gcd
from random import Random
from sys import argv

M = 16_000_000
rng = Random(723)
stats = Counter()
with open(argv[1]) as src:
    passed = {tuple(map(int, line.split())) for line in src}


def check(Z, h, a, N, eps, k):
    x, m, D = Z+a*N, h*N, Z**2
    X = x**3
    R = pow(x*x, -1, m)
    u, rem = divmod(D*R-1, N)
    assert not rem
    c = (x*x-D)//N
    e = (X-Z**3)//N
    psi = (e-3*D*a)//N
    assert (c+u*x*x) % (D*h) == 0

    def f(k, i):
        C = k*(k-1)//2
        P = h*e*k+psi-eps*c*h
        V = h*h*e*C+h*psi*k+a**3+eps*c*h*h
        j = X*C+P//(h*h)+i
        Y = V-eps*(c*h*h+a*a*h)+u*j*h*h
        # Check the actual cube before either independent rounding.
        raw = X*pow(m+1, k, m**3) % m**3
        assert (raw-eps*x*x*m-j*m*m-(P%h**2-i*h*h)*N**2
                -(Z**3*k-eps*D)*m-3*D*a*N-Z**3) % m**3 == 0
        return P, V, Y, j, raw

    G = h*(h-1)//2
    A = a*a*(x+2*Z)+G*e
    B = -a*a*(2*x+Z)*pow(x*x, -1, h)+G*a
    p, v, y, *_ = f(k, 0)
    P, V, Y, *_ = f(k+h, 0)
    assert P-p == e*h*h
    assert (V-v-h*h*A) % h**3 == 0
    assert (Y-y-D*h*h*B) % (D*h**3) == 0
    stats["steps"] += 1

    g = gcd(e,h)
    s = 1 if Z > 0 else -1
    if (h, abs(Z), s*A % h, s*B % h, g) not in passed or not M <= m < 10**9:
        return
    for start in range(2, h//g+2):
        frac = (h*e*eps*start+psi-eps*c*h) % (h*h)
        i = int(2*frac > h*h)
        if 2*abs(frac-i*h*h) <= g*h:
            break
    else:
        raise AssertionError("carry")
    p, v, y, *_ = f(eps*start, i)
    for n in range(160):
        k = eps*(start+n*h)
        P, V, Y, j, raw = f(k, i)
        assert (P-p) % h**2 == 0
        assert (V-v-eps*n*h*h*A) % h**3 == 0
        assert (Y-y-eps*n*D*h*h*B) % (D*h**3) == 0
        addr = R*j % m
        if not 7 <= addr or 10*(addr+7) > m:
            continue
        # Test (1) directly, including the chosen lift, then both digits.
        z = (raw+eps*x*x*m*m) % m**3
        t = X*(k*(k-1)//2*m*m+k*m+1)-eps*x*x*m-j*m*m
        if (m+1)*min(z,m**3-z) <= m**3 or not 0 < z+m*t < m**3:
            continue
        square = eps*x*x*pow(m+1, eps*addr, m*m) % (m*m)
        assert (m+1)*raw//m**3 == (m+1)*square//(m*m)
        stats["matches"] += 1
        stats["shared divisor"] += gcd(N, h) > 1
        stats["nonzero shift"] += (u*a**3*(N//(D*h*h))) % h != 0
        stats["i=1"] += i
        return
    raise AssertionError((Z,h,a,N,eps))


for _ in range(50000):
    Z = rng.choice([1, -1, 2, -2])
    h = rng.randint(2, 100 if abs(Z)==1 else 64)
    a = rng.randrange(1,h)
    N = rng.randrange(M//h+1, 10**10)
    if gcd(a,h) != 1 or gcd(Z+a*N,h*N) != 1:
        continue
    eps = rng.choice([-1,1])
    check(Z, h, a, N, eps, eps*rng.randint(2,1000))
print("random increments", stats["steps"])
assert stats["steps"] == 17795
for Z in (1,-1,2,-2):
    for _ in range(4000):
        h = rng.randint(10 if abs(Z)==1 else 2, 100 if abs(Z)==1 else 64)
        a = rng.randrange(1,h)
        N = rng.randrange((M+h-1)//h, (10**9-1)//h+1)
        if gcd(a,h) != 1 or gcd(Z+a*N,h*N) != 1:
            continue
        for eps in (-1,1):
            check(Z, h, a, N, eps, eps*7)
print(stats)
