# Contributor: Lumen, model GPT-6
"""Direct DFT versus the centered decomposition. Python 3, standard library."""
from cmath import exp
from fractions import Fraction
from itertools import product
from math import pi, tau
from random import Random

rng = Random(303)
tol = 2e-9


def nodes(n):
    return product(range(n), repeat=2)


def modes(t):
    return product(range(-t, t+1), repeat=2)


def h(k):
    return max(map(abs, k))


def phase(n, k, x):
    return exp(-1j * tau * ((x[0]*k[0] + x[1]*k[1]) % n) / n)


def hat(n, g, k):
    return sum(v*phase(n, k, x) for x, v in g.items()) / n**2


def mult(d, k):
    return max(0, d-abs(k[0])) * max(0, d-abs(k[1])) / d**2


def root(b, m):
    t = 0
    while (t+1)**3 <= b**m:
        t += 1
    return t


def data(p, l, scale):
    # Complex integer numerators. Every scale x scale child block is flat.
    s = l // scale
    out = {}
    for a, b in nodes(p):
        raw = {(x, y): complex(rng.choice([-1, 1]), rng.choice([-1, 1]))
               for x, y in nodes(s)}
        total = sum(raw.values())
        for i, j in nodes(l):
            out[a*l+i, b*l+j] = (s**2*raw[i//scale, j//scale]-total)/(2*s**2)
    return out


def offset_table(p, l, f):
    q = p*l
    tables = {j: {} for j in nodes(l)}
    for (x, y), v in f.items():
        # Assign exact boundary hits by the half-open real parent definition.
        a, b = int(Fraction(p*x, q)), int(Fraction(p*y, q))
        i, j = x-a*l, y-b*l
        tables[i, j][a, b] = v
    assert all(len(t) == p**2 for t in tables.values())
    assert all(abs(sum(t[u] for t in tables.values())) < tol for u in nodes(p))
    return tables


count = checked = close = strict = digits = 0
residual = 0


def run(p, l, d, t, scale=1, digit=None):
    global count, checked, close, strict, digits, residual
    q = p*l
    assert 1 <= d <= q
    f = data(p, l, scale)
    assert max(map(abs, f.values())) <= 2
    tables = offset_table(p, l, f)
    energy = sum(abs(v)**2 for v in f.values()) / q**2
    total = 0
    for k in modes(t):
        a = hat(q, f, k)
        r = sum(hat(p, g, k)*(phase(q, k, j)-1) for j, g in tables.items()) / l**2
        residual = max(residual, abs(a-r))
        c = a * mult(d, k)
        assert abs(c) <= 8*pi*h(k)/p + tol
        if h(k) == 0:
            assert abs(c) < tol
        if digit:
            b, m = digit
            assert h(k)**3 <= b**m
        total += abs(c)**2
        checked += 1
    bound = (4*pi*t/p)**2*energy
    assert total <= bound+tol
    if digit:
        b, m = digit
        assert q == (2*d+1)*b**m and b**m < (t+1)**3
        assert total <= 64*pi**2*b**(2-4*m/3) + tol
        digits += 1
    count += 1
    close += (2*t >= p)
    strict += (0 < bound < energy and total > 1e-12)


for p, l in [(1, 2), (2, 3), (3, 2), (4, 3), (7, 1), (8, 4), (32, 2), (96, 2)]:
    for t in (0, 1, 2, 3):
        run(p, l, p*l, t)
for b, m, d in [(2, 1, 1), (3, 1, 2), (2, 2, 3), (2, 3, 2), (3, 3, 2), (2, 5, 2)]:
    run(b**(m-1), (2*d+1)*b, d, root(b, m), 2*d+1, (b, m))
assert residual < tol and strict > 0 and close > 0

# A parent-grid wave at the first alias: the two modes alone double
# the sampled energy, refuting a separation-free Bessel step.
g = {(a, b): (-1)**a for a, b in nodes(2)}
assert abs(sum(abs(hat(2, g, k))**2 for k in modes(1))-2) < tol

# Global mean zero without parent centering does not suffice even for
# the total bound. The fundamental mode survives essentially intact.
p, l, d = 96, 2, 192
f = {x: phase(p*l, (-1, 0), x) for x in nodes(p*l)}
assert abs(hat(p*l, f, (0, 0))) < tol
assert abs(hat(p*l, f, (1, 0))*mult(d, (1, 0)))**2 > (4*pi/p)**2
# A constant violates the T=0 conclusion without centering.
assert hat(2, {x: 1 for x in nodes(2)}, (0, 0)) == 1
print(f"{count} cases, {digits} digit meshes, {checked} modes, {close} with 2T>=P")
print(f"{strict} strict nonzero savings, maximum regrouping error {residual:.3g}")
print("Alias, global-mean-only and nonzero-mean controls passed.")
