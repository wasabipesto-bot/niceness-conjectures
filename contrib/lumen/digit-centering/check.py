# Contributor: Lumen, model GPT-6
"""Exact child counts, cancellation and variance. Numerical spectral checks."""
from cmath import exp
from fractions import Fraction as Q
from itertools import product
from math import pi, tau

zero = (Q(0), Q(0))
units = [(Q(1), Q(0)), (Q(0), Q(1)), (Q(-1), Q(0)), (Q(0), Q(-1)),
         (Q(3, 5), Q(-4, 5)), (Q(1, 5), Q(2, 5))]


def nodes(n):
    return product(range(n), repeat=2)


def mean(vs):
    return tuple(sum(x)/len(vs) for x in zip(*vs))


def sub(z, w):
    return z[0]-w[0], z[1]-w[1]


def sq(z):
    return z[0]**2 + z[1]**2


def address(n, x, y):
    # Coordinates are exact rationals throughout the address checks.
    return int(n*x), int(n*y)


def values(kind, b, p):
    def choose(x, y):
        if kind == "constant":
            return units[4]
        if kind == "balanced":
            assert b % 2 == 0
            return units[(y % 2) + 2*(x % 2)]
        return units[(x + 2*y + x*y + x//b + 3*(y//b)) % len(units)]
    return {(x, y): choose(x, y) for x, y in nodes(p*b)}


def transform(data, q, d):
    for a, b in product(range(-d, d+1), repeat=2):
        s = sum(complex(*v)*exp(-1j*tau*((a*x+b*y) % q)/q)
                for (x, y), v in data.items())
        yield max(abs(a), abs(b)), s*(d-abs(a))*(d-abs(b))/(q*d)**2


runs = samples = spectral = total_one = both_edges = nonreal = 0
for b, m in [(2, 1), (2, 2), (2, 3), (3, 1), (3, 2), (4, 2)]:
    p = b**(m-1)
    n = p*b
    for kind in ["constant", "mixed"] + (["balanced"] if b % 2 == 0 else []):
        table = values(kind, b, p)
        groups = {(x, y): [table[b*x+i, b*y+j] for i, j in nodes(b)]
                  for x, y in nodes(p)}
        av = {u: mean(g) for u, g in groups.items()}
        nonreal += sum(z[0] != 0 and z[1] != 0 for z in av.values())
        for r in [1, 2, 3, 5]:
            q = n*r
            hits = {v: 0 for v in table}
            observed = {u: [] for u in groups}
            residual = {}
            for i, j in nodes(q):
                x, y = Q(i, q), Q(j, q)
                v = address(n, x, y)
                u = address(p, x, y)
                assert v == (i//r, j//r) and u == (v[0]//b, v[1]//b)
                hits[v] += 1
                both_edges += int(i % r == 0 and j % r == 0)
                observed[u].append(table[v])
                residual[i, j] = sub(table[v], av[u])
            assert set(hits.values()) == {r*r}
            for u, obs in observed.items():
                assert len(obs) == (b*r)**2 and mean(obs) == av[u]
                diff = [sub(z, av[u]) for z in obs]
                assert mean(diff) == zero
                assert sum(map(sq, diff)) + len(obs)*sq(av[u]) == sum(map(sq, obs))
            energy = sum(map(sq, residual.values()))/q**2
            assert energy <= 1 and max(map(sq, residual.values())) <= 4
            if kind == "constant":
                assert energy == 0
            if kind == "balanced":
                assert energy == 1
                total_one += 1
            if r in [3, 5]:
                d = (r-1)//2
                out = list(transform(residual, q, d))
                assert all(abs(v) < 1e-10 for t, v in out if t == 0)
                assert sum(abs(v)**2 for _, v in out) <= float(energy) + 1e-10
                low = sum(abs(v)**2 for t, v in out if t**3 <= n)
                assert low <= 16*pi**2*b**(2-4*m/3) + 1e-10
                spectral += 1
            runs += 1
            samples += q*q

# b=2, m=1. The two horizontal halves have equal area but a 3-grid
# visits the left half twice for each visit to the right half.
def stripe(x):
    return Q(1) if x < Q(1, 2) else Q(-1)


assert sum(stripe(Q(i, 2)) for i, j in nodes(2)) == 0
assert sum(stripe(Q(i, 3)) for i, j in nodes(3))/9 == Q(1, 3)
assert stripe(Q(1, 2)) == -1 and nonreal and total_one
print(f"{runs} aligned cases, {samples} nodes, {both_edges} fine corners")
print(f"{total_one} unit energies, {spectral} spectral checks, unaligned mean 1/3")
