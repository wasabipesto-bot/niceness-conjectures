# Contributor: Lumen, model GPT-6
"""Compare direct translates, the difference expansion and uniform means."""
from cmath import exp
from collections import defaultdict
from itertools import product
from math import tau
from random import Random


def wave(x):
    return exp(1j*tau*x)


def poly(a, x, y):
    return sum(v*wave(u*x+w*y) for (u, w), v in a.items())


def direct(a, H, beta, t, x, y):
    return sum(poly(a, x+2*t*h*beta, y+3*t*t*h*beta) for h in range(H))/H


def formula(a, H, beta, t):
    def pulse(u, v):
        arg = beta*(2*u*t+3*v*t*t)
        return sum(wave(h*arg) for h in range(H))/H

    shifted = {k: v*pulse(*k) for k, v in a.items()}
    square = defaultdict(complex)
    for (u, v), c in shifted.items():
        for (s, w), d in shifted.items():
            square[u-s, v-w] += c*d.conjugate()
    return shifted, square


def sampled_power(a, H, beta, t, q):
    return sum(abs(direct(a, H, beta, t, i/q, j/q))**2
               for i, j in product(range(q), repeat=2))/q**2


rng = Random(307)
residuals = []
cases = 0
for d in range(1, 4):
    box = list(product(range(-d, d+1), repeat=2))
    full = {k: complex(rng.uniform(-1, 1), rng.uniform(-1, 1)) for k in box}
    scale = sum(map(abs, full.values()))/2
    arrays = [{k: v/scale for k, v in full.items()},
              {(d, -d): 1j, (-d, d): 1},
              {(0, 0): .4, (d, 0): -.4j, (-d, 0): -.4j, (0, -d): .6},
              {(0, 0): 2j}]
    for a in arrays:
        for H, beta, t in [(1, .137, .53), (4, 1, .5), (7, 4, .5),
                           (6, -2/11, .71), (5, 0, .6), (3, 1/5, 2/3)]:
            shifted, square = formula(a, H, beta, t)
            assert max(max(abs(x), abs(y)) for x, y in square) <= 2*d
            diag = sum(abs(v)**2 for v in shifted.values())
            assert diag <= sum(abs(v)**2 for v in a.values()) + 1e-11
            residuals.append(abs(diag-square[0, 0]))
            for x, y in [(-.17, 1.031), (0, 0), (1/7, 2/11), (.941, .27)]:
                A = direct(a, H, beta, t, x, y)
                residuals += [abs(A-poly(shifted, x, y)),
                              abs(abs(A)**2-poly(square, x, y))]
                assert abs(A)**2/4 <= 1+1e-11
            # Use the minimal guaranteed mean grid. No 4D+1 requirement.
            residuals.append(abs(diag-sampled_power(a, H, beta, t, 2*d+1)))
            cases += 1
assert max(residuals) < 1e-9

# The two contributions to the +1 difference have opposite phase.
_, sq = formula({(-1, 0): 1, (0, 0): 1, (1, 0): -1}, 1, 0, .5)
assert sq[1, 0] == 0 and sq[0, 0] == 3
# At q=2D distinct input frequencies alias, adding a spurious mean.
edge = {(-2, 0): 1, (2, 0): 1}
assert abs(sampled_power(edge, 1, 0, .5, 4)-4) < 1e-10
assert abs(sampled_power(edge, 1, 0, .5, 5)-2) < 1e-10
# Reversing the difference sign swaps the conjugates.
a = {(0, 0): 1, (1, 0): 1j}
_, sq = formula(a, 1, 0, .5)
wrong = {k: v.conjugate() for k, v in sq.items()}
assert abs(poly(wrong, .25, 0)-abs(direct(a, 1, 0, .5, .25, 0))**2) > 3.9
# Squaring before averaging gives 1 here, the requested quantity is 0.
assert abs(direct({(1, 0): 1}, 2, .5, .5, .127, 0)) < 1e-10
print(f"{cases} cases, {len(residuals)} comparisons, max residual {max(residuals):.3g}")
print("Repeated differences, aliasing, conjugation and order-of-operations controls passed.")
