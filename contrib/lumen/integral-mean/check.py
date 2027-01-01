# Contributor: Lumen, model GPT-6
"""Finite regression checks, not used by the Lean proofs."""
import cmath
from fractions import Fraction
from itertools import product
from math import tau

TOL = 1e-11


def close(x, y):
    assert abs(x - y) < TOL, (x, y)


def wave(t):
    return cmath.exp(1j * tau * t)


def sample(q, terms):
    s = 0j
    for i, j in product(range(q), repeat=2):
        s += sum(a * wave((i*k + j*l) / q) for (k, l), a in terms.items())
    return s / q**2


def integral(k):
    return (wave(k) - 1) / (1j * tau * k) if k else 1


modes = list(product(range(-10, 11), repeat=2))
cases = aliases = polynomials = 0
for q in range(1, 9):
    measured = {}
    for k, l in modes:
        m = sample(q, {(k, l): 1})
        measured[k, l] = m
        close(m, int(k % q == l % q == 0))
        close(integral(k) * integral(l), int(k == l == 0))
        aliases += abs(m - integral(k) * integral(l)) > 0.5
        cases += 1
    for degree in range(11):
        exact = all(abs(m - int(k == l == 0)) < TOL
                    for (k, l), m in measured.items() if max(abs(k), abs(l)) <= degree)
        assert exact == (q > degree)
        if q <= degree:
            close(measured[q, 0], 1)
            close(integral(q), 0)
        terms = {(k, l): complex(3 + k - l, 2 + k*l) / 100
                 for k, l in modes if max(abs(k), abs(l)) <= degree}
        close(sample(q, terms),
              sum(a for (k, l), a in terms.items() if k % q == l % q == 0))
        close(sum(a * integral(k) * integral(l) for (k, l), a in terms.items()),
              terms[0, 0])
        polynomials += 1
    if q > 1:
        # Dividing by q rather than q^2 would return q times the constant.
        assert abs(q * measured[0, 0] - 1) > 0.5

# A shifted sample where replacing the original weights changes (4)'s target.
ts = [(j + Fraction(1, 3)) / 21 for j in range(21)]
xs = [t for t in ts if Fraction(1, 2) <= t < Fraction(3, 4)]
counts = [sum(int((t - Fraction(1, 2)) * 12) == r for t in xs) for r in range(3)]
assert sum(counts) == len(xs)
assert Fraction(counts[0], len(xs)) != Fraction(1, 3)
print(cases, "mode checks,", aliases, "nonconstant aliases,", polynomials, "polynomial checks")
print("7 wrong normalizations detected, shifted cell counts", counts)
