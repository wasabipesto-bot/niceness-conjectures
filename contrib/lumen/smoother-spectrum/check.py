# Contributor: Lumen, model GPT-6
"""Numerical regressions for #301. Uses only the Python standard library."""
from cmath import exp
from itertools import product
from math import tau

TOL = 1e-9


def wave(t):
    return exp(1j * tau * t)


def char(k, z):
    return wave(k[0] * z[0] + k[1] * z[1])


def grid(q):
    return list(product([j / q for j in range(q)], repeat=2))


def dft(data, k):
    return sum(v * char(k, z).conjugate() for z, v in data.items()) / len(data)


def direct(data, q, d, z):
    # Use squared lengths of geometric sums, with no frequency grouping.
    def weight(t):
        return abs(sum(wave(a * t) for a in range(d))) ** 2 / (d * q)
    wx = {u: weight(z[0] - u) for u in {x for x, _ in data}}
    wy = {v: weight(z[1] - v) for v in {y for _, y in data}}
    return sum(c * wx[x] * wy[y] for (x, y), c in data.items())


def polynomial(coeff, z):
    return sum(v * char(k, z) for k, v in coeff.items())


cases = recovery = evaluations = 0
worst = 0
for d in range(1, 5):
    modes = list(product(range(-d, d+1), repeat=2))
    for q in (d, 2*d, (2*d+1)*2):
        for f in (
            lambda x, y: 2j,
            lambda x, y: wave((d-1)*(x-y)),
            lambda x, y: (wave(x) + 1j*wave(-y) - wave(-x-y) + wave(y-x))/2,
            lambda x, y: (1 if x < .5 else -1) + (1j if y < .5 else -.5j),
        ):
            data = {z: f(*z) for z in grid(q)}
            raw = {k: dft(data, k) for k in modes}
            c = {(a, b): v * (1-abs(a)/d) * (1-abs(b)/d)
                 for (a, b), v in raw.items()}
            assert all(abs(c[k]) <= abs(raw[k])+TOL for k in modes)
            assert all(c[k] == 0 for k in modes if max(map(abs, k)) == d)
            assert abs(c[0, 0] - sum(data.values()) / q**2) < TOL
            energy = sum(abs(v)**2 for v in c.values())
            assert energy <= sum(abs(v)**2 for v in data.values()) / q**2 + TOL
            assert energy <= 4+TOL
            out = {z: direct(data, q, d, z) for z in grid(2*d+1)}
            for k in modes:
                worst = max(worst, abs(dft(out, k) - c[k]))
                recovery += 1
            for z in grid(q) + [(-.711, 1.203), (1/7, -2/13), (.501, .499)]:
                worst = max(worst, abs(polynomial(c, z) - direct(data, q, d, z)))
                evaluations += 1
            cases += 1
assert worst < TOL

# Reversing the analysis sign changes evaluation away from the nodes.
data = {z: wave(z[0]) for z in grid(7)}
actual = direct(data, 7, 3, (1/7, -2/13))
assert abs(actual - (2/3)*wave(1/7)) < TOL
assert abs(actual - (2/3)*wave(-1/7)) > .9

# The nonconstant input e(q x) has continuous mean zero but samples as 1.
data = {z: wave(3*z[0]) for z in grid(3)}
assert abs(dft(data, (0, 0))-1) < TOL
assert abs(direct(data, 3, 3, (.11, .31))-1) < TOL
# At q=D=3, e(x) gives two different surviving output coefficients.
data = {z: wave(z[0]) for z in grid(3)}
out = {z: direct(data, 3, 3, z) for z in grid(7)}
for a, target in [(1, 2/3), (-2, 1/3)]:
    assert abs(dft(data, (a, 0))-1) < TOL
    assert abs(dft(out, (a, 0))-target) < TOL
print(f"{cases} cases, {evaluations} evaluations, {recovery} coefficients, "
      f"max residual {worst:.3g}")
print("Sign and both aliasing controls passed.")
