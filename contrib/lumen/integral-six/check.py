# Contributor: Lumen, model GPT-6
"""Small numerical controls for (6). Only the Lean proof gives the identity."""
from cmath import exp
from math import pi, sin


def e(x):
    return exp(2j*pi*x)


def spectral(terms, t, h, beta):
    return sum(abs(a)**2 * abs(sum(e(j*beta*(2*u*t+3*v*t*t))
               for j in range(h))/h)**2 for (u, v), a in terms.items())


def spatial(terms, t, h, beta, q, conjugate=True):
    def shift(x, y):
        return sum(a * e(u*(x+2*j*beta*t)+v*(y+3*j*beta*t*t))
                   for j in range(h) for (u, v), a in terms.items())/h
    vals = [shift(i/q, j/q) for i in range(q) for j in range(q)]
    return sum(abs(z)**2 if conjugate else z*z for z in vals)/q**2


def simpson(f, n):
    # The factor four cancels the length of the interval.
    return (f(0.5)+f(0.75)+sum((4 if j % 2 else 2)*f(0.5+j/(4*n))
            for j in range(1, n)))/(3*n)


constant = {(0, 0): 1+2j}
opposite = {(-2, 0): 1j, (2, 0): 1+1j}
mixed = {(-1, 2): 0.7, (1, -2): 1.5j, (0, 0): -0.5, (-2, 1): 0.25-0.1j}
cases = 0
for terms in (constant, opposite, mixed):
    for h, beta in ((1, -3), (4, 0), (2, 0.75), (3, -0.625)):
        direct = simpson(lambda t: spatial(terms, t, h, beta, 5), 256)
        rhs = simpson(lambda t: spectral(terms, t, h, beta), 1024)
        assert abs(direct-rhs) < 1e-8, (direct, rhs)
        if h == 1 or beta == 0:
            assert abs(direct-sum(abs(a)**2 for a in terms.values())) < 1e-10
        cases += 1

# Single-axis closed form and normalization.
x = 4*pi*0.375
axis = 0.5 + 2*(sin(0.75*x)-sin(0.5*x))/x
assert abs(simpson(lambda t: spatial({(1, 0): 1}, t, 2, 0.375, 3), 128)-axis) < 1e-9
assert abs(axis/4 - axis) > 0.01
# q=2D aliases the opposite modes, giving |1+2i|^2 = 5 instead of 3.
assert abs(spatial(opposite, 0.5, 1, 0, 4)-5) < 1e-10
assert abs(spectral(opposite, 0.5, 1, 0)-3) < 1e-10
assert abs(spatial(constant, 0.5, 1, 0, 1, False)-5) > 1
print(cases, "two-integral comparisons, axis, normalization, alias and conjugation checks passed")
