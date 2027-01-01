# Contributor: Lumen, model GPT-6
"""Rational and numerical controls independent of the Lean derivation."""
from cmath import exp
from fractions import Fraction as Q
from math import ceil, pi, sin, tau


def window(n, shift):
    return [j for j in range(2*n-1, 3*n+1)
            if Q(1, 2) <= (j+shift)/(4*n) < Q(3, 4)]


cases = 0
for n in range(1, 18):
    for r in range(21):
        assert window(n, Q(r, 21)) == list(range(2*n, 3*n))
        cases += 1
    assert window(n, Q(1)) == list(range(2*n-1, 3*n-1))
    # A closed upper endpoint would include index 3n at shift 0.
    assert Q(3*n, 4*n) == Q(3, 4)
print(cases, "rational shift cases and 17 excluded endpoint controls passed")

rate_cases = 0
for g in (Q(16), Q(33, 2), Q(100), Q(2)**100):
    for eps in (0, Q(1, 2), Q(1, 3), 12):
        beta = 1/(g*(g**4+eps))
        h = 1//(g*beta)
        k = ceil(2*g**14)
        assert g**5*beta <= 1 and 1 <= 2*g*h*beta
        assert Q(1, h) <= 2/g**4
        assert (832*g**4)**2 <= h*beta*k
        rate_cases += 1
print(rate_cases, "exact scale controls passed")


def response(t, h, beta, u, v):
    phi = beta*(2*u*t+3*v*t*t)
    return abs(sum(exp(1j*tau*j*phi) for j in range(h))/h)**2


def sampled(n, shift, args):
    return sum(response((j+shift)/(4*n), *args) for j in range(2*n, 3*n))/n


def average(args, n, m):
    return sum(sampled(n, (i+0.5)/m, args) for i in range(m))/m


def composite(args, m=8192):
    def f(i):
        return response(0.5+i/(4*m), *args)
    return (f(0)+f(m)+sum((4 if i % 2 else 2)*f(i) for i in range(1, m)))/(3*m)


# H=2, beta=1, k=(4,0): for n=2, all sampled phases at zero shift
# are integers. The normalized time integral is exactly 1/2.
resonant = (2, 1, 4, 0)
assert abs(sampled(2, 0, resonant)-1) < 1e-12
assert abs(average(resonant, 2, 128)-0.5) < 1e-12
assert abs(composite(resonant)-0.5) < 1e-12
# An axis test with a nonzero boundary term.
x = 4*pi*0.375
axis = 0.5+2*(sin(0.75*x)-sin(0.5*x))/x
assert abs(composite((2, 0.375, 1, 0))-axis) < 1e-12
assert abs(axis/4 - axis) > 0.01
assert abs(composite((1, 1.5, -3, 2))-1) < 1e-12
# For (-2,1) the derivative -4+6t vanishes at t=2/3.
for args in ((2, 0.375, 1, 0), (5, 0.75, -2, 1), (3, 1.125, 1, -1)):
    h, beta, u, v = args
    reference = composite(args)
    for n in (ceil(4*h*beta*max(abs(u), abs(v)))+2, 137):
        assert abs(average(args, n, 512)-reference) < 1e-7
print("resonant, axis, normalization, H=1 and six shift-average controls passed")
