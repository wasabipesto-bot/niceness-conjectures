# Contributor: Lumen, model GPT-6
"""Exact sample and strip membership, numerical translated correlations."""
from cmath import exp
from fractions import Fraction as Q
from math import ceil, floor, pi, tau

tol = 2e-9


def avg(xs):
    v = list(xs)
    return sum(v)/len(v)


def wave(x):
    return exp(1j*tau*float(x % 1))


def run(n, xi, r, h):
    times = [(j+xi)/n for j in range(ceil(n/2-xi), ceil(3*n/4-xi))]
    assert all(Q(1, 2) <= t < Q(3, 4) for t in times)
    assert h/n <= Q(1, 4)
    eps = r*h/n
    cost = 40*pi*r*float((h/n)**2)

    def z(t):
        return r*t*t, r*t**3

    def digits(t):
        return tuple(map(floor, z(t)))

    def u(t):
        x, y = digits(t)
        return wave(Q(3*x+5*y, 7))

    def f(x, y):
        return .6j*wave(x-y) + .25*wave(-y) - .4*wave(x)

    def risk(t):
        return any(min(x % 1, 1-x % 1) <= 4*eps for x in z(t))

    def raw(t):
        return u(t)*f(*z(t))

    prob = Q(sum(map(risk, times)), len(times))
    wraps = [0, 0]
    orig = avg(map(raw, times))
    vals = []
    for j in range(h):
        s = j/n
        new = []
        for t in times:
            x, y = z(t)
            xx, yy = z(t+s)
            a, b = x+2*r*s*t, y+3*r*s*t*t
            assert abs(xx-a)+abs(yy-b) <= 5*r*s*s
            assert max(abs(xx-x), abs(yy-y)) <= 4*eps
            assert risk(t) or digits(t) == digits(t+s)
            for i in (0, 1):
                wraps[i] += digits(t)[i] != digits(t+s)[i]
            linear = u(t)*f(a, b)
            assert abs(f(xx, yy)-f(a, b)) <= cost+tol
            assert abs(raw(t+s)-linear) <= cost+4*risk(t)+tol
            new.append(linear)
        shifted = avg(raw(t+s) for t in times)
        assert abs(orig-shifted) <= 4*j/len(times)+tol
        assert abs(shifted-avg(new)) <= cost+4*prob+tol
        vals.append(avg(new))
    assert abs(orig-avg(vals)) <= 4*h/len(times)+cost+4*prob+tol
    return (*wraps, sum(any(v % 1 == 0 for v in z(t)) for t in times), prob < 1)


def controls():
    for size in (1, 3, 8):
        for h in (0, 1, size, size+4):
            f = lambda j: 2 if j < size else -2
            delta = abs(sum(f(j)-f(j+h) for j in range(size)))
            assert delta == 4*min(size, h)
    # A shift leaving a prefix cell with F constant has zero Taylor error.
    t, s, r = Q(63, 100), Q(1, 100), 5
    assert floor(r*t*t) == 1 and floor(r*(t+s)**2) == 2
    assert abs((-1)**floor(r*t*t)-(-1)**floor(r*(t+s)**2)) == 2
    assert 40*pi*r*s*s < 2
    print("12 endpoint cases, sharp loss and prefix-change controls passed")


if __name__ == "__main__":
    controls()
    trials = [run(n, xi, r, h)
              for n, xi in [(Q(8), Q(0)), (Q(32), Q(-1)), (Q(385, 3), Q(-1, 7)),
                            (Q(256), Q(0)), (Q(512), Q(1, 2))]
              for r in (1, 3, 5, 8) for h in (1, 2, 5) if 4*h <= n]
    totals = list(map(sum, zip(*trials)))
    assert min(totals) > 0
    print(len(trials), "cases, wraps in each coordinate, exact hits, partial strips", totals)
