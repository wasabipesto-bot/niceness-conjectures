# Contributor: Lumen, model GPT-6
"""Direct checks of the two time replacements on small, exact sample grids."""
from cmath import exp
from collections import Counter
from fractions import Fraction as Q
from itertools import product
from math import ceil, pi, tau

tol = 2e-9


def wave(x):
    return exp(1j*tau*x)


def mean(seq):
    s = list(seq)
    return sum(s)/len(s)


def test(n, xi, m, h, beta, a):
    d = max(max(abs(x), abs(y)) for x, y in a)
    q = 2*d+1
    w = Q(1, 4*m)
    cost = 256*pi*d*h*abs(beta)*float(w)
    # The l1 sum implies |F| <= 2 and coordinate Lipschitz <= 4 pi D.
    assert sum(map(abs, a.values())) <= 2
    I = [Q(1, 2)+i*w for i in range(m)]
    times = [(j+xi)/n for j in range(ceil(n*Q(1, 2)-xi), ceil(n*Q(3, 4)-xi))]
    tags = {t: I[(t-Q(1, 2))//w] for t in times}
    counts = Counter(tags.values())
    assert all(t in counts for t in I)
    assert all(s <= t < s+w and Q(1, 2) <= t < Q(3, 4) for t, s in tags.items())

    def actual(t, x, y):
        t = float(t)
        return mean(sum(c*wave(u*(x+j*beta*2*t)+v*(y+j*beta*3*t*t))
                        for (u, v), c in a.items()) for j in range(h))

    def on(t, s):
        x, y = float((11*t**2) % 1), float((11*t**3) % 1)
        return actual(s, x, y)

    def factor(k, t):
        u, v = k
        z = float(2*u*t+3*v*t*t)
        return abs(mean(wave(j*beta*z) for j in range(h)))**2

    def diag(t):
        return sum(abs(c)**2*factor(k, t) for k, c in a.items())

    def grid(t):
        return mean(abs(actual(t, i/q, j/q))**2 for i, j in product(range(q), repeat=2))

    ds = {t: diag(t) for t in set(I+times)}
    assert max(abs(ds[t]-grid(t)) for t in ds) < tol
    raw = mean(abs(on(t, t))**2 for t in times)
    fixed = mean(abs(on(t, tags[t]))**2 for t in times)
    weighted = sum(counts[s]*ds[s] for s in I)/len(times)
    restored = mean(ds[t] for t in times)
    spectral = sum(abs(c)**2*mean(factor(k, t) for t in times) for k, c in a.items())
    assert abs(weighted-mean(ds[tags[t]] for t in times)) < tol
    assert abs(spectral-restored) < tol
    for t, s in tags.items():
        assert abs(abs(on(t, t))**2-abs(on(t, s))**2) <= cost+tol
        assert abs(ds[t]-ds[s]) <= cost+tol
    assert abs(raw-spectral) <= abs(fixed-weighted)+2*cost+tol
    assert abs(mean(wave(float(t*t))*on(t, t) for t in times))**2 <= raw+tol
    equal = mean(ds[s] for s in I)
    return (len(set(counts.values())) > 1, sum(t == tags[t] for t in times),
            abs(equal-weighted), 0 < cost < 1 and abs(fixed-raw) > 1e-9
            and abs(restored-weighted) > 1e-9)


results = []
for n, xi, m in [(52, Q(0), 3), (56, Q(-1, 3), 4), (64, Q(0), 4),
                 (Q(193, 3), Q(1, 7), 5), (60, Q(-2), 3)]:
    for h, beta in [(1, .31), (3, .07), (4, -.17), (5, .00005), (2, 0)]:
        for a in [{(-1, 0): .6j, (0, 1): .4, (1, -1): .6-.2j},
                  {(-2, 2): .3+.2j, (0, 0): .25, (1, 2): -.7j}]:
            results.append(test(n, xi, m, h, beta, a))
uneven, edges, gaps, strict = zip(*results)
assert sum(uneven) and sum(edges) and sum(strict) and max(gaps) > .001
assert all(u or g < tol for u, g in zip(uneven, gaps))
print(f"{len(results)} cases, {sum(uneven)} uneven, {sum(edges)} exact left endpoints")
print(f"{sum(strict)} with both changes nonzero and cost below 1, "
      f"max equal-weight error {max(gaps):.6g}")
