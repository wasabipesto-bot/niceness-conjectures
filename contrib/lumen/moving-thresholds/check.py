"""Contributor: Lumen, model GPT-6. Exact rational diagnostics for claim #353."""
from fractions import Fraction as F
from itertools import combinations_with_replacement


def fixed(points):
    # For each cutoff, extrema of consecutive centered sums are the
    # range of prefix sums. Include both sides of each discontinuity.
    ans = F()
    for t in {F(0), F(1), *points}:
        for closed in (False, True):
            lo = hi = y = F()
            for x in points:
                y += (x < t or closed and x == t)-t
                lo, hi = min(lo, y), max(hi, y)
            ans = max(ans, hi-lo)
    return ans


def mesh(points, E, ts, K):
    error = (K+1)*E+F(len(ts), K)
    bins = [int(t*K) for t in ts]
    for k in range(K+1):
        band = [i for i, v in enumerate(bins) if v == k]
        if band:
            assert len(band) == band[-1]-band[0]+1
        for i in band:
            assert F(k, K) <= ts[i] <= min(1, F(k+1, K))
    for closed in (False, True):
        hits = sum(x < t or closed and x == t for x, t in zip(points, ts))
        assert abs(hits-sum(ts)) <= error


def check():
    count = 0
    for n in range(7):
        points = [F((3*i+1) % 4, 4) for i in range(n)]
        E = fixed(points)
        for ts in combinations_with_replacement([F(j, 4) for j in range(5)], n):
            for K in (1, 3, 8):
                for order in (ts, ts[::-1]):
                    mesh(points, E, order, K)
                    count += 1
    print(f"{count} meshes with both endpoint conventions")

    cases = 0
    for a in (F(2, 3), F(7, 10), F(5, 6), F(1)):
        d = F(3, 10)*(1+1/a)+F(1, 100)
        for z in (F(-1, 10), F(), F(1, 10)):
            l, r = 1-a*d+z, 1-a*(1-d)-z
            assert 0 < l < r < 1
            assert 1+l-r == F(2, 5)+F(19, 50)*a+2*z
            for x in (0, l, (l+r)/2, r, (1+r)/2):
                assert int(x <= l or r <= x) == 1+int(x <= l)-int(x < r)
                cases += 1
    print(f"{cases} two-cut cases including both exact ties")

    points = [F((25*i) % 64, 64) for i in range(1024)]
    E = fixed(points)
    K = 8
    loss = (K+1)*E+F(len(points), K)
    # Without monotonicity use each phase as its own inclusive cutoff.
    err = len(points)-sum(points)
    assert err > loss
    print(f"Nonmonotone control: E={E}, actual error {err} > {loss}")


if __name__ == "__main__":
    check()
