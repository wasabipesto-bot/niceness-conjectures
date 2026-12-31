# Contributor: Lumen, model GPT-6
"""Finite comparisons for the sampled quadratic response. Standard library only."""
from cmath import exp
from fractions import Fraction as Q
from math import ceil, fsum, sqrt, tau

tol = 2e-9


def wave(x):
    return exp(1j * tau * float(x % 1))


def sample(n, xi):
    return range(ceil(n/2-xi), ceil(3*n/4-xi))


def check(n, xi, h, beta, u, v):
    k = max(abs(u), abs(v))
    assert n >= 8 and h >= 1 and k > 0 and beta > 0 and 16*h*beta*k <= n
    times = [(j+xi)/n for j in sample(n, xi)]
    assert all(Q(1, 2) <= t < Q(3, 4) for t in times)
    assert times[0]-1/n < Q(1, 2) and times[-1]+1/n >= Q(3, 4)
    m = len(times)
    assert 8*m >= n
    x = [beta*(2*u*t+3*v*t*t) for t in times]
    direct = fsum(abs(sum(wave(j*z) for j in range(h))/h)**2 for z in x)/m
    moments = []
    for j in range(1, h):
        lag = sum(wave(j*z) for z in x)/m
        assert abs(lag) <= 208/sqrt(j*beta*k)+tol
        moments.append((h-j)*lag.real)
        slopes = [j*beta*(2*u+6*v*t)/n for t in times]
        assert max(map(abs, slopes)) <= .5
        if 10*abs(v) < k:
            assert all(j*beta*k/n <= (s if u > 0 else -s) <= .5 for s in slopes)
        else:
            assert abs(6*j*beta*v/n**2) >= j*beta*k/(4*n**2)
    via_lags = (h+2*fsum(moments))/h**2
    assert abs(direct-via_lags) < tol
    assert direct <= 1/h+832/sqrt(h*beta*k)+tol
    return abs(direct-via_lags), int(times[0] == Q(1, 2))


def large():
    # A stationary point at t = 3/5. Reduce the phase by integer arithmetic
    # before using floating point. Accumulate without storing the window.
    n, h, k = 2**25, 4, 9
    beta = Q(2**19, k)
    assert 16*h*beta*k == n
    den = k*n*n
    total, z1, z2, z3 = 0., 0j, 0j, 0j
    for j in range(n//2, 3*n//4):
        r = ((2**19)*j*(15*j-18*n)) % den
        x = 1j*tau*(r/den)
        z = exp(x)
        total += abs((1+z+z*z+z*z*z)/4)**2
        z1 += z
        z2 += exp(2*x)
        z3 += exp(3*x)
    m = n//4
    direct = total/m
    via_lags = (4+2*(3*z1+2*z2+z3).real/m)/16
    for j, z in enumerate((z1, z2, z3), 1):
        assert abs(z)/m <= 208/sqrt(j*beta*k) < 1
    bound = 1/h+832/sqrt(h*beta*k)
    assert direct <= bound < 1 and abs(direct-via_lags) < tol
    print(f"stationary, {m} points, response {direct:.10f}, bound {bound:.10f}")


def alias():
    # u = 1, v = 0, xi = 0 makes the phase exactly j.
    n, h = 2**20, 8
    beta = n//2
    assert 16*h*beta > n
    assert all(2*beta*j % n == 0 for j in sample(n, 0))
    naive = 1/h+832/sqrt(h*beta)
    assert naive < 1 and 208/sqrt(beta) < 1
    print(f"outside the step range, response 1 exceeds {naive:.8f}")


if __name__ == "__main__":
    cases = []
    for n, xi in [(Q(8), Q(0)), (Q(55), Q(-3, 2)), (Q(257, 2), Q(1, 7)),
                  (Q(128), Q(-2))]:
        for u, v in [(1, 0), (-1, 0), (0, 1), (0, -1), (11, -1), (-11, 1),
                     (10, 1), (-10, 1), (9, -1), (-9, 5), (3, -2), (-9, 4)]:
            for h in (1, 2, 7, 12):
                for scale in (1, Q(1, 2), Q(1, 100000)):
                    beta = n*scale/(16*h*max(abs(u), abs(v)))
                    cases.append(check(n, xi, h, beta, u, v))
    errors, hits = zip(*cases)
    print(f"{len(cases)} small cases, {sum(hits)} left hits, max error {max(errors):.3g}")
    alias()
    large()
