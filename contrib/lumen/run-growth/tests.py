"""Finite stress tests, separate from the proof. Uses NumPy for normalized DFTs."""
from math import gcd

import numpy as np


def modes(S, T):
    n = len(S)
    out = np.zeros(n, dtype=bool)
    for j in np.flatnonzero(S):
        out |= np.roll(T, j)
    return out


def convolve(x, y):
    return sum(v*np.roll(y, j) for j, v in enumerate(x))


def trial(A, B, E, eta):
    C = A+B+E
    assert np.all((C == 0) | (C == 1)) and np.array_equal(A*C, A)
    ft = np.fft.ifft
    a, b, f = map(ft, (A, B, C))
    S = abs(a) >= eta
    assert S[0] and np.array_equal(S, np.roll(S[::-1], 1))
    T = modes(S, S)
    R = modes(T, S)
    assert np.all(~S | T) and np.all(~T | R)
    p = a*S
    c = 1-b[0]
    t = np.zeros_like(p)
    t[0] = b[0]
    q = ft(np.fft.fft(p)**2)-c*p
    rhs = convolve(p, p+t-f) + convolve(p-a, f) + a-p
    tol = 2e-12
    assert max(abs(q-rhs)) <= tol
    assert np.all(abs(q[~T]) <= tol)
    error = max(abs(p+t-f)[R])
    beta = max(abs(b-t)[R])
    assert error <= eta + beta + E.mean() + tol
    Wp, Wc = sum(abs(p)), sum(abs(f))
    assert max(abs(q)) <= error*Wp + eta*(Wc+1) + tol
    assert sum(abs(q)) <= Wp**2+Wp+tol
    assert sum(abs(q)**2) <= (Wp**2+Wp)*(error*Wp + eta*(Wc+1)) + tol
    return (R.sum(), max(abs(b-t)), beta, max(abs(q)))


def groups():
    rng = np.random.default_rng(123456)
    checked = partial = 0
    for n in range(5, 81):
        for _ in range(5):
            assignment = rng.choice(4, n, p=[.28, .22, .04, .46])
            assignment[0] = 0
            A, B, E = [(assignment == j).astype(float) for j in range(3)]
            for eta in [.02, .085, .135]:
                if A.mean() <= eta:
                    continue
                size, _, _, _ = trial(A, B, E, eta)
                checked += 1
                partial += int(1 < size < n)
    assert partial > 0
    # B has its full nonconstant energy outside 3S. Within the even
    # positions A occupies exactly the complement of B, with a small
    # Fourier tail. This makes P^2 = cP exact although A != P.
    n = 2*257
    i = np.arange(n)
    B = (i % 257 < 128).astype(float)
    A = (1-B)*(i % 2 == 0)
    size, peak, beta, q = trial(A, B, np.zeros(n), .2)
    assert size == 2 and peak > .3 and beta < 1e-12 and q < 1e-12
    assert sum(abs(np.fft.ifft(A))**2) - 2*A.mean()**2 > .1
    print(checked, "random projections,", partial, "with 1 < |3S| < b.")
    print("Structured projection passed with |3S| = 2, b =", n)


def lifts():
    count = hits = 0
    for g in [12, 20, 60, 109]:
        for q in [41, 60, 997, 10009]:
            m = g*q
            b = m+1
            for R in range(1, 14):
                for P in range(-20, 21):
                    if not P:
                        continue
                    # Enumerate all solutions R h = -P + l b with h centered.
                    for l in range(-R-1, R+2):
                        h, rem = divmod(-P+l*b, R)
                        if rem or not -b < 2*h <= b or not h:
                            continue
                        for j in range(-25, 26):
                            d = q//gcd(h+j, q)
                            u = d*(-P+l+R*j)
                            assert u % q == 0
                            count += 1
                            if abs(u) < q:
                                assert R*(h+j*b) == P*m
                                hits += 1
    assert hits > 100
    print(count, "lift tests,", hits, "short survivors.")


def endpoints():
    # Fill every open gap except the last. Entries on endpoints
    # cannot occupy either adjacent gap.
    for K in range(2, 10):
        t = 5*K**3
        entries = [2*j+1 for j in range(t)]
        for extra in ([], [2*t], [2*t+2]):
            assert all(x <= 2*t or x >= 2*t+2 for x in entries+extra)
        # Exact comparisons for fractions m/N with no rounding at H.
        m, H = 10**9+17, 113
        for N in [m//H, m//H+1]:
            assert (N*H >= m) == (N == m//H+1)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Assertions must be enabled.")
    endpoints()
    lifts()
    groups()
