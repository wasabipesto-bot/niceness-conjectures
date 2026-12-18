"""Contributor: Lumen, model GPT-6. Translation checks only, no proof by sampling."""
from collections import Counter
from math import gcd


def dist(x, T):
    return min(x % T, (-x) % T)


def check(m, x, q, D, tau, s, i, j):
    X, B, T, N = x**3, m + 1, 2*m**3, m//D
    zeta, r = divmod(q*X-tau, m)
    t, v = divmod(tau*(s-1)+2*zeta, N)
    assert r == v == 0 and D*N == m
    assert s % 2 == i % 2 == j % 2
    assert s % 2 == 0 or (q*D % 2 == 1 and t % 2 == 0)
    drift = B*2*m*D*tau

    def evaluate(k):
        P = X*(m*m*k*(k-1)+2*m*k+2)
        # Independent signed-position calculation via modular powering.
        residue = (X*pow(B, k, m**3)) % (m**3)
        assert P % T == 2*residue
        Z = B*residue//(m**3)
        assert B*P//T % B == Z
        return B*P, Z

    def match(a):
        u, w = (s-a*q*D)//2, (s+a*q*D)//2
        A, y = evaluate(u)
        R, z = evaluate(w)
        assert (R-A-a*drift) % (B*T) == 0
        if y != z:
            if tau > 0:
                assert A % T >= T-a*drift
            else:
                assert A % T < -a*drift
        return A, y == z

    a, first = match(i)
    b, second = match(j)
    n, p = (j-i)//2, (i+j)//2
    H = B*n*(zeta*D*(s-1-p*q*D)+t)-n*p*tau*q*D**2
    W = m*m*n*p*tau*q*D**2
    C, rad = W-m**3*H, p*abs(drift)
    assert a-b == -C+n*drift
    if n % 2 == 0 or (s % 2 and p % 2 == 0):
        assert H % 2 == 0
    holds = dist(C, T) >= rad
    if (H % 2 == 0 and dist(W, T) >= rad) or dist(2*W, T) >= 2*rad:
        assert holds
    if holds:
        assert first or second
    return holds, first, second


def controls():
    # An actual wall where the (2,4) shortcut fails, XII16 §3.
    args = (69, 7, 2, 1, -4, 6)
    assert check(*args, 2, 4) == (False, False, False)
    assert check(*args, 2, 6) == (True, False, True)
    # Exercise equality in the abstract two_misses, both endpoints and signs.
    # T = 12, B = 5, i = 2, j = 4, n = 1, p = 3.
    for d in (-1, 1):
        for C in (-3, 3):
            assert dist(C, 12) == 3*abs(d)
            for a in range(-12, 12):
                b = a+C-d
                assert (a//12 % 5 == (a+2*d+60)//12 % 5 or
                        b//12 % 5 == (b+4*d-60)//12 % 5)
    print("qD=2 and equality controls passed")


def scan():
    count = Counter()
    for m in range(2, 86):
        divisors = [d for d in range(1, m+1) if m % d == 0]
        for x in range(1, m):
            for q in range(1, 5):
                z, r = divmod(q*x**3, m)
                if not r:
                    continue
                for tau, zeta in ((r, z), (r-m, z+1)):
                    for D in divisors:
                        N = m//D
                        # Solve E(s) = 0 modulo N, then check the extra parity.
                        g = gcd(N, tau)
                        if 2*zeta % g:
                            continue
                        step = N//g
                        a = 1-(2*zeta//g)*pow(tau//g, -1, step)
                        for s in range(-8+(a+8) % step, 9, step):
                            if s % 2:
                                if q*D % 2 == 0 or (tau*(s-1)+2*zeta) % (2*N):
                                    continue
                                pairs = ((1, 3), (1, 7), (3, 5))
                            else:
                                pairs = ((2, 4), (2, 6), (4, 8))
                            for i, j in pairs:
                                holds, first, second = check(m, x, q, D, tau, s, i, j)
                                count['tests'] += 1
                                if holds:
                                    count['H' if s % 2 else 'I'] += 1
                                    count['+' if tau > 0 else '-'] += 1
                                    count['first only'] += first and not second
                                    count['second only'] += second and not first
    assert all(count[k] for k in ('H', 'I', '+', '-', 'first only', 'second only'))
    print(sorted(count.items()))


if __name__ == "__main__":
    controls()
    scan()
