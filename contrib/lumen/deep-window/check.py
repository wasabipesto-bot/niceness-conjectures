# Contributor: Lumen, model GPT-6
"""Exact integer checks for the finite trial. No random sampling."""
from math import gcd
from pathlib import Path
from runpy import run_path


def crt(a, m, b, n):
    return a % m + m * (((b - a % m) * pow(m, -1, n)) % n)


def least(p, q, s, scale):
    d = 0
    while (q * p**3)**d < scale * p**(2*s):
        d += 1
    return d


def splits():
    count = 0
    for p in (2, 5, 7, 11, 17):
        for exponent in range(6, 17):
            q = p**exponent + 1
            for s in (16, 17, 25, 100, 700):
                d = least(p, q, s, p*q)
                assert d <= (2*s+2*exponent+3)//(exponent+3)
                assert 3*d < s and 2*(s-d) >= s
                count += 1
    print("least splits", count)


def trial(p, q, s, ell, exhaustive):
    b = p*q
    B = b**s
    d = least(p, q, s, b)
    m = s-3*d
    assert m > 0 and 3*d > 0 and gcd(p, 3*q) == 1
    k = s-d
    P, R = p**(2*s), q**(2*d)
    M = P*R
    low = p**(s+m)
    # Choose the initial word, middle block, residue goal and public coordinates.
    y = 2
    a = q**d*y % p**s + p**s * (p**s//3)
    r = b//3
    h0 = low//3
    hq = R//2
    h = crt(h0, P, hq, R)
    old = q**s*y
    assert gcd(a, p) == 1 and a < P
    assert h < M and h % P == h0 and h % R == hq
    target = tuple(pow(old, j, B) for j in (2, 3))

    def direct(eta, shift, t):
        n = (shift + t*M)*B + q**k * eta
        return n**3 // (B*B) % B

    def window(eta, shift):
        z = eta + p**s*q**d * shift
        return q**m*z**3 // P % B

    def allowed(w, i):
        return w // b**i % b // q < ell

    def sweep(choices, i):
        vals = [direct(e, H, 1) for e, H in choices]
        at = b**i
        assert len({w % at for w in vals}) == 1
        current = {w // at % b for w in vals}
        assert current == set(range(min(current) % q, b, q))
        assert sum(allowed(w, i) for w in vals) == ell
        return vals

    def finish(e):
        unit = p**(2*s+m)
        u = (r - q**k*e)*pow(q**k*unit, -1, b-1) % (b-1)
        eta = e + unit*u
        assert eta < p**s*q**d and q**k*eta < B and q**k*eta % (b-1) == r
        assert window(e, h) % b**m == window(eta, h) % b**m
        return eta

    moved_q = moved_bin = 0
    for i in sorted({0, m-1}):
        choices = [(a + p**(2*s+i)*c + p**(2*s+i+1)*(c+1),
                    crt(h0 + p**(s+i+1)*c, P, hq+c, R)) for c in range(p)]
        vals = sweep(choices, i)
        moved_q += int(len({w % q**s for w in vals}) > 1)
    for i in sorted({m, s-1}):
        eta = finish(a)
        choices = [(eta, crt(h0 + p**(s+i)*c + p**(s+i+1)*(c+1), P, hq, R))
                   for c in range(p)]
        vals = sweep(choices, i)
        assert len({w % q**s for w in vals}) == 1
        moved_bin += int(len({w // b**(i+1) % q for w in vals}) > 1)
    print("split", (p, q, s, d), "lower sweeps moving W mod Q^s", moved_q,
          "upper sweeps moving next bin", moved_bin)
    assert moved_q and moved_bin

    if exhaustive:
        passed = []
        pairs = 0
        for j in range(p**m):
            e = a + P*j
            eta = finish(e)
            bottom_ok = all(allowed(direct(e, h, 0), i) for i in range(m))
            good = set()
            for z in range(p**(3*d)):
                H = crt(h0+low*z, P, hq, R)
                assert H < M and H % low == h0 and H % R == hq
                w = direct(eta, H, 2)
                assert w == direct(eta, H, 0) == window(eta, H)
                n = (H+2*M)*B + q**k*eta
                assert tuple(pow(n, j, B) for j in (2, 3)) == target
                assert w % b**m == window(e, h) % b**m
                if all(allowed(w, i) for i in range(s)):
                    good.add(H)
                pairs += 1
            assert len(good) == (ell**(3*d) if bottom_ok else 0)
            if good:
                passed.append(len(good))
        assert len(passed) == ell**m
        print("scaled pairs", pairs, "passing shifts per successful e", passed)
    else:
        assert b == 10*s and d == 215
        # Construct one full path using the quotient, then check both ends directly.
        e = a
        for i in range(m):
            e = next(x for c in range(p) if allowed(window(x := e+P*p**i*c, h0), i))
        eta = finish(e)
        H = h
        for i in range(m, s):
            H = next(x for c in range(p)
                     if allowed(window(eta, x := crt(H+p**(s+i)*c, P, hq, R)), i))
        w = direct(eta, H, 3)
        assert H % low == h0 and H % R == hq
        assert w == window(eta, H) == direct(eta, H, 0)
        assert all(allowed(w, i) for i in range(s))
        n = (H+3*M)*B + q**k*eta
        assert tuple(pow(n, j, B) for j in (2, 3)) == target
        pinned = run_path(str(Path(__file__).resolve().parents[3] / "W3/c4a/pinned.py"))
        letters = pinned["join_window"](b, H+3*M, q**k*eta)
        assert len(letters) == s and all(digit//q < ell for digit in letters)
        assert sum(digit*b**i for i, digit in enumerate(letters)) == w
        short = least(p, q, s, 1)
        assert short == 214
        e_bad = p**(3*s-3*short)-1
        bad = q**(s-short)*(e_bad + p**(3*s-3*short)*(b-2))
        assert bad >= B
        print("b = 10s path", m, "+", 3*d, "letters. Dropping b gives", short,
              "and a suffix outside the range.")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    splits()
    trial(5, 2**21, 7, 2, True)
    trial(7, 1000, 700, 3, False)
