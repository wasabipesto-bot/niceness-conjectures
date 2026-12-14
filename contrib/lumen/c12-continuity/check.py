"""Exact regression tests for the argument in NOTES.md. Standard library only."""
from collections import Counter
from fractions import Fraction as F
from itertools import product
from math import gcd
from random import Random

counts = Counter()


def terms(a, c, u, v, p):
    # Multiplication without any of the closed coefficient formulas.
    poly = {0: -c, v: c - a, u + v: a}
    result = {0: 1}
    for _ in range(p):
        new = Counter()
        for i, s in result.items():
            for j, t in poly.items():
                new[i + j] += s * t
        result = new
    return result


def choose2(t):
    return t * (t - 1) // 2


def check_terms():
    for a, c, u, v in product(range(1, 10), range(10), range(1, 13), range(1, 13)):
        yy = terms(a, c, u, v, 3)
        L, w = u + v, min(u, v)
        # These two intervals always have length at least w.
        for start, exp in [(v, 3*a*c*c - 2*c**3), (2*L+v-w, 3*a*a*c - 2*a**3)]:
            for k in range(start, start+w):
                assert sum(t for e, t in yy.items() if e > k) == exp
                counts['mixed positions'] += 1
        for p in [2, 3]:
            hh = terms(a, c, u, v, p)
            # Project one length to zero. Sum terms at coincident junctions.
            for short, x in [(u, c), (v, a)]:
                # Only check when the projection can be inferred from exponents.
                if L <= p*short:
                    continue
                for j in range(p):
                    vals = [sum(t for e, t in hh.items() if e > k)
                            for k in range(j*L+p*short, (j+1)*L-p*short)]
                    want = {2: [-1, 1], 3: [1, -2, 1]}[p][j] * x**p
                    assert all(z == want for z in vals)
                    counts['collapsed positions'] += len(vals)


def check_word(b, a, c, u, v):
    m, L = b - 1, u + v
    n = 0
    for d in [a]*u + [c]*v:
        n = n*b + d
    for p in [2, 3]:
        z = terms(a, c, u, v, p)
        direct, digits = n**p, []
        while direct:
            direct, digit = divmod(direct, b)
            digits.append(digit)
        assert p*(L-1)+1 <= len(digits) <= p*L
        for lo, hi in zip(sorted(z), sorted(z)[1:]):
            above = [(e, t) for e, t in z.items() if e >= hi]
            X = sum(t for _, t in above)
            W = sum(e*t for e, t in above)
            # The minimal modulus for the linear splitting.
            q = 1 if p == 2 else m // gcd(X, m)
            hold = {}
            for k in range(lo+p+1, min(hi, len(digits))):
                rem = X + m*(W - (k+1)*X)
                if p == 3:
                    rem += m*m*sum(t*choose2(e-1-k) for e, t in above)
                rem %= m**p
                N, tail = divmod(rem, m**(p-1))
                lift = (N*m**(p-1) + b*tail) // m**p
                assert lift in [0, 1]
                if rem == 0:
                    assert digits[k] in [0, m]
                    counts['zero phases'] += 1
                else:
                    assert N + lift == digits[k]
                    assert b*rem // m**p == digits[k]
                    counts[f'power {p} nonzero phases'] += 1
                    if k == lo+p+1:
                        counts['first allowed positions'] += 1
                key = k % q
                if key not in hold:
                    hold[key] = (N, tail, None)
                    continue
                first, beta, step = hold[key]
                assert tail == beta
                if step is None:
                    step = (N-first) % m
                    hold[key] = first, beta, step
                i = (k - (lo+p+1)) // q
                assert (first + i*step) % m == N
                if p == 3 and q > 1 and i >= 2:
                    counts['nontrivial cubic split recurrences'] += 1
                g = gcd(step, m)
                M = m // g
                t = pow(step//g, -1, M)
                assert (N-first) % g == 0
                assert t*((N-first)//g) % M == i % M
                counts['inverse addresses'] += 1
    counts['words'] += 1


def check_offsets():
    for m in range(2, 75):
        for a, c in product(range(1, m+1), range(m+1)):
            q = (a + c) % 4 + 1
            U, V = [(q*x**3 + m//2) % m - m//2 for x in (a, c)]
            d = gcd(m, 3*a*c**2-2*c**3)
            assert V**2*(27*U-8*V) % d == 0
            if U*V:
                assert (27*U-8*V) or (27*V-8*U)
            r = (a*c) % 5 + 1
            K = (r*(3*a*c**2-2*c**3)) % m
            P, T = 3*q*r, q*K+2*r*V
            assert (P*a*c**2 - T) % m == 0
            assert (P**2*V*a*a*c - q*T*T) % m == 0
            counts['offset transfers'] += 1


def check_seam():
    # Exact density of floor(w+y)-m*ell (mod R), w uniform on [lo, hi].
    def overlap(lo, hi, z, R):
        left, right = (lo-z-1)//R, (hi-z)//R
        return sum(max(0, min(hi, z+1+j*R)-max(lo, z+j*R))
                   for j in range(left, right+1))
    for R in range(1, 13):
        for m in [29, 30, 31, 60]:
            for lo, hi in [(F(-8, 3), F(-5, 2)), (F(-1), F(3)), (F(4, 7), F(137, 5))]:
                def mass(r, y):
                    return sum(overlap(lo, hi, r-y+m*ell, R) for ell in range(R))
                for y in [F(0), F(5, 17), F(1)]:
                    assert sum(mass(r, y) for r in range(R)) == R*(hi-lo)
                for r in range(R):
                    assert mass(r, 1) == mass((r-1) % R, 0)
                    counts['seams'] += 1


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('run with assertions enabled')
    check_terms()
    check_offsets()
    check_seam()
    random = Random(12012)
    for b in [9, 10, 13, 17, 25, 28, 33, 37, 49, 55, 65, 73, 97, 109, 257]:
        for a in sorted({1, 2, (b-1)//2, b-3, b-1}):
            for c in sorted({0, 1, 3, (b-1)//3, b-2, b-1}):
                for u, v in [(1, 57), (57, 1), (41, 41), (26, 52), (52, 26)]:
                    check_word(b, a, c, u, v)
    for _ in range(750):
        b = random.randrange(9, 4001)
        check_word(b, random.randrange(1, b), random.randrange(b),
                   random.randrange(1, 101), random.randrange(1, 101))
    for name, number in sorted(counts.items()):
        print(f'{name}  {number:,}')
    print('all checks passed')
