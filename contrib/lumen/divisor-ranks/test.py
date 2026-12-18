"""Contributor: Lumen, model GPT-6. Controls independent of the proof ledger."""
from math import gcd
from random import Random


def ranks(z, t, length):
    # Sort the actual divisors. Use signed letters and allow 0.
    gs = sorted((gcd(z, t+j) for j in range(length+1)), reverse=True)
    a, b, c, d = gs[:4]
    assert 4*a*b*c <= z*length**3
    assert 27*a*b*c*d <= z*length**6
    assert 4*c**3 <= z*length**3 and 27*d**4 <= z*length**6


def blocks():
    count = 0
    for z in range(1, 401):
        for t in range(-z, 0):
            for length in (3, 7, 39, 79, 80):
                ranks(z, t, length)
                count += 1
    print("All translates through 400, windows", count)

    rng = Random(751)
    count = nonprimitive = 0
    for m in list(range(2, 301)) + [
            2**41*7, 2**23*3**15, 3**28*49, 11**5*17**9,
            9*10**12, 9*10**12+1, 2**60*3**40*5**20*7**11]:
        for _ in range(40):
            x = rng.randrange(1, m)
            g = gcd(x*x, m)
            X = x**3
            d = gcd(X, m)
            R = pow(x*x//g, -1, m//g)
            q = rng.randrange(1, 81)
            z = m//gcd(m, q*q*X)
            assert z*d*q*q >= m and gcd(z, R) == 1
            n = rng.randrange(-80, 81)
            if count % 5 == 0:
                n = 0
            nonprimitive += gcd(q, m//d) > 1
            for j in range(-40, 41):
                r = m//gcd(m, q*q*(j+n*R)*X)
                assert r*gcd(z, j+n*R) == z
                if j*n == 0:
                    assert r*gcd(z, j+n) == z
            ranks(z, n*R-40, 80)
            count += 1
    print("Denominator windows, nonprimitive steps", count, nonprimitive)
    assert nonprimitive > 0

    # Force four distinct primes into one block after reducing out q².
    factors = [2**19, 3**12, 5**8, 7**7]
    z, t = 1, 0
    for i, b in enumerate(factors):
        t += z*((-i-t)*pow(z, -1, b) % b)
        z *= b
    q = 60
    m = z*q*q
    assert all(m//gcd(m, (i+t)*q*q) <= z//b for i, b in enumerate(factors))
    ranks(z, t, 3)
    print("Constructed four divisors at reduced modulus", z)


def nines():
    # Analog of ../heavy-nine/check.py at and near the new R/H boundary.
    # Verify outcomes by modular powers, also at signed positions.
    trials, worst = 0, 0
    outside = 0
    signs = set()
    for H in (7, 11, 13, 49, 77, 91, 703, 10559):
        for R in (7000*H, 7000*H+2, 3**17, 2**27):
            m = 9*R*H
            b = m+1
            D, C = 2*m**3, 216*m*m*H*H
            assert 512*C <= D
            for e in (-1, 1):
                for j in range(1, gcd(2,R)*H+1):
                    y = e+(3*R//gcd(R,2))*j
                    if not 0 < y < 3*R*H or (2*y**3-2*e) % (3*R*H):
                        continue
                    X = (3*y)**3
                    A, t = divmod(2*X-54*e, 9*m)
                    if R % 2 == 0 and X % 2 == 0:
                        # The doubled equation alone allows a second gcd.
                        assert t == 0 and gcd((3*y)**2,m) > 9
                        outside += 1
                        continue
                    assert t == 0 and gcd((3*y)**2, m) == 9 and R*A % 2 == 0
                    signs.add((e, A % 2))
                    for a in (2, -(m//10), m*m, -m*m-43):
                        k = a+(-(3*e*(2*a+2*R-1)+A)*e*pow(6,-1,H)) % H

                        def phase(i):
                            l = k+2*H*i
                            return e*b*X*(m*m*l*(l-1)+2*m*l+2)

                        def digit(l):
                            return b*(pow(b,l,m**3)*X % m**3)//m**3

                        w = phase(1)-phase(0)
                        n = ((D//16-w) % D)//C+1
                        i = next(i for i in range(n, n+17) if 0 < 8*(phase(i) % D) <= D)
                        l = k+2*H*i
                        assert i*C <= 2*D and a <= l < l+2*R and 20*(l+2*R-a) < m
                        assert digit(l) == digit(l+2*R) == (e*phase(i)//D) % b
                        trials += 1
                        worst = max(worst, i-n)
    assert len(signs) == 4
    assert outside
    print("Rejected parity controls", outside)
    print("Nine collisions, largest extra offset", trials, worst)


if __name__ == "__main__":
    blocks()
    nines()
