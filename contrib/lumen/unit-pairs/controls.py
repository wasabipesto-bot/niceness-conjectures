"""Contributor: Lumen, model GPT-6. Exact row count and direct label controls."""
from collections import Counter
from math import gcd

counts = Counter()


def exercise(h, Z, y, lo):
    # Prescribe the local root y, then realize it just above the cutoff.
    N = (lo+h-1)//h
    N += (y-Z-N) % h
    if gcd(N, Z) != 1:
        N += h
    x = Z+N
    m = N*h
    assert m//gcd(m, x-Z) == h and 1 <= x < m and gcd(x, m) == 1
    X = x**3
    A, rem = divmod(X-Z**3, m)
    assert not rem
    w = abs(Z)**3*h*h
    j = (m+w)//(2*w)
    assert 493*m <= 1000*w*j <= 507*m
    assert 625*2*(m+1)*abs(Z)**3 <= 154*h*m

    def cube(k):
        return (m+1)*(X*pow(m+1, k, m**3) % m**3)//m**3

    for l in (-1, 1):
        k = next(k for k in range(2, h+2)
                 if (X*(l*(2*k+2*N)-1)+2*A) % h == 0)
        matches = 0
        for n in (0, 1, j, j+1):
            p = k+n*h
            q = p+2*N
            assert 2 <= p < q <= m//10-5
            matches += cube(l*p) == cube(l*q)
        assert matches
        counts["ends"] += 1
        counts[f"{matches} hits"] += 1


def count(z, start, stop):
    rows = bits = 0
    for h in range(start, stop+1):
        roots = [x for x in range(h) if gcd(x, h) == 1 and (x*x+x*z+z*z) % h == 0]
        if not roots:
            continue
        assert h % 2 and all(gcd(x+z, h) == 1 for x in roots)
        units = sum(gcd(a, h) == 1 for a in range(h))
        lifts = sum(gcd(n, z*z) == 1 for n in range(z*z*h))
        block = 4*units*len(roots)*lifts
        rows += block
        bits += block*h
        for x in roots:
            for lo in (16000000, 10**9, 10**21):
                for sign in (-1, 1):
                    exercise(h, sign*z, sign*x, lo)
    print(z, rows, bits)
    return rows, bits


if __name__ == "__main__":
    a, b = count(1, 101, 231)
    c, d = count(2, 65, 159)
    print("removed", a+c, b+d)
    print("retained", 68027880-a-c, 4657183832-b-d)
    print(counts)
