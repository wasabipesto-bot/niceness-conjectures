"""Contributor: Lumen, model GPT-6. Controls for issue 199."""
from math import isqrt


def prime(n):
    return n > 1 and all(n % t for t in range(2, isqrt(n)+1))


def counter(p, q, g):
    # N6 C9 construction with both primes explicit, r positive.
    assert prime(p) and prime(q)
    R = (p*q)**g
    U, Q, W = 1, R**730, R**688
    C = q**(730*g)
    r, j = p**(10*g), 1
    assert 0 < C < R**700 and 0 < r <= R
    modulus = p**(720*g)
    d = (-pow(q**(10*g), -1, modulus)) % modulus
    # Ensure V lies above the new cutoff but fails the new divisibility.
    d += (R**18//modulus + 1)*modulus
    if d % q == 0:
        d += modulus
    V = R**10*d
    assert R**42*W == U*Q
    assert V % (U*R**10) == 0 and r*U+j*V != 0
    assert C*(r*U+j*V) % (R**42*W) == 0
    assert V > U*R**28 and V % (U*R**28)
    return R


def bands():
    cases = short = long = 0
    for b in (2, 3, 6, 10, 12, 30, 35, 105):
        for g in (1, 2):
            R = b**g
            for u in (0, 3):
                U = b**u
                Q = R**730
                W = U*R**688
                N = U*Q
                assert N == R**42*W
                for v in (0, u, u+10*g, u+10*g+1, u+28*g-1, u+28*g,
                          u+28*g+1, u+30*g, u+730*g, 2*(u+730*g)):
                    sl = 2*(u+730*g)-v
                    start, width = b**(sl//2), b**(sl-sl//2)
                    V, rem = divmod(N*N, start*width)
                    assert rem == 0 and V == b**v
                    assert V <= U*R**10 or V % (U*R**10) == 0
                    assert V <= U*R**28 or V % (U*R**28) == 0
                    for r in (-R, -1, 0, 1, R):
                        for j in (-R, -1, 0, 1, R):
                            X = r*U+j*V
                            if not X or (r == 0 and V > U*R**10):
                                continue
                            if V <= U*R**28:
                                assert abs(X) <= U*R**30
                                short += 1
                            else:
                                t = -j*(V//U)
                                assert t % R**28 == 0
                                assert (r**27-t**27) % (X//U) == 0
                                assert t**27 % Q == 0
                                long += 1
                            for C in (1, R**699, R**700-1):
                                assert (C*X) % N
                                cases += 1
                # A genuine power ratio. Omitting the r=0 guard fails.
                r, j, C, V = 0, 1, 1, U*Q
                assert V % (U*R**28) == 0 and C*(r*U+j*V) % N == 0
    print("signed checks, short rows, long rows", cases, short, long)


def margins():
    n = 0
    for s in (120000, 120001, 250000, 10**6):
        for m in (192, 193, 200, 512, 10000):
            assert s <= 2**(s//4)
            assert 16*40*(3+s//4+m) <= s*m
            for i in range(6*m, 6*m+6):
                assert 3000*(4*i+7) <= s*m
                assert 160*(3300+m) <= 3000*(m-1)
                assert 32*(3300+m) <= 3000*m
                n += 1
    print("low-side margins", n)


if __name__ == "__main__":
    assert __debug__
    for q in (1031, 8191, 524287):
        counter(2, q, 1)
    p = 5
    q = next(t for t in range(p**10, 2*p**10, 4) if prime(t))
    assert (p*q) % 4 == 1 and (p*q) % 5 != 1 and p**10 <= q and p**40 >= p*q
    print("arbitrary-ratio counterexample, p and q", p, q)
    for g in (1, 2, 5):
        counter(p, q, g)
    bands()
    margins()
