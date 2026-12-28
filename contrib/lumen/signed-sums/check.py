"""Contributor: Lumen, model GPT-6. Small integer controls for #229."""
from fractions import Fraction
from itertools import product
from math import prod


def block(a):
    k = a+1
    t = (a+1)*k+a+2
    return (a+1)*t+a+10


def thresholds():
    # Use lower bounds at the boundary log p = 10000*N*D.
    # No real exponentials or construction of a prime of this size.
    assert block(9) == 1129
    for a, n, N in [(8, 800, 1)]+[(a, block(a), a+1) for a in range(101)]:
        D = (a+1)*(n+46)
        z = 10000*N*D
        i = 2*z//5  # deliberately use exp(x) >= x only
        assert z >= 204000*N and i >= 2000*N*D
        assert i//(100*N) >= 2*(n+1)+7
        if n == 800:
            assert i >= 160900
        if a == 9:
            assert i >= 2267000
        if n in (800, 1129):
            print("n, N, D, sufficient log p:", n, N, D, z)


def counts():
    cases = 0
    for p, a, n in product((5, 7, 11), range(4), (0, 1, 2, 40, 800, 1129)):
        for R in {1, p**a, max(1, p**a-1)}:
            b = p*R
            for s in {0, b//10, b}:
                count = 2*(R*(s+1)+R**n+R**(n+1)+b**40)
                assert count <= p**((a+1)*(n+46))
                cases += 1
    print("integer count comparisons:", cases)


def centers():
    cases = 0
    b = 10
    for i, arity in product(range(b//2+1), range(4)):
        for due in product(range(b+1), repeat=arity):
            for w in [Fraction(0), Fraction(3, 7), Fraction(1)]:
                u = w*prod(1-Fraction(2*min(i, d), b) for d in due)
                assert 0 <= u <= 1
                if min(due, default=i) >= i:
                    assert u == w*(1-Fraction(2*i, b))**arity
                cases += 1
    print("exact deadline center comparisons:", cases)


if __name__ == "__main__":
    thresholds()
    counts()
    centers()
