"""Uniform ledger with exact rational comparisons and symbolic exponents."""
from fractions import Fraction as F

checks = 0
H0 = 10**20


def cmp(c, a, d, b, strict=False):
    global checks
    # Sufficient for all H >= H0. Use the exact exponent gap up
    # to one unit, with both sides raised to its denominator.
    gap = min(F(b)-F(a), F(1))
    assert c > 0 and d > 0 and gap >= 0
    left = (F(c)/d)**gap.denominator
    right = H0**gap.numerator
    assert left < right if strict else left <= right, (c, a, d, b)
    checks += 1


def lt(c, a, d, b):
    cmp(c, a, d, b, True)


def run():
    # R(2)=4, R(K+1)/R(K)=(K+3)/K <= 5/2. T grows by 10^10.
    # log10(10 K) <= K by induction, K>=2.
    assert 100*4 <= H0 and 15*5 < H0 and 5 < 10**10
    assert 10*2 <= 10**2 and F(3, 2) < 10
    # 19K²-24K-28 = 19(K-2)²+52(K-2)
    assert 19*4-24*2-28 == 0 and 4*19-24 == 52
    # 4R+K <= 9K³/4 iff 27K²-8(K+1)(K+2)-12 >= 0
    assert (27-8, -8*3, -8*2-12) == (19, -24, -28)
    G = 10000
    assert 20*G >= 12000
    lt(7, -G, 4, -1)
    lt(24, -G, 3, -1)
    lt(52, 1-G, 1, -9990)
    lt(1, -9990, F(1, 6), -1)
    lt(1, 2, 1, G)
    lt(1, 1, 1, G-2)
    cmp(2_000_000, 0, 1, 1)
    cmp(4_000_001, 2, 1, 4)
    # Forcing 2 H^-4 through the conjugate exponent. Use 2^(99/101) <= 2.
    t = F(99, 101)
    lt(2, 1-4*t, F(1, 6), -2)
    for a in (4, 5, 142):
        cmp(1, 12*a, 1, G)
        lt(300, 23+3*a, 1, G)
    cmp(256, 1+3*4, 1, 22)
    cmp(16, 1+2*5, 1, 21)
    cmp(16, 1+2*142, 1, 569)
    cmp(8, 142, 1, 143)
    lt(4, 4*569+143, 1, G)
    cmp(3, 3*569+143, 1, 2000)
    # Fejer estimate in powers of V >= H0.
    a = 142
    cmp(2, 24*a, 1, G)
    cmp(1, 18*a, 1, G)
    cmp(4, -6, F(1, 4), 0)
    assert F(22, 7)**2/4*F(5, 4) < 4
    cmp(2, -4, 2, -2)
    assert 2*4 + F(22, 7)/2 + 2 < 12
    lt(4, 2000+22*a, 1, G)
    lt(2, 2000, 1, G)
    cmp(1, 2000-G, 2, -8*a)
    cmp(16, -2, F(1, 2), -1)
    cmp(1, -9990, F(1, 2), -141)
    # Projection including the missing mean and the Hölder term.
    alpha = F(101, 100)
    assert 1/alpha + F(1, 101) == 1
    lt(2, -141, F(1, 2), -140)
    cmp(4, 140*(alpha-1)+4*alpha, 1, 6)
    cmp(2, -140+6, F(1, 3), -132)
    cmp(1, -140*t+4, F(1, 3), -132)
    cmp(1, -140, F(1, 3), -132)
    cmp(2, 12, 1, 13)
    assert -132+13 == -119 and -119+8 <= 2*(-55)
    cmp(8, 23+6+4, 1, 34)
    cmp(3, 8-55, 1, -46)
    lt(1, -46, 1, -4)
    lt(6, 17-55, 1, -21-4)
    print(checks, "uniform comparisons passed plus scale and exponent identities.")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Assertions must be enabled.")
    run()
