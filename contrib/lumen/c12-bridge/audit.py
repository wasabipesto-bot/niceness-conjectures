"""Uniform ledger. All exponents represent base ten, including fractional ones."""
from fractions import Fraction as F

checks = 0
N = 72000
loss = 12000


def lt(c, a, d, b):
    """Verify c 10^a < d 10^b using only rational powers cleared exactly."""
    global checks
    gap = F(b)-F(a)
    assert gap >= 0 and c > 0 and d > 0
    gap = min(gap, F(20))
    assert (F(c)/d)**gap.denominator < 10**gap.numerator, (c, a, d, b)
    checks += 1


def frequency():
    g, A = 2100, 10402
    assert 1000*g <= 30*N
    assert F(97, 100)-2*F(3, 8) >= F(21, 100)
    assert (10+4*(N+1))**1000 < 10**N
    assert F(10+4*(N+2), 10+4*(N+1))**1000 < 10
    # All variable powers decrease relative to the fixed thresholds.
    lt(5, -N*F(999, 1000), F(1, 8), -2*A)
    lt(64, -N*(F(3, 16)-F(1, 1000)), F(1, 2), -A)
    lt(64, g+2*A, 1, 22906)
    lt(64, g+2*12, 1, 2126)
    lt(2, 22906+g, 1, N)
    lt(4, 1929+22906+A, F(1, 2), N)
    lt(2, 22906+2100, F(1, 2), N)
    lt(4, 3*22906+2126, 1, N)
    lt(1, 2126, 1, N-17)


def heights():
    C = 2_000_000
    assert F(1, 400*C)**101 > F(2, 10**11)**99
    assert F(1, 40*C)**101 > F(2, 10**13)**99 * 10**(146*2)
    lt(3, -loss, 1, -146-13)
    lt(128*400, 22, 1, 28)
    lt(32*400, 33, 1, 38)
    lt(8, 145*3, 1, 218*2)
    for g, t, r in [(218, 247, 405), (581, 610, 768)]:
        lt(128, g+26, 1, t)
        lt(32, g+39+146, 1, r)
    assert 247+28 == 275 and max(247+38, 405+28) == 433
    lt(2*35, 145+433, 1, 581)
    lt(3, max(275+768, 610+433), 1, 1044)
    lt(9, 275+2*610+433, 1, 1929)
    lt(9, 2*610+2*433, 1, 2088)
    assert 2*1044 == 2088
    lt(3, 610+433+1044, 1, 2088)
    lt(64, 2088, 1, 2100)
    assert 1929+218 < N


def chain():
    alpha = F(101, 100)
    assert F(1, 101) + 1/alpha == 1
    # For all b-1 >= 10^72000: b <= 2m, hence margin and excess
    # together cost at most 10/m+6 delta per unit of m.
    lt(61, -N, 1, -loss)
    lt(16, -loss, F(1, 2), -145)
    lt(9, -loss, F(1, 20), -140)
    lt(12, -145, F(1, 20), -140)
    lt(9, -loss, F(1, 10), -10400)
    assert 2_000_000**101 < 10**700
    lt(2, (7-15*(2-alpha))/2, F(1, 2000), 0)
    lt(1, 7+15*(alpha-1)-10, F(1, 500), 0)
    assert 2*F(22, 7)*10 + 1 < 100
    # Exponents for numbers of blocks, p-norm, multiplier, cutoff,
    # W, tail, derivative, defect, respectively.
    for B, C, t, s, W, R, D, Q in [(1, 8, 28, 140, 10, -65, 20, -54),
                                    (1931, 1938, 1929, 10400, 2062, -4169, 1997, -2106)]:
        lt(2_000_001, B, 1, C)
        lt(3, 3*B-loss, 1, -6000)
        assert s+2 <= 10402 and C*alpha+(alpha-1)*s <= W
        assert C*alpha-(2-alpha)*s <= 2*R and W >= B
        lt(40, t+W, 1, 2*D)
        lt(3, W+R, F(1, 2), Q)
        lt(1, -3000, F(1, 2), Q)
        lt(3, W+Q, 1, -43)
        assert D+Q <= -34
    lt(6, -34, F(1, 2), -26)
    lt(1, -43, F(1, 2), -10)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Assertions must be enabled.")
    frequency()
    heights()
    chain()
    print(checks, "strict comparisons passed.")
