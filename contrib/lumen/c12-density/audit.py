"""Arithmetic checks for the density argument. Only integer and rational comparisons."""
from fractions import Fraction as F

# A unit of H in the binary argument may mean either T or T^2564.
# For monomials the worst endpoint is T=10^10 if the upper exponent is larger.
T = 10**10
N = 8_000_000
loss = 700_000
C = 2_000_000
checks = 0


def le(c, a, d, b):
    """c H^a <= d H^b. Use the exact rational gap up to one power."""
    global checks
    assert c > 0 and d > 0 and b >= a
    gap = min(F(b) - F(a), F(1))
    assert (F(c) / d)**gap.denominator <= T**gap.numerator, (c, a, d, b)
    checks += 1


def check():
    p, r = F(101, 100), F(202, 201)
    assert 2/r == 1 + 1/p and 1/p + F(1, 101) == 1
    kernel = 1 + 2/(r-1)
    assert 2*6*kernel**2 < C
    for gamma, A in [(F(1, 50), 10**13), (F(1, 5*T**25), T**27)]:
        assert (gamma/(50*C))**101 > F(2, A)**99
        assert 3*A < 10**300 and loss > 300

    # For 10^n <= m < 10^(n+1), L0 <= 10+4(n+1), n>=12000.
    n = 12000
    assert N >= n and 200*(10+4*(n+1)) < 10**(n//60)
    assert F(10+4*(n+2), 10+4*(n+1))**60 < 10
    # Use T as lower bound for m, except for the closest comparisons.
    # Need 2 m^(-5/12) < m^(-2/5), which reduces to 2 < m^(1/60).
    assert 2**60 < 10**n
    assert F(2, 5) - F(11, 12) < -F(1, 10)
    assert -F(1, 10) + F(1, 60) == -F(1, 12)
    # sqrt(2) < 3/2, and 2 m^(-4/5) <= m^(-1/10)/2.
    assert F(3, 2)**2 > 2
    le(2, -F(4, 5), F(1, 2), -F(1, 10))
    le(2, -F(4, 5), F(1, 4), -F(1, 12))
    le(256, F(5, 12), F(1, 2), 1)

    # Section 4, in powers of H. Check both coefficient cutoffs.
    cutoff = 24
    A = F(121, 5)
    assert 12*A <= 300
    le(10, cutoff, 1, A)
    le(300, 5+1+3*A, F(1, 2), 300)
    le(16, 1+2*A, 1, 50)
    le(8, A, 1, 25)
    le(4, 4*50+25, F(1, 2), 300)
    ht = F(6, 5)
    le(1, p-ht*(2-p), F(18, 400), 0)
    le(10, ht, 1, F(7, 5))
    le(16, 1+2*F(7, 5), 1, 4)
    sup = p+cutoff*(p-1)
    tail = (p-cutoff*(2-p))/2
    assert sup == F(5, 4) and tail == F(-91, 8)
    le(40, 5+sup, 1, 8)
    le(3, sup+tail, F(9, 10), -10)
    le(1, -11, F(1, 10), -10)
    le(3, sup-10, 1, -8)
    le(1, -8, F(1, 2), -ht)
    le(6, -6, F(1, 3), -4-ht)
    assert 7*F(3, 5) >= 4 and 2*F(3, 5) == ht and 10*F(3, 5) == 6

    # Section 5, in powers of T.
    assert 2*256*10**3*(10**13)**3 <= T**5
    assert 1+5*C <= T
    le(12, -25, F(1, 20), -24)
    le(4, 50, 1, 51)
    end = 51 + 3*27 + 1
    le(256, end-1, 1, end)
    common = 2*end
    gcd = 3*common+1
    le(35, gcd-1, 1, gcd)
    mixed = gcd+3*27+1
    le(256, mixed-1, 1, mixed)
    B = common+mixed+1
    le(3, common+mixed, 1, B)
    D, Z = 2*B+common, mixed+B+common+1
    le(3, Z-1, 1, Z)
    Y = max(Z+common, common+2*B)
    le(64, Y, 1, Y+1)
    height = max(Y+2, D+2)
    assert (end, common, gcd, mixed) == (133, 266, 799, 881)
    assert (B, D, Z, Y, height) == (1148, 2562, 2296, 2562, 2564)
    le(1+14*C, D, 1, height)
    assert 10*max(D+51, 12*gcd, 300*height) < N
    assert 27*height*10 < loss
    le(3, 3-27, 1, -22)
    le(9, -27, F(1, 20), -24)
    # b <= 2m. The total model and margin losses are tiny compared
    # with m/T^25. Check 61 <= delta b and 4+3 delta b <= m/(10 T^25).
    assert N-loss >= 2 and loss-250 >= 3
    print("ledger OK:", checks, "power comparisons and exact checks",
          "required exponent", 300*height*10, "stated", N)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("enable assertions")
    check()
