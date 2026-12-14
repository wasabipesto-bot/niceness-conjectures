"""Check the exponent ledger in integer arithmetic, without constructing b.

Each pair (c,e) denotes an upper bound c*T^e. Negative powers are
allowed. For the endgame the same checks use H instead of T.
"""
from fractions import Fraction as F


T0 = 10**100
checks = 0


def sufficient(c, e, d, f, unit=1):
    # The base is at least T0. For gap a/b <= 1 compare (c/d)^b
    # with T0^a exactly. At larger gaps it suffices to check gap 1.
    assert c >= 0 and d > 0 and e <= f and unit > 0
    gap = min((F(f) - F(e)) * F(unit), F(1))
    return (F(c) / F(d)) ** gap.denominator <= T0 ** gap.numerator


def le(c, e, d, f, unit=1):
    global checks
    assert sufficient(c, e, d, f, unit), (c, e, d, f, unit)
    checks += 1


def ledger():
    # One quarter power pays for 10^25 and no more at T0.
    assert sufficient(10**25, 0, 1, 1, unit=F(1, 4))
    assert not sufficient(10**25 + 1, 0, 1, 1, unit=F(1, 4))
    assert not sufficient(10**51, -1, 1, F(-1, 2))
    assert not sufficient(2, 0, 1, 0)
    # 10^6 L0^2 <= T^(1/3), rising t by 1 costs < 2 on the left.
    assert (10**6*(10**8*100)**2)**3 <= T0
    assert 101**2 < 2*100**2 and 2**3 < 10
    # Local lemma. Use L0 <= A^(1/4)/100, m >= G^2*A^16.
    # Units in this paragraph are quarter powers of A.
    le(F(20, 100), 1-6, F(1, 5), -4, unit=F(1, 4))
    le(F(40, 100), 1+12-64, F(1, 20), -4, unit=F(1, 4))
    le(4, 24-32, F(1, 8), -4, unit=F(1, 4))
    le(F(12, 100), 24+1-64, F(1, 8), -4, unit=F(1, 4))
    le(2, 8+3+3, 1, 16)   # uniqueness, back to full powers
    le(4, 11, 1, 12)
    le(2, 4, 1, 5)
    # Accepted loss for an anchor. 100 L0^2 <= T^(1/3)/10^4.
    assert 50*50 <= 10**4 and 50*5 <= 10**4
    for run, cube_gcd, A in [(0, 1, 1), (43, 87, 44), (43, 2767, 44)]:
        assert 3*run+1 <= 3*A
        le(1, 2*cube_gcd+16*A, 1, 10**7)
    # Each end, then common denominator, one mixed piece, then all.
    q0, v0 = 87+12*44, 87+5*44
    q, v = 2*q0, q0+v0
    g = 3*v+1
    r, k = g+12*44, g+5*44
    B, C = q+r+1, max(q+k, r+v)+1
    D, Z = 2*B+v, r+B+v+1
    bound = max(Z+v, q+2*C, B+v+C)
    assert 64 < T0  # absorbs 3, 35 or 64 at each added unit
    assert (q0, v0, q, v, g, r, k) == (615, 307, 1230, 922, 2767, 3295, 2987)
    assert (B, C, D, Z, bound) == (4526, 4218, 9974, 8744, 9666)
    assert D+87 < 10**7 and bound+1 < 10000
    le(1, 0, F(1, 3), 10000)
    le(18, D+1, F(2, 3), 10000)
    le(53, -10**7, 1, -42*10000)
    le(65, -43, 1, -42)
    # Height choices for the two cases.
    assert 10**7 >= 850*10000
    assert 1+12 == 13 and 2*T0**6 < T0**13
    # Binary lemma in powers of H.
    le(1, 2+16*41, 1, 850)
    le(4, 13+1+12*41, 1, 850)
    rmax, zmax = 1+3*41, 8*41
    le(8, 4*rmax+zmax, 1, 850)
    le(4, rmax+7+zmax, 1, 850)  # the two cutoffs at h0
    le(16, -41, F(9, 10), -40)
    le(1, -42, F(1, 10), -40)
    le(2000, 1, 1, 2)
    assert 1+3*2 == 7
    le(80, 13+1, 1, 2*8)
    le(9, 2-39, 1, -36)
    le(3, 1-18, 1, -3)
    le(6, -10, F(1, 2), -9)
    print('height audit passed,', checks, 'power comparisons plus integer checks')


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('run with assertions enabled')
    ledger()
