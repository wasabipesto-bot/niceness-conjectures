"""Arithmetic checks for PROOF.md. The uniform bounds use rational numbers."""
from decimal import Decimal as D, localcontext, ROUND_CEILING
from fractions import Fraction as F
from math import factorial


def uniform():
    # 0.693 < log(2) < 0.7 by the arctanh series at 1/3.
    z = F(1, 3)
    partial = sum(2*z**k/k for k in (1, 3, 5))
    assert F(693, 1000) < partial < partial+2*z**7/(7*(1-z*z)) < F(7, 10)
    e0 = sum(F(1, factorial(i)) for i in range(10))
    e1 = e0 + F(11, 10*factorial(10))
    assert e0*F(9, 100) > F(24, 100)
    assert 4*e1**2 < 30
    assert 1/F(693, 1000)+F(1, 69) < F(147, 100)
    assert 2**100 > 196**2 * 70**5
    assert F(70, 69) < F(102, 100)
    assert 4*F(102, 100) < 30 and 2 < 69
    lam = (161 + F(161+53+4, 69))*F(147, 100)
    kap = 26*(3+F(3+1, 69))+F(1, 69)
    assert 6*lam+2*kap/69+F(13, 69**2) < 1500
    assert 1500*31 < 196*256
    assert 1500*4*F(102, 100) < 6200
    assert (256*1000)**2*70 < 2**100
    assert 6200**4 * 70**9 < 3**4 * 2**100
    assert 4*F(102, 100)*256 < 33**2
    assert 31 < F(24, 100)*2**50 and F(15, 100)*2**25 > 1
    assert F(4928, 100)/14 < 2**5 and 5*e1*32**2 < 2**200
    assert 30*F(693, 1000) > 1
    assert (2*10*e1/F(3, 10)) < (2**100)**13
    assert (F(3048, 1000)*14
            + (4+(F(634, 100)+F(66, 30))/3)/2**25) < 44
    assert 2+F(2, 2**100) <= 3 and 5*3*e1 < 2**100
    assert F(403, 100) / 90 < F(5, 100)
    assert F(403, 100) / F(9, 100) / F(95, 100) < 50
    assert 50*256 < 2**25
    assert 44+F(6, 2**25)+F(4, 10)*36/F(3, 10)+1 < 100
    print("uniform rational comparisons passed")


def sample(base):
    # Supplemental high precision spot checks, not needed for the proof.
    b = D(base)
    t = b.ln()
    root = b.sqrt()
    e = D(1).exp()
    u = (t**3/b).sqrt().sqrt()
    omega = 1/(14*u)
    ceil = lambda x: int(x.to_integral_value(rounding=ROUND_CEILING))
    q = 2*ceil(15*omega**2)
    r = ceil(t)
    ell1 = base.bit_length()
    L = (base+3)//5
    assert base % 5 != 1 and b <= 5*L <= b+3
    assert 4*r < q and q <= 31*omega**2 and q >= 4*e**2*omega**2
    assert q*t >= (5*e*(q+1)**2).ln()+q*(D("49.28")*omega*root).ln()
    assert q <= D(".24")*b and omega <= D(".15")*root
    sizes = []
    for a in (q, 4*r):
        j = ceil(a*t)
        lam = (161*j+53*a+4)*ell1
        kap = 26*(3*j+a)+1
        eta = 6*lam+2*kap+13
        size = 5*(L-2)-2*kap-2-6*lam
        assert j >= e**2*a and j >= a*t
        assert 3*lam+kap+2 <= L
        assert base-eta <= size <= base and eta <= 1500*a*t**2
        sizes.append((size, eta))
    (g, eta), (w, xi) = sizes
    assert g <= w <= b and 0 <= w-g <= eta
    assert xi <= 6200*t**3 and eta <= 256*(b*t).sqrt() <= b/1000
    assert (2*D(r*eta).sqrt()+xi)/root <= 36*u
    assert 50*eta/b <= u
    return 100*u


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Assertions must be enabled.")
    uniform()
    with localcontext() as ctx:
        ctx.prec = 220
        bases = [2**k+i for k in (100, 101, 120, 175, 250, 500, 700, 1024)
                 for i in range(5) if (2**k+i) % 5 != 1]
        bounds = [sample(b) for b in bases]
        assert max(bounds) < D("0.000072")
        print(len(bases), "parameter checks, first bound", format(bounds[0], ".10f"))
