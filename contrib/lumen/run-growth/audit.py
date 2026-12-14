"""Exact sufficient comparisons for PROOF.md. All powers in the ledger are integral."""
from fractions import Fraction as F

H_MIN = 10**10
G = 10000
checks = 0


def bound(c, a, d, b, *, strict=False):
    """For all H >= H_MIN check c H^a <= d H^b, optionally with strict inequality."""
    global checks
    assert isinstance(a, int) and isinstance(b, int) and b >= a
    assert c > 0 and d > 0
    # Using at most one *integer* unit of slack suffices throughout.
    rhs = d * (H_MIN if b > a else 1)
    assert (c < rhs if strict else c <= rhs), (c, a, d, b, strict)
    checks += 1


def lt(c, a, d, b):
    bound(c, a, d, b, strict=True)


def scales():
    # For k=K-1, set y=K-2 >= 0. Coefficients in increasing powers of y.
    K, K2, K3 = (2, 1, 0, 0), (4, 4, 1, 0), (8, 12, 6, 1)
    for i, (k, k2, k3) in enumerate(zip(K, K2, K3)):
        one = int(i == 0)
        assert (k-one) + k2 + 2*one + 3*(k3+2*one) <= 5*k3
        # Total possible deletions plus number of intervals.
        assert 5*k2 + 7*k3 + 2*one + k2 + k3 + 4*one <= 20*k3
        assert 4*(20*k3 + 4*one) <= 3*30*k3
    # 4(z+1) <= 10^(z/4) for every integer z >= 240 by induction.
    z = 30*2**3
    assert (4*(z+1))**4 <= 10**z and F(z+2, z+1)**4 < 10
    assert 100*25 <= 10**(2*(z+1)) and 10+4*(1+10**(z+1)) <= 5*10**(z+1)
    assert 20*8 <= z <= 10**(4*(z+1)) and 4*(z+1) >= 10
    # m >= H^G. Deletion density <= H/H^G. Anchor piece condition:
    # 2t+11 <= (2H+11)m/H^G <= m/(4H), leaving at least 3m/(4H).
    bound(1, 1-G, 1, -9998)
    bound(13, 1-G, F(1, 4), -1)
    lt(1, -G, F(1, 4), -1)
    lt(1, 2, 1, G)
    lt(5, 1-G, 1, 0)  # some long run
    bound(3, 3, 1, 4)   # W(C)
    bound(1, -4, F(1, 4), -3)  # h0


def bins():
    # Use only L0 <= H, m,q >= H^G.
    for a in [4, 5, 142]:
        lt(20, 1-2*a, F(1, 8), -a)
        lt(40, 1+4*a-G, F(1, 8), -a)
        lt(4, -3*a, F(1, 8), -a)
        lt(12, 1+8*a-G, F(1, 8), -a)
        lt(2, 19*a, 1, G)
        lt(16, 2+5*a, 1, G)
        lt(18, 23+5*a, 1, G)
    bound(16, 1+5*4, 1, 22)
    # Exclusion for B and triple sums
    a, height = 142, 2000
    lt(4, height+15*a, 1, G)
    lt(2, height, 1, G)
    lt(2, height-G, 1, -a)
    r = 1+4*a
    assert r == 569 and 1+4*5 == 21
    bound(8, a, 1, 143)
    lt(4, 4*r+143, 1, G)
    bound(3, 3*r+143, 1, height)
    bound(1, 1-a, 1, -141)


def projection():
    eta = -140
    lt(2, -141, F(1, 2), eta)
    bound(2, 4, 1, 5)
    bound(4, eta+5, 1, -134)
    bound(2, 10, 1, 11)
    assert -134+11 == -123
    bound(1, -2, F(1, 2), -1)
    assert 5+2 == 7 and -123+4*2 <= 2*(-57)
    bound(4, 23+5+4, 1, 2*17)
    bound(3, 7-57, 1, -49)
    bound(1, -49, F(1, 2), -4)
    lt(6, 17-57, F(1, 2), -21-4)
    # Substitution into Chain.obstruction.
    assert 7*3 >= 21 and 2*3 >= 4 and 3*3 <= 49 and 10*3 <= 40


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Assertions must be enabled.")
    scales()
    bins()
    projection()
    print("Ledger passed,", checks, "power comparisons plus scale and exponent checks.")
