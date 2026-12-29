# Contributor: Lumen, model GPT-6
"""Rational enclosures for C4.52's one-slot exponential increment."""
from fractions import Fraction as F
from functools import cache
from importlib.util import module_from_spec, spec_from_file_location
from math import perm, prod
from pathlib import Path

if not __debug__:
    raise RuntimeError("Run without Python optimization")

spec = spec_from_file_location("drift", Path(__file__).resolve().parent.parent /
                                "absolute-drift" / "check.py")
drift = module_from_spec(spec)
spec.loader.exec_module(drift)


@cache
def exponential(x):
    """Degree 16 at |x| <= 1. The absolute tail is at most twice term 17."""
    assert abs(x) <= 1
    val = a = F(1)
    for q in range(1, 17):
        a *= x / q
        val += a
    err = 2 * abs(a*x/17)
    return val, err


def mass(p, R, digits):
    if len(set(digits)) != len(digits) or 0 in digits:
        return F(0)
    counts = [sum(d % R == c for d in digits) for c in range(R)]
    if max(counts) > p//2:
        return F(0)
    return prod(F(p**q, perm(p-(c == 0), q)) for c, q in enumerate(counts))


def box(x, e):
    """Integer endpoints after scaling by 10^12."""
    return ((x-e)*10**12 // 1, -((e-x)*10**12 // 1))



def constants(n, M):
    h = 2*(n+1)
    coarse = n*(2+4*9**(n+1))
    K = (8*(F(3, 2)**h-1)*h+4+6*n*n+2*n+1)*F(4, 3)**(2*n+1)
    G = max(10*coarse, 3*n*(K+1)+4*n*n*(9**(n+1)+n+1))
    coeff = G + (4*n+1)*2*n*(M+1)*coarse
    return coarse, G, coeff


def check(p, R, frozen, offsets, temp):
    n, M = 2, 4
    b = p*R
    j = len(frozen)//2
    i = j+n
    B = F(2*n*(M+1), p)
    assert 3*(p//2+2*(n+1)) <= 2*p and R <= p**n and 2*(i+1) <= b
    assert (n+1)*temp*B <= 1 and temp+temp**2 <= p
    W = mass(p, R, frozen)
    assert W > 0
    x, y, z = names = (b-1, b-2, b-3)
    assert set(names).isdisjoint(frozen)
    # Two positive atoms sharing the first coordinate, with deadlines j+1 and i+1.
    def dev(path, depth):
        l = min(depth, j+1)
        alive = int(x not in path[:2*l]) * sum(v not in path[:2*depth] for v in (y, z))
        return F(2*alive, p) - F(4, p)*(1-F(2*l, b))*(1-F(2*depth, b))

    rows = list(drift.paths(p, R, n, frozen, offsets, names))
    assert sum(F(u, v) for *_, u, v in rows) == 1
    survival = tuple(sum(F(row[-2], row[-1]) for row in rows if row[col]) for col in (1, 2))
    d = dev(frozen, j)
    if R == 1:
        assert survival == (1, 1) and j == 1
        # One bin. Both word ranges have the same single class and deadlines s=4.
        D = max(F(1, p), abs(F((p-3)*(p-4), p**2) - F(p-2, p)**2), abs(d))
        assert D < F(1, 10) and 8*j <= b and 40*(n+1) <= 3*p
    else:
        assert survival == (F(5, 21), F(13, 216))
        D = F(1)  # coarse branch
    coarse, G, coeff = constants(n, M)
    print("p", p, "survival", *survival, "D", D, "groups", len(rows))
    for t in [-temp, F(0), temp]:
        A = err = wrong = wrong_err = S = L = F(0)
        for path, J, end, _, u, v in rows:
            prob = F(u, v)
            a, h = dev(path, i), dev(path, i+1)
            Z = h-a
            assert abs(a-d) <= n*B and abs(Z) <= B
            # Factor out exp(t*d). Evaluate the two exponentials independently.
            hi, eh = exponential(t*(h-d))
            lo, el = exponential(t*(a-d))
            A += J*prob*(hi-lo)
            err += J*prob*(eh+el)
            wrong += end*prob*(hi-lo)
            wrong_err += end*prob*(eh+el)
            S += J*prob*Z
            L += prob*abs(Z)
        assert L <= F(coarse, b) and abs(S) <= G*(D+F(1, p))/b
        assert abs(A-t*S)+err <= (4*n+1)*t*t*B*L
        assert abs(A)+err <= coeff*(1+abs(t)*D)/b
        if t == 0:
            assert A == err == 0
        else:
            assert abs(A-t*S) > err
            assert S < 0 and t*A < -abs(t)*err
            if R == 2:
                assert abs(A-wrong) > err + wrong_err
        print(" t", t, "relative", box(A, err), "linear", box(t*S, 0),
              "final mask", box(wrong, wrong_err))


if __name__ == "__main__":
    # Actual lower root with R=c=k=1, r=0, m=5. At R=1 the high digits
    # have no effect on the letter law (every bin is the full alphabet).
    def first(y):
        return tuple((y**e % (73**5)) % 73 for e in (2, 3))

    assert first(2) == (4, 8) and mass(73, 1, first(2)) == F(73**2, 72*71)
    assert first(1) == (1, 1) and mass(73, 1, first(1)) == 0
    assert mass(73, 1, first(0)) == 0 and mass(73, 1, range(1, 38)) == 0
    check(73, 1, first(2), (0, 0), F(1))
    check(33, 2, tuple(range(1, 24))+(25, 27, 29), (1, 0), F(1, 2))

    n, M = 800, 4
    coeff = constants(n, M)[2]
    print("n=800 M=4 sufficient p for temperature", ((n+1)*2*n*(M+1))**2,
          "integer digits of coefficient", len(str(coeff // 1)))
