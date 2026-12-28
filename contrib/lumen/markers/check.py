"""Contributor: Lumen, model GPT-6. Integer controls, no floating point."""
import sys
from fractions import Fraction as F
from itertools import product
from math import factorial, comb
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[3] / "W3" / "c4a"))
import pinned  # noqa: E402


def constants():
    # e^1.88 > 6 by the partial sum. Compare fifth powers to avoid logs.
    assert sum(F(188, 100)**i/factorial(i) for i in range(7)) > 6
    base = (F(77, 21)**2 * 6 * F(4, 5))
    fifth = base**5 * F(28, 100)**14 * F(80, 100)**40 / F(8, 100)**4
    assert fifth > 2**5
    assert 300 < 2**10
    assert 30000000 < 2**25 and 25 * 40000 < 10000000
    # Random deletions outside a prescribed set contained in the word.
    for z in range(3, 24):
        for n in range(1, z):
            for a in range(n+1):
                for r in range(1, z-n+1):
                    thin = F(comb(z-r, n), comb(z, n))
                    avoid = F(comb(z-n, r), comb(z-a, r))
                    assert thin/avoid == F(comb(z-a, r), comb(z, r))
    print("count and thinning inequalities passed")


def witness():
    b = 20
    X, Y = [283, 321], [135, 268]
    U, W, M = {1, 4, 5, 11, 12, 15, 18}, {0, 2, 6, 14, 17}, {12}
    assert U.isdisjoint(W) and pinned.join_input(b, X, Y)
    for i, j in product(range(2), repeat=2):
        x, y = X[i], Y[j]
        D, E = pinned.D_list(b, x), pinned.E_list(b, y)
        assert len(set(D)) == len(D) and len(set(E)) == len(E)
        assert set(E) <= U and set(D).isdisjoint(W)
        assert set(D) & U == (M if i else set())
        assert set(E) & M == (M if j else set())
        assert pinned.in_A(b, x*b**2+y)
        assert set(pinned.join_window(b, x, y)) <= W
        assert pinned.join_passes(b, x, y) == (i*j == 0)
    print("base 20 matrix", [[int(pinned.join_passes(b, x, y)) for y in Y] for x in X])


if __name__ == "__main__":
    constants()
    witness()
