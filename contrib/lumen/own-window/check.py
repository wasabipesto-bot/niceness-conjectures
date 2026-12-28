"""Contributor: Lumen, model GPT-6
Exact finite controls on window indexing, low blocks and differencing.
"""
from itertools import product
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[3] / "W3" / "c4a"))
import pinned  # noqa: E402


def words(p, Q):
    b = p*Q
    s = b//10
    assert b == 10*s and pinned.root_len(b) == 2*s
    counts = [0] * (s+1)
    for eta in range(p**s):
        y = Q**s * eta
        W = pinned.join_window(b, 0, y)
        assert W[::-1] == [b**(j+1) * eta**3 // p**(3*s) % b for j in range(s)]
        E = pinned.E_list(b, y)
        for i in range(1, s+1):
            for slot, k in enumerate((2, 3)):
                v = Q**i * (pow(Q, -i, p**i) * y**k % p**i)
                assert v == y**k % b**i
                assert v//b**(i-1) == E[slot*s + i-1]
        if len(set(E)) == 2*s and 0 not in E:
            for length in range(s+1):
                counts[length] += set(E).isdisjoint(W[:length])
    print("p Q s, counts by tested length", p, Q, s, counts)


def order(n, p):
    assert n
    v = 0
    while n % p == 0:
        n //= p
        v += 1
    return v


def modes():
    p, Q, m, s = 5, 6, 2, 4
    b = p*Q
    total = 0
    for digits in product(range(-2, 3), repeat=s):
        u = sum(k*b**j for j, k in enumerate(digits))
        if not any(digits):
            assert u == 0
            continue
        j = next(i for i, k in enumerate(digits) if k)
        assert order(u, p) == j
        for h in range(1, p**m):
            for t in range(-2, 3):
                R = 3*u*p**(s-m)*h*p**2 + p**(2*s+2)*t
                D = 3*s - order(R, p)
                assert D == 2*s+m-j-order(h, p)-2 and D > s-2
                total += 1
    print("coefficients", total)
    # Letting a single frequency equal p^2 breaks the strict separation.
    u, h = p**2*b**(s-1), p**(m-1)
    R = 3*u*p**(s-m)*h*p**2
    assert 3*s-order(R, p) == s-2
    assert R % p**(2*s+2) == 0
    print("out-of-range mode can be cancelled")


if __name__ == "__main__":
    words(3, 20)
    words(7, 10)
    modes()
