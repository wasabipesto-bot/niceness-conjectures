"""Contributor: Lumen, model GPT-6. Exact controls and residual regeneration."""
import re
from pathlib import Path


def label(m, x, power, sign, position):
    """Direct modular powering in the rational digit expansion."""
    q = m**power
    b = m + 1
    return b * (sign * x**power * pow(b, position, q) % q) // q


def hit(m, x, s, a, k):
    if s == 1:
        assert 1 <= a <= m // 10 - 4 and 2 <= k <= m // 10 - 5
    else:
        assert 3 <= a <= m // 10 - 2 and -(m // 10) <= k <= -1
    z = label(m, x, 2, s, s*a)
    assert z == label(m, x, 3, 1, k)
    return z


def affine(t):
    m = 8192*t
    assert hit(m, 2, 1, 2, 2) == 8
    assert hit(m, 2, -1, 6, -2) == 24
    for s, z in [(1, m-54), (-1, m-53)]:
        k = s*256*t
        assert all(label(m, m-2, 3, 1, k+i) == z for i in (-2, 6))
    assert hit(m, m//2+2, 1, 128*t, 768*t) == 2560*t+2
    assert hit(m, m//2+2, -1, 512*t+1, -512*t) == 1
    assert hit(m, m//2-2, 1, 384*t, 256*t) == 3584*t-2
    assert hit(m, m//2-2, -1, 384*t-4, -768*t-1) == 7680*t-14


def find(m, x, s):
    inv = pow(x*x//4, -1, m//4)
    for i in range(26):
        for h in range(2, 82):
            k = s*(m*i//256+h)
            z = label(m, x, 3, 1, k)
            for err in (0, 1, -1, 2, -2):
                a = ((z - s*(x*x//m) + err) % m // 4 * inv) % (m//4)
                if 3 <= a <= m//10-6 and label(m, x, 2, s, s*a) == z:
                    hit(m, x, s, a, k)
                    return a, k
    raise ValueError((m, x, s))


def regenerate():
    src = Path(__file__).with_name("Six.lean").read_text()
    rows = []
    for n in range(23, 29):
        m = 2 << n
        for sign in (1, -1):
            w = pow(3*sign, pow(3, -1, m//4), m//2)
            assert (w**3-3*sign) % (m//2) == 0
            rows.append([n, sign, w, *find(m, 2*w, 1), *find(m, 2*w, -1)])
    actual = [[int(d) for d in re.findall(r"-?\d+", line)]
              for line in src.splitlines() if "· exact check " in line]
    assert actual == rows


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("assertions required")
    for t in [*range(1, 501), *(2**(e-13) for e in range(24, 76))]:
        affine(t)
    regenerate()
    print("552 affine moduli, 8 collisions each. All 12 signed ledger rows regenerated.")
