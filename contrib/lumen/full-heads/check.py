"""Contributor: Lumen, model GPT-6
Finite controls for the first level and the full family G reduction.
"""
from math import isqrt
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[3] / 'W3' / 'c4a'))
import pinned  # noqa: E402


def ceil_root(n, k):
    if not n:
        return 0
    if k == 2:
        return 1 + isqrt(n - 1)
    x = 1 << ((n.bit_length() + 2) // 3)
    while True:
        y = (2 * x + n // (x * x)) // 3
        if y >= x:
            break
        x = y
    assert x**3 <= n < (x + 1)**3
    return x + (x**3 < n)


def first(b):
    # Endpoints rounded inward on t-grid of mesh 1/m. Band cells cut
    # by endpoints are omitted. Bound cutoff from above on the whole cell.
    m = 600 * b**2
    used = {2: set(), 3: set()}
    for l, r, fast in [(m//2, 2*m//3, 2), (2*m//3, 199*m//200, 3)]:
        z = l
        while z < r:
            idx = {k: b*z**k // m**k for k in (2, 3)}
            end = min(ceil_root((idx[k]+1) * (m**k // b), k) for k in (2, 3))
            # The next true boundary falls in ((end-1)/m, end/m].
            assert end > z
            if z > l and end < r:
                if fast == 2:
                    # 1/a = 2/(3t) <= 2m/(3(z-1))
                    d, n = 3*(z-1), 2*m
                else:
                    # 1/a = 3t/2 <= 3end/(2m)
                    d, n = 2*m, 3*end
                if (100*d*b*((end-1)**fast-z**fast)
                        >= (31*d+30*n)*m**fast and idx[2] != idx[3]):
                    for k in (2, 3):
                        assert idx[k] not in used[k]
                        used[k].add(idx[k])
            z = end
    count = len(used[2])
    assert count == len(used[3]) and count > 3*b//5
    print('first', b, count, 'guaranteed after deletions', count - 3*b//5)


def family(P, Q):
    b = P*Q
    s = b//10
    B = b**s
    assert b % 10 == 0 and pinned.root_len(b) == 2*s
    # Exhaust all suffixes, then fix the most populated successful residue.
    groups = [[] for _ in range(b-1)]
    distinct = 0
    for eta in range(P**s):
        y = Q**s * eta
        E = pinned.E_list(b, y)
        if len(set(E)) != 2*s:
            continue
        distinct += 1
        W = pinned.join_window(b, 0, y)
        if set(E).isdisjoint(W):
            groups[y % (b-1)].append(y)
    Y = max(groups, key=len)
    assert Y
    y = Y[0]
    # Use all points in the relevant residue up to the stated sampling cap.
    M = P**(2*s)
    step = M * (b-1)
    x0 = M * (-y * pow(M, -1, b-1) % (b-1))
    x0 += ((B//2 - x0 + step - 1) // step) * step
    grid = range(x0, (199*B+199)//200, step)
    hop = (len(grid)+4095)//4096
    X = list(grid[::hop])
    assert X and pinned.join_input(b, X, Y)
    avoid = set(pinned.E_list(b, y) + pinned.join_window(b, 0, y))
    sufficient, actual, unequal = 0, 0, 0
    for x in X:
        a = pinned.digits(b, (x*B)**2)[::-1][:s]
        c = pinned.digits(b, (x*B)**3)[::-1][:s]
        D = pinned.D_list(b, x)
        assert len(a+c) == 2*s and set(D) <= set(a+c)
        assert pinned.in_A(b, x*B+y)
        assert pinned.join_window(b, x, y) == pinned.join_window(b, 0, y)
        ok = len(set(a+c)) == 2*s and avoid.isdisjoint(a+c)
        passes = pinned.join_passes(b, x, y)
        assert not ok or passes
        sufficient += ok
        actual += passes
        unequal += (D != a+c)
    print('G', P, Q, P**s, distinct, sum(map(len, groups)), len(Y),
          len(grid), hop, len(X), unequal, sufficient, actual)


if __name__ == '__main__':
    for radix in (1000, 10000, 100000):
        first(radix)
    for split in ((3, 20), (5, 16), (3, 40)):
        family(*split)
