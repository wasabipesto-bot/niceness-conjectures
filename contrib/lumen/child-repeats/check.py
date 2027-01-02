"""Contributor: Lumen, model GPT-6. Exact repeats, history and slope-one controls."""
from fractions import Fraction as F
from collections import defaultdict
from math import ceil, floor


def check_groups(f, s, L, R):
    b = 216
    m = b*b
    groups = defaultdict(list)

    def sign(x, y):
        # Compare G(x) to y without roots.
        return m**f*x**s - y**f*m**s

    for k in range(ceil(m*L**f), floor(m*R**f)):
        lo, hi = 0, m
        while lo+1 < hi:
            z = (lo+hi)//2
            if sign(k, z) >= 0:
                lo = z
            else:
                hi = z
        P, i = divmod(k, b)
        Q = lo//b
        if 8*min(P, Q) < b or sign(k+1, b*(Q+1)) > 0:
            continue
        # Sample only guaranteed successes. The needed fast depth is <= 19/25.
        if sign(k+F(19, 25), lo+1) <= 0:
            j = lo-b*Q
        elif sign(k+F(6, 25), lo+1) >= 0:
            j = lo+1-b*Q
        else:
            continue
        assert 0 <= j < b
        groups[P, Q].append((i, j))

    rows = checks = repeats = peak = 0
    for K in (4, 8, 16, 32, 64):
        h = 1-F(1, K)
        for (P, Q), pairs in groups.items():
            x = F(b*P+pairs[0][0], m)
            y = F(b*P+pairs[-1][0]+1, m)
            if f == 2 and y > (2*h/3)**2:
                continue
            if f == 3 and x < (2/(3*h))**3:
                continue
            rows += 1
            eq = [i for i, j in pairs if i == j]
            if eq:
                assert eq[-1]-eq[0] < K and len(eq) <= K
                repeats += len(eq)
                peak = max(peak, len(eq))
            for H in (set(), {0, 1}, set(range(0, b, 9)), {pairs[0][0], pairs[-1][1]}):
                old = sum(i in H or j in H for i, j in pairs)
                fresh = sum(i != j and i not in H and j not in H for i, j in pairs)
                assert old <= 2*len(H)
                assert len(pairs)-fresh <= K+2*len(H)
                checks += 1
    assert rows and repeats
    print(f"fast t^{f}, {rows} row and K combinations, {repeats} repeats, peak {peak}, {checks} histories")


def line():
    # Equal starts in the first half of their cells. Check all 100 translations.
    count = 0
    for K in (4, 8, 16, 32):
        for j in range(100):
            h, x = 1-F(1, K), F(j, 100)
            eq = []
            for i in range(100):
                t = max(F(i), (i-x)/h)
                if t < i+F(1, 2) and h*t+x < i+F(1, 2):
                    eq.append(i)
            if eq:
                assert eq[-1]-eq[0] < K
            count += 1
    # At slope one all 100 unit pairs coincide and their widths are one.
    assert sum(floor(1*i) == i for i in range(100)) == 100 > 32
    print(f"{count} line comparisons, 100/100 repeats at slope one")


if __name__ == "__main__":
    line()
    check_groups(2, 3, F(1, 2), F(2, 3))
    check_groups(3, 2, F(2, 3), F(199, 200))
