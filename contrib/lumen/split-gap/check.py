"""Contributor: Lumen, model GPT-6. Exact controls for the first-level trim."""
from fractions import Fraction as F
from math import ceil, floor

S = F(2, 3)
L = (S - F(1, 1000))**2
R = (S + F(1, 1000))**3
M = F(2000, 2003)


def gap(B, p, left):
    # Square or cube the endpoint inequality, according to the orientation.
    if left:
        return F(9, 4)*F(p+1, B) <= M**2
    return S**3 <= M**3 * F(p, B)


def strip(x, y):
    return floor(y) - floor(x) + 1


def main():
    checked = removed = ties = controls = children = 0
    for B in [10000, 10003, 100000, 108000, 108005, 216000, 10**5 * 27,
              L.denominator, R.denominator, (700*10000**8)**2]:
        cost = (strip(B*L-1, B*S**2) + strip(B*S**3-1, B*R)
                + strip(F(B, 8)-1, F(B, 8)))
        assert cost * 200 <= B
        if B >= 100000:
            assert 1000*(M+F(16, B)) <= 999
        for left in (True, False):
            lo, hi = ((ceil(F(B, 4)), floor(B*S**2)) if left
                      else (ceil(B*S**3), floor(B*F(199, 200)**3)))
            edge = B*(L if left else R)
            start, stop = (lo, floor(edge)) if left else (ceil(edge), hi)
            assert lo <= start < stop <= hi
            assert gap(B, stop-1 if left else start, left)
            if edge.denominator == 1:
                ties += 1
                assert (stop if left else start) == edge
            if B % 27 == 0:
                controls += 1
                assert not gap(B, hi-1 if left else lo, left)
            if B <= 216000:
                for p in range(lo, hi):
                    keep = p+1 <= edge if left else p >= edge
                    assert keep == (start <= p < stop)
                    checked += 1
                    removed += not keep
                    if keep:
                        assert gap(B, p, left)
            for p in {start, stop-1}:
                for Q in {ceil(F(B, 8)), B-1}:
                    for b in (7, 32, B):
                        for i in {0, b//2, b-1}:
                            for s in {0, b//2, b-1}:
                                u, v = b*p+i, b*Q+s
                                assert min(u, v)*8 >= b*B and max(u, v) < b*B
                                assert (u+1 <= b*B*L if left else b*B*R <= u)
                                assert gap(b*B, u, left)
                                children += 1
        if B % 8:
            assert floor(F(B, 8))*8 < B < ceil(F(B, 8))*8
    assert ties >= 2 and controls and removed
    print(f"{checked} fast offsets, {removed} split removals, {ties} exact cutoffs")
    print(f"{controls} untrimmed failures, {children} child label checks")


if __name__ == "__main__":
    main()
