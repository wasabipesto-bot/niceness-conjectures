"""Contributor: Lumen, model GPT-6. Integer tests for the two reciprocal power grids."""
from collections import defaultdict
from fractions import Fraction as F
from math import ceil, floor


def trials(b, f, s, a, c):
    m = b*b
    rows = defaultdict(list)
    ties = first = later = 0

    # Compare Y(k+i/d) to L. Both sides nonnegative, raise to the power f.
    def cmp(k, i, d, L):
        return m**f * (k*d+i)**s - L**f * (m*d)**s

    for k in range(ceil(m*a**f), floor(m*c**f)):
        l, top = 0, m
        while top-l > 1:
            mid = (l+top)//2
            if cmp(k, 0, 1, mid) < 0:
                top = mid
            else:
                l = mid
        assert cmp(k, 0, 1, l) >= 0 > cmp(k, 0, 1, l+1)
        P, r = divmod(k, b)
        Q = l//b
        if 8*min(P, Q) < b or cmp(k, 1, 1, b*(Q+1)) > 0:
            continue
        ties += cmp(k, 0, 1, l) == 0
        # A sufficient sample only. Throughout the band d(a) <= 19/25.
        if cmp(k, 19, 25, l+1) <= 0:
            first += 1
            L = l
        elif cmp(k, 6, 25, l+1) >= 0:
            assert cmp(k, 1, 1, l+2) <= 0
            later += 1
            L = l+1
        else:
            continue
        t = L-b*Q
        assert 0 <= t < b and b*P+r == k
        # Inverse graph G. For [L,L+1] to support this child it suffices
        # that min(k+1,G(L+1))-max(k,G(L)) >= 19/25.
        if L == l:
            assert cmp(k, 0, 1, L) >= 0 and cmp(k, 19, 25, L+1) <= 0
        else:
            assert cmp(k, 6, 25, L) >= 0 and cmp(k, 1, 1, L+1) <= 0
        rows[P, Q].append((r, t))

    clipped = checks = rejected = 0
    for (P, Q), pairs in rows.items():
        assert all(r < x and t < y for (r, t), (x, y) in zip(pairs, pairs[1:]))
        for D in (set(), {0}, set(range(b//4)), set(range(0, b, 4)), set(range(b))):
            lost = [(r, t) for r, t in pairs if r not in D and t in D]
            assert len(lost) == len({t for _, t in lost}) <= len(D)
            checks += 1
            rejected += len(lost)
            for r, t in lost:
                # Cut from first to last sampled unit in this parent.
                # A full-row hit can fail inward rounding at either end.
                k0, k1 = b*P+pairs[0][0], b*P+pairs[-1][0]
                clipped += int(cmp(k0, 0, 1, b*Q+t) > 0 or cmp(k1, 1, 1, b*Q+t+1) < 0)
    assert ties and first and later and clipped
    print(f"fast t^{f}, {first} first, {later} later, {ties} boundary starts")
    print(f"{checks} masks, {rejected} rejections, {clipped} missed by inward rounding")


if __name__ == "__main__":
    trials(216, 2, 3, F(1, 2), F(2, 3))
    trials(216, 3, 2, F(2, 3), F(199, 200))
