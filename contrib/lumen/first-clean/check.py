"""Contributor: Lumen, model GPT-6. Rational tests, including the curved endpoints."""
from fractions import Fraction as Q
from math import ceil, floor

half, cut, end = Q(1, 2), Q(2, 3), Q(199, 200)


def witnesses(b, m):
    # Sample rational left endpoints, keeping genuine boundaries of whole fast units.
    for j in range(ceil(m*half), ceil(m*end)):
        t = Q(j, m)
        left = t < cut
        u, v, p, a = ((half, cut, 2, 3*t/2) if left
                      else (cut, end, 3, 2/(3*t)))
        f, s = b*t**p, b*t**(5-p)
        k, l = floor(f), floor(s)
        if k < b*u**p or k+1 > b*v**p or (f != k and s != l):
            continue
        g = f + Q(31, 100) + Q(3, 10)/a
        if g > k+1:
            continue
        # The slow end raised to p is rational for both powers.
        top = b**p * (g/b)**(5-p)
        if top > (l+1)**p:
            continue
        assert g-f > half and top > (s+half)**p
        assert s >= 0 and top <= (b*v**(5-p))**p
        x, z = (f, s) if left else (s, f)
        assert x-z >= 1 and 0 <= floor(z) < floor(x) < b
        yield left, k, floor(x), floor(z), f == k, s == l, t == cut


def main():
    # Two half-open cells can meet at a grid line. Test the included side.
    for k in range(30):
        lo, mid, hi = Q(k)+Q(1, 5), Q(k+1), Q(k+1)+Q(3, 5)
        assert mid-lo > half and hi-mid > half and floor(mid) == floor(lo)+1
        assert floor(mid-Q(1, 100)) == floor(lo)
        # Failure control if both strict widths are relaxed to equality.
        assert floor(Q(k)) == floor(Q(k)+half) and k+half+half == mid
    total = tests = split = fast = slow = 0
    for b, m in ((10800, 180), (14400, 120), (27000, 300), (43200, 360),
                 (64000, 400), (108000, 600), (216000, 600), (1000000, 1000)):
        rows = list(witnesses(b, m))
        assert {r[0] for r in rows} == {False, True}
        assert len({r[:2] for r in rows}) == len(rows)
        assert all(l[2] < r[2] and l[3] < r[3] for l, r in zip(rows, rows[1:]))
        total += len(rows)
        split += sum(r[6] for r in rows)
        fast += sum(r[4] and not r[5] for r in rows)
        slow += sum(r[5] and not r[4] for r in rows)
        letters = sorted({d for r in rows for d in r[2:4]})
        sample = letters[::max(1, len(letters)//8)][:8]
        for mask in range(1 << len(sample)):
            bad = {d for j, d in enumerate(sample) if (mask >> j) & 1}
            lost = sum(r[2] in bad or r[3] in bad for r in rows)
            assert lost <= 2*len(bad)
            tests += 1
    assert split and fast and slow
    print("30 shared endpoints and 30 non-strict counterexamples")
    print(f"{total} curved witnesses, {fast} fast-only, {slow} slow-only, {split} at split")
    print(f"{tests} common forbidden masks, loss at most twice their size")


if __name__ == "__main__":
    main()
