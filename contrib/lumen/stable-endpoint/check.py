"""Contributor: Lumen, model GPT-6

Exact rational controls for the endpoint argument, independent of Lean.
"""
from fractions import Fraction as Q
from itertools import product
from math import ceil, floor, prod


def letters(b, d, x):
    out = []
    for _ in range(d):
        x = b*(x % 1)
        out.append(floor(x))
    return tuple(out)


def changed(b, d, t, u):
    flags = []
    for p in (2, 3):
        before, after = t**p, u**p
        flag = letters(b, d, before) != letters(b, d, after)
        assert flag == (floor(b**d*before) != floor(b**d*after))
        flags.append(flag)
    return tuple(flags)


def axis(b, d, m, x):
    # Use b^(-1) as the toy value of b^(-gamma*d/2).
    B, R = b**m, b**(d-m)
    return min(abs((R*x) % 1-Q(j, B)) for j in range(B+1)) <= Q(1, B*b)


def strip(b, d, m, t):
    return tuple(axis(b, d, m, t**p) for p in (2, 3))


def controls():
    # The right endpoint lands exactly on a depth-four square boundary.
    t = Q(3, 4)-Q(1, 256)
    assert changed(2, 4, t, Q(3, 4))[0]
    assert not changed(2, 4, t, Q(3, 4)-Q(1, 65536))[0]
    assert strip(2, 4, 1, t)[0]
    assert strip(2, 4, 1, Q(1, 2)) == (True, True)
    # Exact width and wraparound at the last grid line.
    assert axis(3, 3, 1, Q(8, 81))
    assert not axis(3, 3, 1, Q(8, 81)-Q(1, 10000))
    x = Q(9, 13)
    assert floor(9*x**3) < floor(9*(x+Q(1, 729))**3)
    assert strip(3, 3, 1, x)[1] and changed(3, 3, x, x+Q(1, 729))[1]
    # Record both digit transitions in the shortened-exponent control.
    w = Q(142, 239)
    assert not any(strip(3, 3, 1, w))
    assert [letters(3, 3, u**p) for p in (2, 3) for u in (w, w+Q(1, 27))] == [
        (1, 0, 0), (1, 0, 1), (0, 1, 2), (0, 2, 0)]
    cases = sparse = shorter = carries = 0
    changed_slots = [0, 0]
    for b, d, shift, N in product((3, 4, 5, 7), (3, 4), (0, Q(-2, 3), Q(1, 2), 27),
                                  (Q(33), Q(239, 2), Q(257))):
        ts = [(j+shift)/N for j in range(ceil(N/2-shift), ceil(3*N/4-shift))]
        m = 1
        for s in (2*d, 2*d+1):
            cases += 1
            sparse += b**d > len(ts)
            bad, border = set(), set()
            for t in ts:
                u = t+Q(1, b**s)
                assert u <= 1
                flags = changed(b, d, t, u)
                inside = strip(b, d, m, t)
                if any(flags):
                    bad.add(t)
                if any(inside):
                    border.add(t)
                for v, p in enumerate((2, 3)):
                    assert not flags[v] or inside[v]
                    changed_slots[v] += flags[v]
                    carries += letters(b, d-1, t**p) != letters(b, d-1, u**p)
                assert not any(changed(b, d, t, (t+u)/2)) or t in bad
                if any(changed(b, d, t, t+Q(1, b**d))) and not any(inside):
                    if shorter == 0:
                        print("First shortened-step witness (b,d,t):", b, d, t)
                    shorter += 1
            for event in (set(ts), set(ts[::2]), bad, border, set(ts)-bad):
                assert len(event)-len(event-bad) <= len(bad) <= len(border)
    assert shorter and carries and all(changed_slots) and 0 < sparse < cases
    print(cases, "windows,", sparse, "sparse,", changed_slots, "slot changes,", carries, "carries")
    print("Shortened s=d fails containment:", shorter > 0)


def factors():
    count = 0
    for b in range(10, 121):
        for d in range(1, b//10+1):
            for n in range(ceil(Q(3*b, 4)), b+1):
                p = Q(prod(n-k for k in range(2*d)), b**(2*d))
                assert 1 >= p >= Q(1, 4**d)
                count += 1
    # With gamma=1/1000, b=Y^2000, bound pi^2 by 10.
    for eta in (Q(1), Q(1, 10), Q(1, 1000)):
        Y = 4+360/eta
        assert 90*4/Y < eta and 0 < 4/Y < 1
    print(count, "normalizers and three sufficient threshold checks")


if __name__ == "__main__":
    controls()
    factors()
