"""Contributor: Lumen, model GPT-6. Small exact controls, Python 3.10+."""
from math import gcd


def check(b, i):
    p = b**i
    live = lost = grids = overlaps = pairs = joint = 0
    for R in range(p//b if i >= 2 else b):
        u = R % b
        w = R // b
        gx, gy = gcd(2*u, b), gcd(3*u*u, b)
        totals = [[0]*(2*i) for _ in range(2)]
        for t in range(b if i >= 2 else 1):
            r = R + t*(p//b)
            A, fx = divmod(r*r, p)
            B, fy = divmod(r**3, p)
            old = [v//(b**j) % b for j in range(i) for v in (r*r, r**3)]
            good = len(set(old)) == 2*i
            live += good
            xs, ys = [0]*b, [0]*b
            for z in range(b):
                s = r + p*z
                x, y = s*s//p % b, s**3//p % b
                assert x == (A+2*u*z) % b and y == (B+3*u*u*z) % b
                xs[x] += 1
                ys[y] += 1
                if x in old and y in old:
                    assert (2*B-3*u*A+3*u*x-2*y) % b == 0
                    joint += 1
                if good:
                    lost += (x == y or x in old or y in old)
            for j, d in enumerate(old):
                assert xs[d] == gx * ((A-d) % gx == 0)
                assert ys[d] == gy * ((B-d) % gy == 0)
                totals[0][j] += xs[d]
                totals[1][j] += ys[d]
            if i == 1:
                assert b*(2*B-3*u*A) == -u**3+3*u*fx-2*fy
            else:
                assert p*(2*B-3*u*A) == (2*R**3-3*u*R*R + 3*u*fx-2*fy +
                    p*(6*R*w*t + (6*R-3*u)*b**(i-2)*t*t + 2*b**(2*i-3)*t**3))
                for idx, d in enumerate(old):
                    a = idx//2
                    k = idx % 2+2
                    slope = (k*R**(k-1) if a == i-1 else 0)
                    assert d == (R**k//b**a+slope*t) % b
            # Count the necessary test even for nonsurviving parents.
            target = {(2*e-2*B) % b for e in old}
            overlaps += any(3*u*(d-A) % b in target for d in old)
            pairs += 1
        if i >= 2:
            for hits, g in zip(totals, (gx, gy)):
                for x in hits:
                    assert abs(x-b) <= g*g
                    grids += 1
    assert lost >= 2*i*live
    return pairs, grids, overlaps, joint, live, lost


if __name__ == "__main__":
    assert __debug__
    for i, hi in enumerate([120, 42, 20, 11], 1):
        v = [check(b, i) for b in range(3, hi+1)]
        print("level", i, "bases 3 to", hi,
              "parents, grids, possible-overlap parents, joint lifts, live, lost",
              tuple(map(sum, zip(*v))))
