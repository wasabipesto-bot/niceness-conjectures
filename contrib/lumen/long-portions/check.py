"""Contributor: Lumen, model GPT-6. Exact rounding and nested power-grid controls."""
from fractions import Fraction as F
from math import ceil, floor


def check(f, s, left, right):
    parents = ties = exact = outside = children = 0
    for B, b in ((1000, 1000), (1728, 100), (512, 37), (216, 64)):
        for i in range(ceil(600*left), ceil(600*right)):
            t = F(i, 600)
            x, y = B*t**f, B*t**s
            P, Q = floor(x), floor(y)
            a = F(s, f)*t**(s-f)
            depth = F(31, 100)+F(3, 10)/a
            z = x+depth
            if min(P, Q)*8 < B or z > min(P+1, B*right**f):
                continue
            if B**f*(z/B)**s > (Q+1)**f:
                continue
            assert F(2, 3) <= a <= 1
            parents += 1
            X, Z = b*(x-P), b*(z-P)
            u, v = ceil(X), floor(Z)
            assert 0 <= u <= v <= b and v-u >= b*depth-2
            assert b*x <= b*P+u <= b*P+v <= b*z
            ties += X == u or Z == v
            exact += X == u and Z == v
            outside += floor(X) < X or ceil(Z) > Z
            m = b*B
            # Check the two extreme complete units and an interior one.
            for r in {u, v-1, (u+v)//2}:
                k = b*P+r
                assert x <= F(k, b) and F(k+1, b) <= z
                assert F(k, m) >= left**f and F(k+1, m) <= right**f
                # Compare the f-th powers of the slow heights exactly.
                def power(w):
                    assert F(w, m) == F(w, b)/B
                    return m**f * F(w, m)**s

                assert (b*Q)**f <= power(k) < power(k+1) <= (b*Q+b)**f
                lo, hi = b*Q, b*Q+b
                while hi-lo > 1:
                    h = (lo+hi)//2
                    if h**f <= power(k):
                        lo = h
                    else:
                        hi = h
                # A sufficient sample of child portions of length 19/25.
                e = k+F(19, 25)
                if power(e) > (lo+1)**f:
                    continue
                assert lo**f <= power(k) and power(e) <= (lo+1)**f
                assert x <= F(k, b) < e/b <= z and 0 <= lo-b*Q < b
                assert 0 <= r < b and k == b*P+r
                children += 1
    assert exact and ties > exact and outside and children
    print(f"fast t^{f}, {parents} parents, {ties} tied, {exact} exact at both ends, "
          f"{outside} outward failures, {children} sampled child portions")


if __name__ == "__main__":
    check(2, 3, F(1, 2), F(2, 3))
    check(3, 2, F(2, 3), F(199, 200))
