"""Contributor: Lumen, model GPT-6. Exact branch, mask and surplus checks."""
from fractions import Fraction as Q
from math import ceil, floor


def depth(a):
    return Q(31, 100)+Q(3, 10)/a


def rate(a):
    return Q(2, 5)+Q(19, 50)*a


def margins():
    T, b = 60000, (32*60000**4)**5
    trials = 0
    for i in range(200, 301):
        a = Q(i, 300)
        for U in (ceil(depth(a)*b)-2, ceil(depth(a)*b), b):
            for D in (0, 1, 3*b//10):
                fast = rate(a)*(U-D)-Q(12*b, T)-64
                slow = rate(a)*D/a+Q(12*b, T)+Q(128, 5)
                assert fast-slow >= Q(6*b, 1000)
                trials += 1
    a = Q(2, 3)
    crude = rate(a)*(depth(a)-Q(3, 10))-Q(3, 10)
    assert crude == Q(1, 1875) < Q(6, 1000)
    print(f"{trials} exact margins, full slow charge leaves only {crude} before errors")


def curved(p, s, refs):
    # t0 is inside the parent, not necessarily its left endpoint.
    b = B = 10000
    m, eps = b*B, Q(16, B)
    first = second = missing = count = 0
    for t0 in refs:
        a = Q(s, p)*t0**(s-p)
        P = floor(B*t0**p)
        # Exact slope range lies in [a-eps,a+eps] and in [2/3,1].
        lo, hi = max(a-eps, Q(2, 3)), min(a+eps, 1)
        inv = (lambda c: Q(2, 3)*c) if p == 2 else (lambda c: Q(2, 3)/c)
        assert min(inv(lo), inv(hi))**p <= Q(P, B)
        assert Q(P+1, B) <= max(inv(lo), inv(hi))**p
        left = 1-a*depth(a)-2*eps
        right = 1-a*(1-depth(a))+2*eps
        assert left+1-right == rate(a)-4*eps
        assert depth(lo) <= depth(a)+eps
        d = depth(a)+eps
        verdict = []
        for r in range(0, b, 17):
            k = b*P+r

            def height_power(offset):
                return m**p * ((k+offset)/Q(m))**s

            y = height_power(0)
            j, top = 0, m
            while top-j > 1:
                mid = (top+j)//2
                if mid**p <= y:
                    j = mid
                else:
                    top = mid
            assert j**p <= y < (j+1)**p
            if y <= (j+left)**p:
                assert height_power(d) <= (j+1)**p
                first += 1
                verdict.append(1)
            elif y >= (j+right)**p:
                assert height_power(1-d) >= (j+1)**p
                assert height_power(1) <= (j+2)**p
                second += 1
                verdict.append(1)
            else:
                missing += 1
                verdict.append(0)
        n = len(verdict)
        for D in (set(), set(range(n)), set(range(0, n, 4)), {0, n-1}):
            for u, v in ((0, n), (1, n-1), (0, 0), (n-1, n)):
                gains = sum(verdict[i] for i in range(u, v) if i not in D)
                assert gains == sum(verdict[u:v])-sum(verdict[i] for i in D if u <= i < v)
                assert v-u-len(D) <= sum(i not in D for i in range(u, v))
                count += 1
    assert first and second and missing
    print(f"fast t^{p}, first {first}, second {second}, gap {missing}, mask checks {count}")


if __name__ == "__main__":
    margins()
    curved(2, 3, [Q(i, 100) for i in (51, 55, 60, 65)])
    curved(3, 2, [Q(i, 100) for i in (70, 75, 80, 90, 99)])
