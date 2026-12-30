# Contributor: Lumen, model GPT-6
"""Exact arithmetic controls for #263. Synthetic lists and histories."""
from fractions import Fraction as F
from itertools import product


# log 2 = 2 atanh(1/3). Bound the remaining terms geometrically.
lo = 2*(F(1, 3) + F(1, 81))
hi = lo + F(2, 5)*F(1, 3)**5/(1-F(1, 9))


def V(row, k, size):
    # size counts both signs together. Time k log 2.
    assert 2*len(row) <= size
    return size - 2*len(row) + sum(F(2)**(k*x) + F(2)**(-k*x) for x in row)


def charge():
    cases = 0
    for row in [(0,), (-5,), (-3, 1), (-1, 4, 4), (-1, 1, 0, 2)]:
        D = max(abs(x) for x in row)
        for r, k, q in product((3, 10, 20), (0, 2, 4), (F(0), F(1, 2), F(1))):
            size = 2**r
            up = (1+q)*k
            assert up.denominator == 1
            a, b = V(row, k, size), V(row, int(up), size)
            assert F(2)**(k*D) <= a <= b
            if q == 0 or k == 0 or D == 0:
                assert a == b
            # (7), upper bound on LHS and lower bound on RHS
            assert q*k*hi*D*a <= q*(r*lo+1)*a + (b-a)
            # Point and averaged charge, including t = u and vanishing weights
            for t, w in product((0, k//2, k), (0, F(3, 5), F(7, 3))):
                lhs = q*w*(1+t*hi*D)*V(row, t, size)
                assert lhs <= q*(r*lo+2)*w*b + w*(b-a)
                cases += 1
    assert F(2)**(-2) < F(2)**(-1)  # one sign alone decreases
    a, b = [V((-10,), k, 2**20) for k in (1, 2)]
    assert 10*lo*a > (hi+1)*a + b-a  # log 2 omits the padded slots
    assert 10*hi*a <= (20*lo+1)*a + b-a
    print("weighted charge rows", cases, "one-sign and padding mutants detected")


def histories():
    count = 0
    for n, offset, steps in product((0, 1, 2, 7), (0, 3), (0, 1, 13)):
        h = n+1
        d = h+offset
        s = d+steps
        c = F(1, 50)
        U = F(3)
        A = [F(0)] + [U]*d
        B = [F(k, 100) for k in range(s)] + [F(0)]
        # Independent queue of the last n differences at d.
        pending = B[d-n:d]
        used = []
        for i in range(d, s):
            j = i-n
            refund = (pending + [B[i]])[0]
            assert j >= 1 and refund == B[j]
            used.append(j)
            W = A[i]+sum(pending)+1
            A.append(A[i]-B[i]+refund+c*(A[j]+1))
            pending = (pending + [B[i]])[1:]
            assert A[i+1]+sum(pending)+1 == W+c*(A[j]+1)
            if n:
                assert A[i]-B[i]-refund+c*(A[j]+1) < A[i+1]
                assert A[i]+B[i]+refund+c*(A[j]+1) > A[i+1]
                assert A[i]+B[i]-refund+c*(A[j]+1) != A[i+1]
                assert refund != B[j+1] and refund != B[j-1]
            count += 1
        assert used == list(range(d+1-h, s+1-h))
        for i in range(s+1):
            bank = sum(B[:i])-sum(B[:max(0, i+1-h)])
            assert bank == sum(B[max(i-n, 0):i]) and 0 <= B[i] <= A[i]
            assert A[i]+bank+1 <= (h*U+1)*(1+c)**i
        assert sum(pending) == bank
    print("exact recurrence steps", count, "lag and sign mutants detected")


def projection():
    # p=2, R=1, N=2. A possible E at i=3 exceeds 1/(2b).
    assert F(1, 3)**2 <= F(1, 8) and 2*F(1, 3) > F(1, 2)
    assert F(1, 4)**2 == F(1, 16) and 2*F(1, 4) == F(1, 2)
    for a in range(20):
        n = (a+1)*((a+1)**2+a+2)+a+10
        N = 1000*(a+1)
        d_min = 2000*(a+1)**2*(n+46)
        assert max(n+1, (a+2)*N) <= d_min
    assert max(801, 10*1000) <= 2000*9*846
    print("projection boundaries and schedule arithmetic checked")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O")
    charge()
    histories()
    projection()
