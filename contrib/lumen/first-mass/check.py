"""Contributor: Lumen, model GPT-6. Rational endpoint tests and numerical sum checks."""
from fractions import Fraction as F
from math import ceil, floor, fsum

pieces = ((F(1, 2), F(2, 3), 2, 3), (F(2, 3), F(199, 200), 3, 2))


def coefficient(l, r, p, d):
    return F(2, 5)*(r**p-l**p)+F(19, 50)*(r**d-l**d)


def main():
    c = sum(coefficient(*item) for item in pieces)
    assert c == F(337879303, 540000000)
    K = 10000
    b0 = (700*K**8)**2
    assert (c-F(100, K)-F(615, 1000))*b0 >= 146
    assert F(615, 1000)-2*F(3, 10) > F(7, 1000)
    exact = outside = checks = 0
    for b in [*range(20, 1001), 8000000, 216000000, b0]:
        for l, r, p, d in pieces:
            x, y = b*l**p, b*r**p
            A, B = ceil(x), floor(y)
            assert x <= A < x+1 and y-1 < B <= y and A <= B
            assert A >= F(b, 8) and B <= b
            assert all(F(2, 3) <= F(d, p)*t**(d-p) <= 1 for t in (l, r))
            exact += int(A == x and B == y)
            outside += int(floor(x) < x or ceil(y) > y)
            checks += 1
    assert exact and outside
    print(f"{checks} inward spans, {exact} exact at both ends, {outside} outward failures")
    print(f"Coefficient {c}, threshold {b0}")
    worst = 0.
    for b in (20, 99, 108, 127, 256, 504, 1000, 3001, 10000):
        for l, r, p, d in pieces:
            A, B = ceil(b*l**p), floor(b*r**p)
            q = d/p
            G = lambda t: b*(t/b)**q
            slopes = fsum(q*(i/b)**(q-1) for i in range(A, B))
            assert abs(G(B)-G(A)-slopes) <= 16+1e-7
            core = 2*(B-A)/5+19*(G(B)-G(A))/50
            lost = float(b*coefficient(l, r, p, d))-core
            assert -1e-7 <= lost <= 2+1e-7
            worst = max(lost, worst)
    print(f"18 numerical rate and endpoint checks, largest loss {worst:.6f}")


if __name__ == "__main__":
    main()
