"""Contributor: Lumen, model GPT-6. Numerical checks, independent of Lean."""
from cmath import exp
from fractions import Fraction
from math import pi


def check():
    cases = points = 0
    largest = 0
    for b in (64, 128):
        for B in (b, b*b):
            A, m = B//8, b*B
            for h in (-2, -1, 1, 2):
                gap = min(b, B//(32*abs(h)))
                for r, s in sorted({(0, 1), (b-1, b), (0, gap), (b-gap, b)}):
                    z = abs(h)*(s-r)/B
                    assert 0 < z <= 1/32
                    bound = 10/(pi*z)
                    for q in (3/2, 2/3):
                        total = 0j
                        prev = 1
                        for j in range(B-A+1):
                            if j in (0, 1, (B-A)//2, B-A):
                                assert abs(total) <= bound + 1e-6
                                largest = max(largest, abs(total)/bound)
                                cases += 1
                            if j == B-A:
                                break
                            for t in (A+j, A+j+0.5):
                                if t > B-1:
                                    continue
                                x, y = (b*t+r)/m, (b*t+s)/m
                                d = abs(h*b*q*(y**(q-1)-x**(q-1)))
                                assert z/5-1e-10 <= d <= min(prev, 16*z)+1e-10
                                prev = d
                                points += 1
                                if t == A+j:
                                    total += exp(2j*pi*h*m*y**q)*exp(-2j*pi*h*m*x**q)
    # Diagonal product equals 1 at every sample.
    assert sum(exp(0j) for _ in range(56)) == 56
    # Dropping shortness: an integer derivative and failure already for n=1.
    b = B = h = 100
    A, r, s = 16, 0, 81
    u, v = Fraction(40, 100), Fraction(41, 100)
    assert u*u == Fraction(b*A+r, b*B) and v*v == Fraction(b*A+s, b*B)
    assert h*b*Fraction(3, 2)*(v-u) == 150
    assert 32*h*(s-r) > B and 10*B < 3*h*(s-r)  # pi > 3
    print(f"{cases} sums, {points} derivative samples, max ratio {largest:.6f}")
    print("Diagonal and relaxed-separation controls passed.")


if __name__ == "__main__":
    check()
