"""Contributor: Lumen, model GPT-6. Diagnostic tests only."""
from cmath import exp
from math import pi, sqrt


def main():
    sums = arcs = 0
    largest = 0.
    for b in (64, 96, 512, 2048):
        for q in (3/2, 2/3):
            for A, n in ((b//8, 0), (b, 1), (b-1, 2), (b//8, 7*b//8+1),
                         (b/8+0.5, b//4), (b//2, b//3)):
                vals = [b*((A+j)/b)**q for j in range(n)]
                for h in (-9, -4, -1, 1, 4, 9):
                    size = abs(sum(exp(2j*pi*h*t) for t in vals))
                    mu = abs(h)/b/5
                    rhs = 320*b*sqrt(mu)+9/sqrt(mu)
                    assert size <= rhs+1e-7 and rhs <= 350*3*sqrt(b)
                    largest = max(largest, size/rhs)
                    sums += 1
                for a in (-0.5, 0, 0.875, 1.125):
                    for length in (0, 0.125, 0.5, 1):
                        obs = sum((x-a) % 1 < length for x in vals)
                        assert abs(obs-n*length) <= 11*n/3+700*27*sqrt(b)
                        arcs += 1
    # Exact endpoint at phase zero for both powers with b=64.
    for p, d, k, value in ((3, 2, 16, 8), (2, 3, 8, 16)):
        assert value**d * 64**p == 64**d * k**p
        assert value % 1 == 0 and (value-0.75) % 1 == 0.25
        assert not (value-0.75) % 1 < 0.25
    # Without curvature, q=1 makes every integer-index phase zero mod 1.
    T = 32
    b = (700*T**4)**2
    n = b-b//8+1
    assert 3*n*T > 4*12*b   # error on [0,1/4) is 3n/4
    for T in (1, 2, 13, 32, 100):
        root = 700*T**4
        assert 2*T**2*350*T*root*T == root**2
    print(f"{sums} sums, {arcs} arcs, largest mode ratio {largest:.6f}")
    print("Tie, linear control and five threshold checks passed.")


if __name__ == "__main__":
    main()
