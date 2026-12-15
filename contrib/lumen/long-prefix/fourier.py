"""Small, floating-point checks of the line transform and smoothing conventions."""
from cmath import exp
from math import pi
from random import Random


def line_tests():
    rng = Random(274)
    cases = 0
    worst = 0.0
    for b in (6, 7, 8, 9, 10, 12, 15, 18, 24, 30, 31, 36, 42, 64, 75, 90):
        roots = [exp(2j*pi*i/b) for i in range(b)]
        for _ in range(3):
            U = [int(rng.randrange(5) != 0) for i in range(b)]
            u = sum(U)/b
            hats = [sum(U[x]*roots[z*x % b] for x in range(b))/b for z in range(b)]
            eps = max(map(abs, hats[1:]))
            tests = [(0, 0), (1, 0), (0, 1), (b//2, 0), (0, b//3)]
            tests.extend((k, k) for k in (2, b//2, b-1))
            tests.extend((rng.randrange(b), rng.randrange(b)) for _ in range(8))
            for v, w in tests:
                R = [0j]*b
                for x in range(b):
                    for y in range(b):
                        R[(3*x+2*y) % b] += (U[x]*U[y]-u*u)*roots[(v*x+w*y) % b]/b
                for k in range(b):
                    p, q = (v+3*k) % b, (w+2*k) % b
                    direct = sum(R[I]*roots[k*I % b] for I in range(b))/b
                    target = hats[p]*hats[q] - (u*u if p == q == 0 else 0)
                    worst = max(worst, abs(direct-target))
                assert sum(abs(z)**2 for z in R)/b <= 5*eps**2 + 1e-12
                cases += 1
    assert worst < 1e-12
    print("transformed lines", cases, "worst discrepancy < 1e-12")


def smoothing():
    tests = 0
    for b in (6, 7, 12, 24, 30, 42, 60, 96, 126):
        roots = [exp(2j*pi*i/b) for i in range(b)]
        for p in (2, 3):
            if b % p:
                continue
            for c in (0, 1, b//2, b-1):
                for z in range(b//p, b, b//p):
                    f = [roots[(z*((c+(-2 if p == 2 else 3)*d)//b)) % b] for d in range(b)]
                    assert abs(sum(f)) < 1e-11
                    fhat = [sum(f[x]*roots[-v*x % b] for x in range(b))/b for v in range(b)]
                    for K in sorted({1, 2, b//2+1, b-1, b}):
                        kernel = [abs(sum(roots[j*x % b] for j in range(K)))**2/K
                                  for x in range(b)]
                        poly = [(l, (1-abs(l)/K)*fhat[l % b]) for l in range(1-K, K) if l]
                        assert all(abs(a)*abs(l) <= 10 for l, a in poly)
                        for x in range(b):
                            direct = sum(f[(x-d) % b]*kernel[d] for d in range(b))/b
                            rebuilt = sum(a*roots[l*x % b] for l, a in poly)
                            assert abs(direct-rebuilt) < 1e-11
                        tests += 1
    print("discrete kernel tests", tests)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Assertions must be enabled.")
    line_tests()
    smoothing()
