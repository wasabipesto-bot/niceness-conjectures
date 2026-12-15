"""Direct Fourier product tests at small bases. Floating point only."""
from cmath import exp
from math import gcd, pi
from random import Random


def test(b, s, m, w, allowed):
    P, W, S = b**m, b**w, b**s
    roots = [exp(2j*pi*i/W) for i in range(W)]
    accepted = [n for n in range(W)
                if all(n//b**i % b in A for i, A in enumerate(allowed))]
    discrepancy = 0
    for h in range(W):
        coeff = 1
        low = 1
        for i, A in enumerate(allowed):
            coeff *= sum(roots[-d*b**i*h % W] for d in A)/b
            if i == m-1:
                low = coeff
        direct = sum(roots[-h*n % W] for n in accepted)/W
        average = sum(roots[-h*n % W] for n in range(P))/P
        discrepancy = max(discrepancy, abs(direct-coeff), abs(low-average))
        if h:
            assert abs(coeff) <= W/(2*P*min(h, W-h))+1e-12
            q = W//gcd(h*S, W)
            k = h*S*q//W
            assert abs(coeff) <= S*q/(2*P*min(k, S*q-k))+1e-12
    return W, discrepancy


def main():
    rng = Random(293)
    cases = 0
    worst = 0
    for b, w in [(3, 5), (4, 5), (5, 4), (6, 4), (8, 3), (9, 3), (10, 3), (12, 3)]:
        full = set(range(b))
        for i in range(3):
            m = 2
            tail = [set(rng.sample(range(b), rng.randint(1, b-1))) for _ in range(w-m)]
            if i == 0:
                tail[0] = {b-1}
            if i == 1:
                tail[-1] = {0}
            count, error = test(b, 1, m, w, [full]*m + tail)
            cases += count
            worst = max(worst, error)
    assert worst < 1e-12
    print("product coefficients", cases, "worst discrepancy < 1e-12")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Assertions must be enabled.")
    main()
