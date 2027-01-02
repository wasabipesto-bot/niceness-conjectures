"""Contributor: Lumen, model GPT-6. Exact checks of the digit and grid conventions."""
from fractions import Fraction as Q
from math import ceil, floor

L, H = Q(1, 2), Q(199, 200)


def first(b, y):
    return floor(b*y)-b*floor(y)


def counts(b, N, shift, alphabets):
    start, stop = ceil(L*N-shift), ceil(H*N-shift)
    assert (start-1+shift)/N < L <= (start+shift)/N
    assert (stop-1+shift)/N < H <= (stop+shift)/N
    # Use one exact integer denominator for all t_j.
    den = shift.denominator*N.numerator
    d2, d3 = den**2, den**3
    ties = 0
    hits = [0]*len(alphabets)
    for j in range(start, stop):
        num = (j*shift.denominator+shift.numerator)*N.denominator
        assert den <= 2*num and 200*num < 199*den
        x, rx = divmod(b*num**2, d2)
        z, rz = divmod(b*num**3, d3)
        assert 0 <= z <= x < b
        if rx == 0 or rz == 0:
            t = Q(num, den)
            assert (x, z) == (first(b, t*t), first(b, t**3))
            ties += 1
        if x != z:
            for k, Z in enumerate(alphabets):
                hits[k] += int(x in Z and z in Z)
    return stop-start, hits, ties


def main():
    assert (Q(3, 200)/4)/(H-L) == Q(1, 132)
    assert Q(1, 132)-Q(8, 3200) >= Q(1, 200)
    # Band and alphabet controls. Outside the band the integer part can matter.
    assert first(10, Q(1)) == 0 != floor(10*Q(1))
    fake = set(range(10, 17))
    assert 10*len(fake) == 7*10 and set(range(10)).isdisjoint(fake)
    samples = ties = tests = 0
    for b in (8, 10, 12, 20, 27, 32, 64):
        k = 3*b//10
        alphabets = [set(range(b)) - {(a+r) % b for r in range(k)}
                     for a in (0, b//4, b//2, b-k)]
        for N, shift in ((Q(3200*b), Q(0)), (3200*b+Q(1, 2), Q(7, 5)),
                         (Q(3200*b+5), Q(-5, 2))):
            n, hits, m = counts(b, N, shift, alphabets)
            assert n > 0 and all(200*h >= n for h in hits)
            samples += n
            ties += m
            tests += len(hits)
    assert ties > 0
    print(f"{samples} grid points, {ties} with a digit tie, {tests} shifted-grid checks")
    print("Exact constants, both band endpoints and both negative controls passed")


if __name__ == "__main__":
    main()
