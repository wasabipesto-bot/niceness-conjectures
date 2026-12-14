"""Finite diagnostic for (7) and (9). Only the printed errors are rounded."""
from collections import Counter
from fractions import Fraction as F


def run(p):
    # The modulus 8 does not divide m. Both the residue and the arc matter.
    M = 3**p
    m, R = 4*M, 8
    n = 4*M//9
    cuts = [F(0), F(1, 9), F(1, 2), F(1)]
    # Linear blocks with beta=1/2, B=0, g=4.
    images = []
    t0 = (M-1)//2
    assert 8*t0 == m-4
    for t in [t0, 3**(p//2)+1]:
        step = 4 * pow(t, -1, M)
        image = set()
        for i in range(n):
            N = step*i % m
            image.add(N + (2*N + m + 1)//(2*m))
        assert len(image) == n
        images.append(image)

    for X in [-8, 3**(p//2)+1]:
        count = Counter()
        for k in range(m//8):
            # m^2 F(k), evaluated directly and then rounded.
            raw = X*(m*m*(k*(k-1)//2) - (k+1)*m + 1)
            d = (m+1)*(raw % (m**3)) // (m**3)
            cell = int(9*d >= m) + int(2*d >= m)
            count[d % R, cell, 0] += 1
            # Check the finite fixed-address formula against the actual image.
            # Below and above the gap at d=m/2 the inverse lift is exact.
            if d != m//2:
                N = d - int(d > m//2)
                phase = ((N % 8)*m - 4*N) % (8*m)
                assert (d in images[0]) == (N % 4 == 0 and 9*phase < 32*m)
            else:
                assert d not in images[0]
            for j, image in enumerate(images, 1):
                count[d % R, cell, j] += int(d in image)

        errors = [F(0)]*3
        total = 0
        for r in range(R):
            for cell, (a, b) in enumerate(zip(cuts, cuts[1:])):
                y = (a+b)/2
                if X == -8:
                    density = [(1-y)/2, y/2, F(0), F(0)][r % 4]
                else:
                    density = F(1, 8)
                e = int(y > F(1, 2))
                eligible = int((r-e) % 4 == 0)
                fixed = int(((r-e-4*y)/8) % 1 < F(4, 9))
                rates = [1, eligible*fixed, eligible*F(4, 9)]
                total += density * (b-a)
                for j, rate in enumerate(rates):
                    exact = F(R*count[r, cell, j], m)
                    predicted = density * (b-a) * rate
                    errors[j] = max(errors[j], abs(exact-predicted))
        assert total == 1
        print(f'{m:>8} {X:>6}', *(f'{float(e):.7f}' for e in errors))


if __name__ == '__main__':
    print('       m      X   density  fixed hit  free hit')
    for power in [8, 10, 12]:
        run(power)
