# Contributor: Lumen, model GPT-6
"""Tiny checks of the conventions in (5). Only Lean uses the full scales."""
from fractions import Fraction as Q
from itertools import product
from math import ceil, floor, sqrt

roots = (1, 1j, -1, -1j)


def sample(N, shift):
    return [(j+shift)/N for j in range(ceil(N/2-shift), ceil(3*N/4-shift))]


def check(b, m, r, N, shift, constant):
    w = sample(N, shift)
    assert w and w == sample(N, shift + 21)
    assert Q(1, 2) <= w[0] < w[-1] < Q(3, 4)
    R, B, P = b**r, b**m, b**(m-1)
    f = (lambda x, y: 1j) if constant else (lambda x, y: roots[(x+2*y+x*y) % 4])
    total = direct = 0j
    seen = set()
    fine_hits = coarse_hits = 0
    for t in w:
        tx, ty = t**2, t**3
        x, y = R*tx, R*ty
        a, d = floor(x), floor(y)
        u = roots[(3*a+d) % 4]
        seen.add(u)
        z, v = x-a, y-d
        j, k = floor(z*P), floor(v*P)
        mean = sum(f(b*j+h, b*k+l) for h, l in product(range(b), repeat=2))/b**2
        total += u*(f(floor(z*B), floor(v*B))-mean)
        # Independently slice the full addresses, then enumerate all child words.
        X, Y = floor(tx*R*B), floor(ty*R*B)
        i, l = X % B, Y % B
        parent = [f(h, q) for h, q in product(range(B), repeat=2)
                  if (h//b, q//b) == (i//b, l//b)]
        assert len(parent) == b*b
        direct += roots[(3*(X//B)+Y//B) % 4]*(f(i, l)-sum(parent)/len(parent))
        fine_hits += int((B*z).denominator == 1 or (B*v).denominator == 1)
        coarse_hits += int(z == 0 or v == 0)
    assert abs(total/len(w)-direct/len(w)) < 1e-13
    if constant:
        assert total == 0
    return fine_hits, coarse_hits, int(len(seen) > 1), int(total.imag != 0)


def negative():
    # Parity of the last square digit gives a centered sign. Reading that sign
    # in the multiplier forces product 1, even on the actual sample.
    w = sample(Q(128), Q(-1))
    for b in (2, 4, 10):
        signs = [(-1)**floor(b*t**2) for t in w]
        assert sum((-1)**j for j in range(b)) == 0
        assert len(set(signs)) == 2 and all(floor(t**2) == floor(t**3) == 0 for t in w)
        assert sum(s*s for s in signs) == len(w) > abs(sum(signs))


rows = [check(*args) for args in product((2, 3, 4), (1, 2), (0, 2, 3),
        (Q(32), Q(113, 2)), (Q(0), Q(-1, 4), Q(-3)), (True, False))]
counts = list(map(sum, zip(*rows)))
assert all(counts)
negative()
print(len(rows), "cases, fine/coarse hits, varying multipliers, nonreal sums", counts)
for b, x, h, offset in product((2, 7, 29), (2, 4), (1, 7), (-1, 0, 1)):
    G = b**x
    R = b**(3*x)
    N = Q(3*h*G*R+offset, 3)
    H = floor(Q(1, G)/(R/N))
    assert H == h-int(offset < 0) and H*R/N <= 1/Q(G) < (H+1)*R/N
    assert Q(1, b**(3*x//2))**2 == Q(1, G**3)
    assert sqrt(9/G**3) <= 3/sqrt(G)
print("3 fine-multiplier controls and 36 floor/root checks passed")
