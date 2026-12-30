# Contributor: Lumen, model GPT-6
"""Exact tests of C4.37 (2)'s finite majorant. No grid enumeration."""
from collections import Counter
from fractions import Fraction as F
from math import ceil, floor

stats = Counter()


def check(X, G, R, N, label):
    assert X >= 1 and G >= 16 and X**3*G**36 <= R <= N
    D, M = ceil(X*G), ceil(X*G**3*F(1, 4))
    assert D-1 < X*G <= D and 4*(M-1) < X*G**3 <= 4*M
    assert D <= 2*X*G and M <= X*G**3
    assert 48*D <= 4*M and 8*M <= R
    assert M.bit_length() <= G
    stats[label] += 1
    stats["integral D argument"] += X*G == D
    stats["integral M argument"] += X*G**3 == 4*M
    stats["edge of depth range"] += M.bit_length() == G
    stats["equal scales"] += X**3*G**36 == R == N

    # Clear 3 G^10 and 1/w. For root expressions cube both sides,
    # with positive quantities and pi^2 replaced by 16.
    L, U = 2*D, 4*M
    factor = 2*L*3*G**10
    A = factor*(32448 + 194688*M.bit_length())*U**2
    B = factor*6912*U
    C = factor*61406100*16*U
    assert A <= R
    assert B**3*L**5 <= R**6
    assert C**3 <= R**2

    # Check the relaxed integer powers used by the Lean proof too.
    assert A <= 87220224*X**3*G**18 <= R
    assert B*L**2 <= 10616832*X**4*G**16 <= R**2
    assert C <= 94319769600*X**2*G**14 <= (X*G**12)**2
    assert (X*G**12)**3 <= R
    assert G**10 >= 10**12


def finite(X, G):
    R = X**3*G**36
    check(X, G, R, R, "finite")


for G in [16, F(33, 2), 25, 64, 4096]:
    finite(1, G)
    eps = F(1, 10**12)
    for target in [F(1, G), F(4, G**3)]:
        # Place the scaled argument either side of an integer or exactly there.
        n = ceil(2/target)
        for off in [-eps, 0, eps]:
            X = target*(n+off)
            assert ceil(X/target) == n + (off > 0)
            finite(X, G)

for G in [16, 24, 32, 64, 512]:
    largest = 2**G - 1
    finite(F(4*largest, G**3), G)
    assert largest.bit_length() == G and (largest+1).bit_length() > G

# The logarithm lemma permits the full upper endpoint M = b^i.
for b in [2, 3, 4, 16, 257, 1024]:
    for i in {0, 1, b-1, b}:
        assert (b**i).bit_length() <= b*i+1 <= b**3
        stats["depth tests"] += 1


def record(k, c, gamma, i, d, paper):
    b = 2**k
    assert 2 <= b and 0 <= c and gamma > 0
    assert 36*gamma <= 1-4*c and 4 <= gamma*i and i <= d <= b
    if paper:
        assert 100*gamma < min(c, 1-4*c)
        assert ceil(100/gamma) <= i and 10*d <= b
    m = floor(c*i)
    assert m <= c*i < m+1
    def power(t):
        z = k*t
        assert z == int(z)
        return 1 << int(z)
    X, G = b**m, power(gamma*i)
    R, N = b**(i-m), power((1-c+6*gamma)*d)
    assert X*G == power(m+gamma*i)
    assert X*G**3 == power(m+3*gamma*i)
    assert ceil(F(X*G**3, 4)) <= b**i and b**3 <= G
    assert G**10 == power(10*gamma*i)
    check(X, G, R, N, "paper" if paper else "extended")
    stats["nonintegral split"] += (c*i != m)
    stats["nonintegral gamma i"] += (gamma*i != floor(gamma*i))
    stats["tight exponent gap"] += (36*gamma == 1-4*c)


record(8, F(1, 16), F(1, 48), 192, 192, False)
record(8, F(1, 16), F(1, 48), 198, 204, False)
for i, d in [(100000, 100000), (100050, 100250), (104850, 104850)]:
    record(20, F(19, 100), F(1, 1000), i, d, True)
assert all(stats.values())
print(dict(stats))
