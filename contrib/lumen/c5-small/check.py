"""Integer and rational diagnostics. No enumeration or sampling is needed by the proof."""
from fractions import Fraction as F
from itertools import combinations_with_replacement
from math import gcd
from random import Random


def pairs(b, L, d):
    p = b-1
    inv = pow(2, -1, d)
    result = []
    for a in range(b):
        high = a*((b**(L-3)-1)//p)*b**3
        N = high + p + (-high) % p
        h = inv*(N//p) % d
        for j in range(2):
            n = N+2*p*j
            assert 0 < n < b**L-1 and n % p == 0
            y = 2*(h+j) % d
            assert p*y == n
            word = []
            for _ in range(L):
                z, y = divmod(y*b, d)
                word.append(z)
            assert word[:L-3] == [a]*(L-3) and y == 2*(h+j) % d
        result.append(h)
    return result


def chamber(b):
    q = b-1
    den = 100*4**q
    x = [den//5+4**j for j in range(q)]
    assert x[-1] < 2*x[0] and 3*x[-1]+1 <= den
    sums = set()
    for r in range(4):
        for group in combinations_with_replacement(x, r):
            assert sum(group) not in sums
            sums.add(sum(group))
    weights = [F(z-y, den) for y, z in zip([0]+x, x+[den])]
    states = [[F(1, b)+((i == j)-w)/(2*b) for i, w in enumerate(weights)]
              for j in range(b)]
    for v in states:
        assert sum(v) == 1 and min(v) >= F(1, 2*b)
    for i in range(b):
        assert sum(w*v[i] for w, v in zip(weights, states)) == F(1, b)
    for j in range(1, b):
        for i in range(b):
            diff = 2*b*(states[j-1][i]-states[j][i])
            assert diff == (i == j-1)-(i == j)
    # The inverse on the basis e_i - e_q of the sum-zero hyperplane.
    for i in range(q):
        u = [(a == i)-(a == q) for a in range(b)]
        t = [b*sum(u[:j]) for j in range(b+1)]
        assert [F(t[j+1]-t[j], b) for j in range(b)] == u


def lattice(b, d, rng):
    p = b-1
    D0 = p*d*d
    L0 = D0 * pow(D0, -1, b*b)
    X = L0**3
    assert X % (b*b) == 1
    # Window comparison with compressed spacings. Only b^h > 6X
    # and a positive separating gap enter this digit identity.
    h, bh = 0, 1
    while bh <= 6*X:
        bh *= b
        h += 1
    pad = 2*h+10

    def hist(n):
        out = [0]*b
        for _ in range(pad):
            n, c = divmod(n, b)
            out[c] += 1
        assert n == 0
        return out

    gen = []
    for c in range(1, p+1):
        a = (c*bh+6*X-1)//(6*X)
        rem = 6*X*a-c*bh
        assert 0 <= rem < bh and a <= bh
        left, right = hist(X*bh+6*X*a), hist(X*bh*b**3+6*X*a)
        y = [i-j for i, j in zip(left, right)]
        expected = [(i == c+1)-(i == c)-(i == 1)+(i == 0) if c < p
                    else (i == 0)-(i == p) for i in range(b)]
        assert y == expected
        gen.append(y)
    for _ in range(100):
        v = [rng.randrange(-50, 51) for _ in range(b)]
        v[1] -= sum(i*x for i, x in enumerate(v)) % p
        v[0] -= sum(v)
        a = -sum(i*x for i, x in enumerate(v))//p
        w = [x-a*y for x, y in zip(v, gen[-1])]
        coeff = [sum(w[i+1:]) for i in range(1, p)]+[a]
        assert max(map(abs, coeff)) <= b*(b+1)*max(map(abs, v))
        assert [sum(z*y[i] for z, y in zip(coeff, gen)) for i in range(b)] == v
    j, bj = 0, 1
    while bj <= 10*D0:
        j += 1
        bj *= b
    for num in (0, 2, 3, 4):
        # First multiple of D0 at least b^(j+num/6), by sixth powers.
        lo, hi = 0, bj*b
        while hi-lo > 1:
            mid = (lo+hi)//2
            if (mid*D0)**6 < bj**6*b**num:
                lo = mid
            else:
                hi = mid
        A = hi*D0
        assert bj <= A < bj*b
        assert (A**2 >= b**(2*j+1)) == (num >= 3)
        assert (A**3 >= b**(3*j+1)) == (num >= 2)
        assert (A**3 >= b**(3*j+2)) == (num >= 4)


def residues(b):
    p = b-1
    for k in range(1, 11):
        good = any((r*r*(1+r) - k*b*p//2) % p == 0 for r in range(p))
        assert good == (b % 4 != 3 or k % 2 == 0)
        if good:
            r = 0 if k*b % 2 == 0 else p//2-1
            assert (r*r*(1+r) - k*b*p//2) % p == 0
        banned = {0: None, 1: 1, 2: 3, 3: 2, 4: 4}[b % 5]
        assert (k*b % 5 != 1) == (k % 5 != banned)


def grids():
    count = 0
    for b in range(2, 20):
        for d in range(3, 96):
            if gcd(d, 6*b*(b-1)) != 1:
                continue
            for x in range(1, d):
                if gcd(x, d) != 1:
                    continue
                y = x+d
                visits = []
                hits = [0]*b
                for _ in range(d):
                    visits.append(y)
                    hits[b*y//(d*d)] += 1
                    y = y*(1+(b-1)*d) % (d*d)
                assert sorted(visits) == list(range(x, d*d, d))
                assert max(abs(b*v-d) for v in hits) <= 2*b
                count += 1
    print(count, "unit orbits checked.")


def polynomial_product(a, b):
    z = {}
    for i, x in a.items():
        for j, y in b.items():
            z[i+j] = z.get(i+j, 0)+x*y
    return z


def binary_bulk():
    # Actual n0 with b=2, L=7, V=5P, x=P. This is a small local fixture,
    # independent of the interior size requirement and high switches.
    b, L, d, m = 2, 7, 127, 8
    P = L*d*d
    h = pairs(b, L, d)
    states = [[(h[digits[i]]+i % 2) % d for i in range(m)]
              for digits in [[0]*4+[1]*4, [0]*6+[1]*2]]
    # Exponents below are in units of P. Coefficients are for d*n0.
    root = {0: -1, 5: 1, 5*m: -1, 5*(m+1): 1}
    z = 0
    for i in range(m):
        C = d+(states[0][i]-z) % d
        z = (z+states[1][i]-states[0][i]) % d
        root[5*i] = root.get(5*i, 0)+d*C
        root[5*i+1] = d*(-2*d+z)
    n, rem = divmod(sum(a << (i*P) for i, a in root.items()), d)
    assert n > 0 and rem == 0
    square = n*n
    guard = 4+3*sum(map(abs, root.values())).bit_length()
    total = 0
    poly = root
    for j in [2, 3]:
        poly = polynomial_product(poly, root)
        power = square if j == 2 else square*n
        for beta in range(j):
            for i in range(j, m-int(j == 2 and beta == 1)):
                for s in range(j+1):
                    left = 5*(beta*m+i)+s
                    right = left+1 if s < j else left+5-j
                    num = sum(a for exp, a in poly.items() if exp > left) % (d**j)
                    vals = states[int(s != 0)]
                    if j == 2:
                        assert num == (2*vals[i] % d)*d
                    else:
                        assert num % d == 0
                        assert num//d % d == 3*[1, 2, 1][beta]*(vals[i-1]-vals[i]) % d
                    if num:
                        length = (right-left)*P-guard
                        got = (power >> (left*P+guard)) & ((1 << length)-1)
                        want = (num << length)//(d**j)
                        assert got == want
                        total += length
    print("Binary macro root bit length", n.bit_length(), "compared", total, "gap digits.")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Assertions must be enabled.")
    rng = Random(1908)
    for b in range(2, 20):
        L = 6*(b-1)+1
        d = (b**L-1)//(b-1)
        assert gcd(d, 6*b*(b-1)) == 1 and pow(b, L*d*d, (b-1)*d**3) == 1
        pairs(b, L, d)
        chamber(b)
        lattice(b, d, rng)
        residues(b)
    print("Bases 2 through 19 passed word, chamber, switch, lattice, length and residue checks.")
    grids()
    binary_bulk()
