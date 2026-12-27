"""Exact arithmetic for #187. Python 3.10+, standard library only."""
from collections import Counter, defaultdict
from fractions import Fraction as F
from math import gcd, isqrt, lcm, prod
from itertools import combinations
from random import Random


def primes(n):
    return [p for p in range(2, n+1)
            if all(p % j for j in range(2, isqrt(p)+1))]


def constants():
    # All local factors below are bounded separately, including the last
    # one for the tail. For gamma use a rational upper bound on 1/sqrt(p).
    S = 10**10
    ps = primes(251)
    for k, K in [(24, 12), (80, 90)]:
        r = F(isqrt(2*S*S)+1, S)**k
        active = 0
        for p in ps:
            f = 1+F(isqrt(S*S//p)+1, S)
            if f**k > p:
                r *= f**k / p
                active += 1
        assert f**k < ps[-1] and r < K**k
        print("gamma exponent 1/%d, active primes %d, bound %d" % (k, active, K))

    # 3 choices only at odd primes. For tau the ratio from e to e+1
    # is decreasing and at most 1 once e >= 3.
    assert prod(F(27, p) for p in ps if 2 < p < 27) < 14**3
    assert F(5, 4)**3 < 2
    tau3 = prod(max(F((e+1)**3, p**e) for e in range(4)) for p in primes(7))
    assert tau3 < 4**3
    for j in range(1, 5):
        assert ((j+1)*2**j)**2 <= 36*prod(ps[:j])
    assert (2*F(5, 4))**2 < 7
    assert 210**3 >= (12*6)**2
    assert 3**2*3 < F(26, 5)**2
    assert F(3, 2)*F(22, 7)**2*F(10, 7)*F(210, 209)/4 < 6
    assert 78**24 < 210*F(338, 5)**24 and 78+F(26, 5)*90 <= 550
    assert 4**3 < 210 and 56**3 < 17**3 * 210
    assert 14*(1+F(1, 210)) < 17
    # First and second step sizes, width, endpoint and grid bounds.
    assert 2*1000 < F(21, 10)*998
    assert F(2, 1000)+F(130, 2500) < F(1, 2)
    assert 65**24 <= 210**19
    assert 130**3 < 2*1250000
    assert 576 <= 3*210 and 576*130**6 < 1250000**3
    assert 576*130**4 < 1250000**2
    assert 17+12*F(130**3, 2500000) < 1000
    assert F(21, 10)**2*2*3 < 2500000
    # Sixth powers in Flat.powers and Flat.secondCost.
    assert 80**6 < 210**5
    assert 80*130**22 <= 130**4*1250000**9
    assert 550**26 < 130**8*1250000**9
    assert F(23, 5)**6*16*130**4 < 16**6*80*210**2
    assert F(23, 5)**6*4*130**8 < 282**6*2500**2
    assert F(23, 10)**3*F(21, 10)*2500000 < 400**3
    assert 400+16+282+100+6*17+24*2+18*2 == 984


def windows():
    pairs = exact = shifts = nonzero = 0
    for b, s in ([(b, 2) for b in range(2, 14)] +
                 [(b, 3) for b in range(2, 7)] + [(2, 5), (3, 4)]):
        B = b**s
        odd = 3**sum(b % p == 0 for p in primes(b) if p != 2)
        thin = {}
        for y in range(B):
            t = B//gcd(y, B)
            W = [(x*B+y)**3//(b*B*B) % B for x in range(B, b*B)]
            pairs += len(W)
            high = max(Counter(W).values())
            if t*t*b <= B:
                thin[y] = W
            elif t*t <= B:
                assert high**3 <= (4*odd*b)**3*b*b
            else:
                seen = {}
                for r in range(B):
                    first = {}
                    for k in range(1, b):
                        w = W[(k-1)*B+r]
                        j = k-first.setdefault(w, k)
                        if not j:
                            continue
                        shifts += 1
                        z = 3*j*y*(2*r*B+y) % (b*B)
                        if 2*z > b*B:
                            z -= b*B
                        assert abs(z) < b
                        if not z:
                            assert (3*j*(B//b)) % (t*t) == 0
                        else:
                            nonzero += 1
                            assert seen.setdefault(z, j) == j
                            assert 2*z % gcd(6*j*y, b) == 0
                assert high <= 4*B*(1+sum(b % i == 0 for i in range(1, b+1)))
        for y, v in combinations(thin, 2):
            T = lcm(B//gcd(B, y), B//gcd(B, v))
            high = max(Counter(zip(thin[y], thin[v])).values())
            assert (high*T*T)**3 <= (odd*(T*T+B))**3*min(T**6, b*b)
            exact += 1
    print("floor evaluations", pairs, "thin pairs", exact,
          "repeated windows on shifts", shifts, "nonzero", nonzero)
    assert exact and nonzero


def rounding():
    # Small primitive gap pairs, including D = 1, a/c = 1/(D+1)
    # and the tie at the wrap of the circle.
    tests = ties = exact = 0
    for c in range(1, 51):
        for a in range(1, c+1):
            for D in range(1, 26):
                h = F(10*(a+c), 21)
                delta, i, j = min((abs(i*a-j*c), i, j) for i in range(1, D+1)
                                  for j in [(2*i*a+c)//(2*c)])
                assert 0 <= j <= i and (D+1)*delta <= c
                tests += 1
                ties += (D+1)*delta == c
                if delta == 0:
                    exact += 1
                    P = (a+c)//gcd(a, c)
                    assert P <= 2*D and 3*a*c*P < 2500000*D*h*h
    assert ties and exact
    print("short triples", tests, "endpoint ties", ties, "exact", exact)

    # A cap in G does not give a modulus dividing B in general.
    # Include exactly two columns, clustered samples and endpoints.
    cases = caps = 0
    for b in range(2, 45):
        B = b*b
        for Y in [(0, 1), (0, B-1), (1, B-1), (0, B//2, B-1),
                  (0, 2, 3), (0, B//b), (0, 8) if B > 8 else (0, 2)]:
            G = gcd(b*B, *(3*(y-min(Y)) for y in Y))
            M = G//gcd(G, 3)
            assert 1 <= M < B and all((y-min(Y)) % M == 0 for y in Y)
            for D in [1, 2, 11]:
                for delta in [1, 2, b, b*B//G, b*B]:
                    U = b*B//gcd(b*B, 3*delta*M)
                    K = 4*D
                    def near(y):
                        z = 3*delta*(y-min(Y)) % (b*B)
                        return min(z, b*B-z) < b*K
                    if all(near(y) for y in Y):
                        if U*K < B:
                            assert delta % (b*B//G) == 0
                        else:
                            assert len(Y)*M <= M+(2*b+3)*K
                        cases += 1
            caps += B % M != 0
    print("grid implications", cases, "samples with M not dividing B", caps)
    assert caps


def strips():
    # Scaled abscissas z = (y-y0)/M for the short-cell argument.
    # Include uneven spacing, cells with multiple lines and shared endpoints.
    rng = Random(187)
    tested = flat = multiple = outside = 0
    def verify(pts, den, tol, R2, length):
        nonlocal tested, flat, multiple, outside
        by_slope = defaultdict(list)
        for (x, u), (y, v), (z, w) in zip(pts, pts[1:], pts[2:]):
            if (v-u)*(z-y) == (w-v)*(y-x):
                by_slope[F(v-u, y-x)].append((x, y, z, u))
                flat += 1
        tested += 1
        if not by_slope:
            return
        major = max(by_slope)
        other = 0
        for h, triples in by_slope.items():
            assert len({u-x*h for x, _, _, u in triples}) == 1
            left, right = triples[0][0], triples[-1][2]
            for _, y, _, _ in triples:
                assert min(y-left, right-y)**2 < R2
            if h != major:
                other += len(triples)
        multiple += len(by_slope) > 1
        outside += other
        assert other*den*5 <= 48*tol*length

    for _ in range(3000):
        b = rng.choice([12, 30, 90, 210])
        B = b*b
        M = rng.choice([1, 2, 5])
        C = rng.choice([1, 2, 3, 8, 12])
        d = rng.choice([1, 2, 7, 25, 100, 1123, 2593])
        den = b*B*B
        a = 3*d*M*M
        tol = C*b*B
        R2 = F(2*tol, a)
        if 576*tol**2*R2 > den**2:
            continue
        length = B//(M*C)
        cells = rng.randrange(3)
        offset = rng.randrange(length)
        # Large cells are sampled at both ends and near the vertex.
        xs = set(range(min(36, length))) | set(range(max(0, length-35), length))
        xs.update(range(max(0, offset-30), min(offset+31, length)))
        xs.update(rng.randrange(length) for i in range(60))
        slope = rng.randrange(4)*den//2
        pts = []
        for x in sorted(xs):
            if rng.randrange(7) == 0:
                continue
            f = a*(x-offset)**2 + slope*x - cells*tol//3
            z = (f+den//2)//den
            if abs(f-z*den) < tol:
                pts.append((x, z))
        verify(pts, den, tol, R2, length)
    # Two tangent triples with distinct consecutive reciprocal slopes.
    # The distance between their centres makes the total rise integral.
    for q in range(4, 50):
        D = 8*q*(q+1)
        N = 2*D
        a = F(1, N*q*(q+1))
        tol = F(1, N)
        assert 576*tol**2*(2*tol/a) <= 1
        pts = []
        for center, gap in [(0, q+1), (D, q)]:
            for x in (center-gap, center, center+gap):
                f = a*x*x + F(x, q+1) - tol/2
                z = (f+F(1, 2))//1
                assert abs(f-z) < tol
                pts.append((x,z))
        verify(pts, N, 1, 2*tol/a, N)
    print("strip controls", tested, "flat triples", flat,
          "multi-slope cells", multiple, "other middles", outside)
    assert multiple >= 46 and outside >= 46


if __name__ == "__main__":
    constants()
    windows()
    rounding()
    strips()
