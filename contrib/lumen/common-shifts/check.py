# Contributor: Lumen, model GPT-6
"""Exact constants and independent finite controls for #193."""
from collections import Counter, defaultdict
from fractions import Fraction as F
from itertools import combinations
from math import gcd, lcm, prod
from random import Random

if not __debug__:
    raise RuntimeError("Assertions must be enabled")
counts = Counter()
rng = Random(193)


def factors(t):
    p = 2
    while p*p <= t:
        k = 0
        while t % p == 0:
            t //= p
            k += 1
        if k:
            yield p, k
        p += 1
    if t > 1:
        yield t, 1


def rho(p, e):
    return (4 if p == 2 else 2)*sum(F(1, p**i) for i in range(e//2+1))


def constants():
    # Sixth powers simultaneously clear the cube and square roots.
    bound = F(8)
    for p in range(2, 64):
        if list(factors(p)) != [(p, 1)]:
            continue
        best = F(1)
        for k in range(1, 41):
            for j in range(k+1):
                w = rho(p, k+j)*(1+j*gcd(6, p))
                best = max(best, w**6 / (p**(2*k)*(8 if j == k else 1)))
                counts["prime comparisons"] += 1
        bound *= best
    assert 1764**6 < bound < 1765**6 < 1800**6
    assert (8*121)**3 < 2**40 and 124**3 < 2*121**3
    assert (2*F(64, 63)*2)**2 < 2*4**2
    assert 2*F(64, 63)*3 < 4**2
    assert F(21, 81)+F(45, 4)*F(2, 89) < F(52, 100)
    assert (112**2)**2*3 < 28**6 and 140*28 < 5000
    assert 10+48*6*4+48*10+4*1800 < 10000
    print("sixth-power product strictly between 1764^6 and 1765^6")


def reduced_modulus(T, Q, h):
    G = gcd(3*h, T*Q)
    assert G == gcd(3*h, T)
    S = T//G
    N = S*Q
    full = sorted((p**k, p) for p, k in factors(T) if Q % (p**k) == 0)
    D = N
    for _, p in full[:len(full)//2]:
        while D % p == 0:
            D //= p
        counts["primes removed"] += 1
    assert S <= D and N % D == 0 and gcd(3*h//G, D) == 1
    C = prod(rho(p, k) for p, k in factors(D))
    W = prod(1+e*gcd(6, p) for p, e in factors(Q))
    assert (C*W)**3 <= 1800**3*T
    return G, D, C


def square_controls():
    # Test the local root envelope, including nonzero inputs divisible
    # by the whole modulus. Test the averaged bound using actual counts.
    for p, top in [(2, 12), (3, 8), (5, 5), (7, 4), (11, 3), (13, 3)]:
        for e in range(1, top+1):
            q = p**e
            pool = Counter(i*i % q for i in range(q))
            for w in range(1, q+1):
                v = 0
                while w % (p**(v+1)) == 0:
                    v += 1
                assert pool[w % q] <= (4 if p == 2 else 2)*p**(min(e, v)//2)
                counts["local targets"] += 1
    for T in list(range(2, 85))+[210, 360, 720, 2310, 30030]:
        for Q in [i for i in range(1, T+1) if T % i == 0]:
            for h in (1, 2, 3, 5, 6, 7):
                if gcd(h, Q) != 1:
                    continue
                G, D, C = reduced_modulus(T, Q, h)
                assert (3*h//G)*(T//G) >= 1
                if T > 1000:
                    continue
                r = rng.randrange(Q)
                mod = T*Q
                values = [3*h*(z+r*T)**2 % mod for z in range(T)]
                for W in {1, G, 3*G, T//2, T}:
                    L = sum(0 < min(u, mod-u) <= W for u in values)
                    assert L <= 2*W*C
                    counts["averaged tests"] += 1
                assert all(v % G == 0 for v in values)
                assert D*G >= T
    # Without dropping full prime powers the desired numerical
    # inequality for this particular majorant is false.
    T = prod((2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41))
    Q = T
    N = T*Q//gcd(3, T*Q)
    cost = prod(rho(p, e) for p, e in factors(N))
    cost *= prod(1+gcd(6, p) for p, _ in factors(T))
    assert cost**3 > 1800**3*T
    reduced_modulus(T, Q, 1)


def det(x, y, z):
    return (x[0]*(y[1]*z[2]-y[2]*z[1]) + y[0]*(z[1]*x[2]-z[2]*x[1])
            + z[0]*(x[1]*y[2]-x[2]*y[1]))


def audit(T, g, Z, rows):
    # rows consists of (step, origin residue) pairs.
    assert gcd(T, *Z) == 1
    classes = defaultdict(lambda: defaultdict(list))
    b = T*g
    all_vectors = set()
    for j, r in rows:
        d = gcd(j, T)
        q = T//d
        vec = [j]
        for z in Z:
            raw = 3*j*z*(2*r*T+z)
            err = (raw+T*T//2) % (T*T)-T*T//2
            assert g*abs(err) < T and err % d == 0
            vec.append(err)
        all_vectors.add(tuple(vec))
        classes[q][tuple(v//d for v in vec)].append(r)
        counts["shift pairs"] += 1
    if len(all_vectors) >= 3:
        ordered = sorted(all_vectors)
        for _ in range(15):
            i, j = rng.sample(range(1, len(Z)+1), 2)
            volume = det(*[(v[0], v[i], v[j]) for v in rng.sample(ordered, 3)])
            assert volume % T**3 == 0 and abs(volume) < 6*T**3
            counts["volumes"] += 1
            counts["nonzero volumes"] += int(volume != 0)
    dense = {}
    for q, L in classes.items():
        d = T//q
        for row, origins in L.items():
            assert len(origins) <= g*d*gcd(6, q)
            assert gcd(row[0], q) == 1
        base = next(iter(L))
        def minor(v, w):
            return tuple(v[0]*u-w[0]*t for t, u in zip(v[1:], w[1:]))
        directions = [minor(base, v) for v in L]
        if any(any(w) for w in directions):
            counts["independent classes"] += 1
            for w in directions:
                if any(w):
                    assert all(v % T == 0 for v in w)
                    assert 3*max(map(abs, w)) >= q*len(Z)
            # Even for families of higher rank, the minor bound holds.
            pivot = next(w for w in directions if any(w))
            i = max(range(len(Z)), key=lambda j: abs(pivot[j]))
            if all(pivot[i]*w[j] == pivot[j]*w[i]
                   for w in directions for j in range(len(Z))):
                assert len(L)*len(Z) <= 48*q
                counts["rank two"] += 1
                rays = defaultdict(list)
                for row in L:
                    rays[F(row[1+i], row[0])].append(row)
                previous = None
                for slope in sorted(rays):
                    R = rays[slope]
                    counts["rays with repeats"] += int(len(R) > 1)
                    x = max(R)
                    step = gcd(*(v[0] for v in R))
                    multi = x[0]//step
                    assert multi >= len(R) and all(u % multi == 0 for u in x)
                    unit = tuple(u//multi for u in x)
                    A, B = F(x[0], g*q), F(g*x[i+1], q)
                    P = B/(A+abs(B))
                    if previous:
                        U, M, S = previous
                        assert 3*minor(U, unit)[i] >= q*len(Z)
                        assert len(Z)*len(R)*M <= 12*q*(P-S)
                    previous = unit, len(R), P
            continue
        if len(L)**2*T <= 4*q*q:
            counts["sparse lines"] += 1
            continue
        dense[q] = L
    if not dense:
        return
    counts["families with dense lines"] += 1
    counts["multiple dense classes"] += int(len(dense) > 1)
    Q = lcm(*dense)
    h = gcd(*(v[0] for L in dense.values() for v in L))
    ref = next(iter(next(iter(dense.values()))))
    U = [x*h//ref[0] for x in ref[1:]]
    assert all((u-3*h*z*z) % T == 0 for u, z in zip(U, Z))
    W = max(map(abs, U))
    for q, L in dense.items():
        assert len(L)*g*W <= q
        for row, origins in L.items():
            k = row[0]//h
            assert row == (k*h, *(k*u for u in U)) and gcd(k*h, q) == 1
            assert all((u-3*h*(z+origins[0]*T)**2) % (T*q) == 0
                       for z, u in zip(Z, U))
    assert any(all((u-3*h*(z+r*T)**2) % (T*Q) == 0 for z, u in zip(Z, U))
               for r in range(Q))
    G, D, C = reduced_modulus(T, Q, h)
    assert sum(u != 0 for u in U) <= 2*W*C
    zero = lcm(*(T//gcd(T, z) for z, u in zip(Z, U) if u == 0))
    assert zero**2 <= 3*b


def windows():
    for b in list(range(3, 23))+[24, 27, 30, 36, 42, 60]:
        X = range(b, b*b)
        cols = [[(x*b+y)**3 // b**3 % b for x in X] for y in range(b)]
        counts["floors"] += b*len(X)
        for y1, y2 in combinations(range(b), 2):
            g = gcd(b, y1, y2)
            T = b//g
            seen = {}
            rows = set()
            for x, a, c in zip(X, cols[y1], cols[y2]):
                k, r = divmod(x, b)
                key = (a, c, r)
                if key in seen:
                    rows.add((k-seen[key], r))
                else:
                    seen[key] = k
            audit(T, g, [y1//g, y2//g], rows)
            counts["column pairs"] += 1


def progressions():
    for T in list(range(3, 44))+[60, 72, 120, 210, 360, 840, 1024, 1155]:
        for Z in [[0, 1], [1, T-1], [0, 1, 2], [1, T//2, T-1],
                  sorted(rng.sample(range(T), min(T, 9)))]:
            if gcd(T, *Z) > 1:
                continue
            for g in ([1, 2, 3] if T < 100 else [1]):
                rows = []
                for j in range(1, T*g):
                    # Enumerate all starts by solving the first nontrivial
                    # test, then check every other column directly.
                    z = next(z for z in Z if z)
                    lo = (T-1)//g
                    a = 6*j*z
                    c = 3*j*z*z
                    d = gcd(a, T)
                    for u in range((c+lo) % T-lo, lo+1, T):
                        if (u-c) % (d*T):
                            continue
                        v = ((u-c)//(d*T)*pow(a//d, -1, T//d)) % (T//d)
                        for r in range(v, T*g, T//d):
                            if all(g*abs((3*j*i*(2*r*T+i)+T*T//2) % (T*T)-T*T//2) < T
                                   for i in Z):
                                rows.append((j, r))
                audit(T, g, Z, rows)
                counts["progression families"] += 1


if __name__ == "__main__":
    constants()
    square_controls()
    windows()
    progressions()
    for key in sorted(counts):
        print(key, counts[key])
