"""Contributor: Lumen, model GPT-6. Exact small controls, standard library."""
from collections import Counter
from fractions import Fraction as Q
from functools import lru_cache
from itertools import permutations, product
from math import factorial, perm


def permanent(n):
    # Sum |sum_pi e(sum_i a_pi(i) z_i / m)|^2 by direct expansion.
    # Use X^(m/2) = -1 throughout. Include nonprimitive rows as controls.
    m = 2**n
    for a in range(m):
        rows = tuple(a * 10**i % m for i in range(n))
        out = [0] * m
        for z in product(range(m), repeat=n):
            h = Counter(sum(x*y for x, y in zip(p, z)) % m for p in permutations(rows))
            for x, u in h.items():
                for y, v in h.items():
                    out[(x-y) % m] += u*v
        folded = [out[i]-out[i+m//2] for i in range(m//2)]
        pred = factorial(n) * m**n
        assert all(x == 0 for x in folded[1:])
        assert folded[0] == pred * factorial(n-len(set(rows))+1)
        if a % 2:
            assert folded[0] == pred
        if not a and n >= 2:
            assert folded[0] > pred


def nodes(b):
    # Directly read the two digits from the full integer powers.
    T = [{0: frozenset()}]
    for i in range(b//2):
        h = b**i
        next_level = {}
        for v, u in T[-1].items():
            for t in range(b):
                w = v + h*t
                x, y = w**2//h % b, w**3//h % b
                if x != y and x not in u and y not in u:
                    next_level[w] = u | {x, y}
        T.append(next_level)
    return T


@lru_cache(None)
def projected(b, S, n):
    # Return a histogram for all classes independent of the tree.
    m = 2**n
    weights = tuple(pow(b, i, m) for i in range(n))
    def block(w):
        return sum(a*z for a, z in zip(weights, w)) % m
    return Counter((block(w[:n]), block(w[n:])) for w in permutations(S, 2*n))


def primitive(b, S, n):
    # Exact Fourier inversion for every class using actual coefficients.
    # A polynomial in X=e(1/m) is stored by its m coefficients.
    m = 2**n
    g, f = projected(b, S, n), projected(b, S, n-1)
    modes = {}
    for a, c in product(range(m), repeat=2):
        if a % 2 or c % 2:
            h = [0]*m
            for (x, y), k in g.items():
                h[(a*x+c*y) % m] += k
            modes[a, c] = h
    for u, v in product(range(m), repeat=2):
        h = [0]*m
        for (a, c), row in modes.items():
            for t, k in enumerate(row):
                h[(t-a*u-c*v) % m] += k
        assert h[1:m//2] == h[m//2+1:]
        target = m*m*g[u, v] - (m//2)**2*f[u % (m//2), v % (m//2)]*perm(len(S)-2*n+2, 2)
        assert h[0]-h[m//2] == target


def test(b, T, A, d, n):
    # At d and d-1 use the same j. Use a nonsymmetric, nonconstant test.
    j, m = d-n, 2**n
    alphabet = frozenset(range(b)) - A
    K = len(alphabet)
    F = K-2*j
    assert F >= 2*n and len(A) <= b//2-d
    def rho(i, Z=frozenset()):
        return Q(sum(not (U & (A | Z)) for U in T[i].values()) * b**i,
                 perm(K-len(Z), 2*i))
    sample = Counter()
    r = [0, 0]
    def psi(z):
        return 1 + sum((i+1)*x*x for i, x in enumerate(z))
    for v, U in T[j].items():
        if U & A:
            continue
        S = alphabet - U
        sample.update(permutations(S, n))
        for e in [0, 1]:
            h = m >> e
            hist = projected(b, S, n-e)
            for s in range(m):
                w = v + b**j*s
                key = (w**2//b**j % h, w**3//b**j % h)
                r[e] += h*h*hist[key]
    lhs = Q(sum(psi(z)*k for z, k in sample.items()) * b**j, perm(K, 2*j)*perm(F, n))
    rhs = sum(psi(z)*rho(j, frozenset(z)) for z in permutations(alphabet, n)) / perm(K, n)
    assert lhs == rhs
    # Check normalized projection against raw q^{-2h} formula separately.
    D = []
    for e in (0, 1):
        i = d-e
        value = Q(b**j*r[e], perm(K, 2*i)*m)
        raw = Q(r[e], b**j*m*(m >> e)**2*(b//2)**(2*(n-e)))
        assert value == raw*b**(2*i)/perm(K, 2*i)
        D.append(value)
    # True minus projected is the remainder of Proposition W, not zero.
    return rho(d)-rho(d-1) != D[0]-D[1]


def energy():
    for b in (10, 14):
        for mask in range(1 << b):
            S = [i for i in range(b) if mask >> i & 1]
            budget = 0
            for h in range(2, 5):
                m = 2**(h-1)
                c = Counter(x % (2*m) for x in S)
                I = max(sum(abs(c[i]-c[i+m]) for i in range(p, m, 2)) for p in (0, 1))
                budget += I**2
            assert budget <= (b+16)*len(S)
    print("sibling energy OK for 17408 subsets")


def constants():
    # Certificates for the numerical inequalities. exp bounds by Taylor
    # series with the remaining tail bounded by a geometric series.
    def expbounds(x):
        assert 0 < x < 10
        z = w = Q(1)
        for k in range(1, 80):
            z = z*x/k
            w += z
        return w, w + z
    assert expbounds(Q(694, 1000))[0] > 2
    assert expbounds(Q(693, 1000))[1] < 2
    assert expbounds(Q(1))[1]*34 < 94
    assert expbounds(Q(374, 100))[1] < Q(3970, 94)
    assert (Q(1000,694)-Q(6,2760))*2760 > 3970
    assert (Q(1000,694)-Q(6,2760))*Q(374,200) > Q(265,100)
    assert Q(94, 120)**60 < Q(1, 10**6)
    assert 1080*2*Q(694,1000) + 3 < 2760*Q(55,100)
    assert 2760*(Q(995,192000)-Q(1,300)) > 2+4*Q(694,1000)+Q(2,1000)


if __name__ == "__main__":
    assert __debug__
    constants()
    energy()
    for n in range(1, 4):
        permanent(n)
    print("constant bounds and permutation mean squares OK")
    for n in (2, 3):
        for S in (tuple(range(2*n)), tuple(range(2*n+1)), (1, 2, 4, 5, 6, 8, 9)):
            primitive(10, S, n)
    print("primitive differences OK for 240 classes")
    for b in (10, 14):
        T = nodes(b)
        count = different = 0
        for d in range(3, b//2+1):
            for n in ([2, 3] if b == 10 and d >= 4 else [2]):
                for A in (set(), {1}, {0, 4}):
                    if len(A) <= b//2-d:
                        different += test(b, T, frozenset(A), d, n)
                        count += 1
        print("base", b, "T", list(map(len, T)), "transfer and scaling checks", count,
              "nonzero differences of normalized errors", different)
