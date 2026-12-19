# Contributor: Lumen, model GPT-6
"""Deterministic controls. Compare to direct modular powering for signed k."""
from collections import Counter
from math import gcd, isqrt, prod

counts = Counter()


def raw(m, X, k):
    return (m+1)*X*(m*m*k*(k-1)+2*m*k+2)


def label(m, X, k):
    b = m+1
    direct = b*(X*pow(b, k, m**3) % m**3)//m**3
    assert direct == raw(m, X, k)//(2*m**3) % b
    return direct


def verify(m, X, a, pairs, kind, small=False):
    assert m > 16_000_000
    assert all(a <= i < j and 500*(j-a) < 49*m for i, j in pairs)
    if small:
        assert all(12*(j-a) < m for i, j in pairs)
    hits = [label(m, X, i) == label(m, X, j) for i, j in pairs]
    assert any(hits)
    counts[kind] += 1


def integral(G, q, D, H, B, t, X, a):
    m = G*D*H
    c = 4*abs(t)+1
    assert q*X == m*B+G*t and 2*B % G == 0 and gcd(2*t, H) == 1
    assert 2*(c+2)**2 <= H and 500*(H+6*c*q*D) < 49*m
    lo = a+3*c*q*D
    k = lo+((t-2*B//G)*pow(2*t, -1, H)-lo) % H
    assert (G*t*(2*k-1)+2*B) % (G*H) == 0
    v = 4*t*q*D % H
    u = min(v, H-v)
    if u == 0:
        p = q*D
        verify(m, X, a, [(k-p,k+p), (k+p,k+3*p)], "chain")
    else:
        r = next(j for j in range(1, c+1, 2) if j*u >= c)
        assert 2*r*r*u <= H and c*r <= r*r*u
        p = r*q*D
        verify(m, X, a, [(k-p,k+p), (k-3*p,k+3*p)],
               "scaled" if r > 1 else "ordinary")


def small(R, H, A, e, X, a):
    m = 8*R*H
    assert X == 4*m*A+24*e and R >= 144 and 7 <= H < 450
    k = a+((3*e*(1-2*R)-A)*pow(6*e, -1, H)-a) % H
    assert (3*e*(2*k+2*R-1)+A) % H == 0
    T = 2*m**3
    C = 48*m*m*H*H
    if H <= 60:
        def f(i):
            return e*raw(m, X, k+H*i)
        w = f(1)-f(0)
        n = ((T//16-w) % T)//C+1
        i = next(i for i in range(n+1, n+17)
                 if 0 < 16*(f(i) % T) <= T+256*C)
        assert i*C <= 2*T and (f(i) % T)+96*(m+1)*m*R < T
        indices = [i]
        kind = "sixteen"
    else:
        assert (3*H) % R
        n = 1
        while 5*min((3*H*n*n) % R, (-3*H*n*n) % R) < R:
            n *= 2
            assert 6*n <= R
        indices = [0,n,2*n]
        kind = "doubling"
    verify(m, X, a, [(k+H*i,k+H*i+2*R) for i in indices], kind, True)


def starts(m):
    return (-m*m-5, -m//5, -1, 0, 2, m//9, m*m+1)


def controls():
    # General relations including noncubes. Last two D choices force
    # zero separation and least absolute residue one.
    for G, q, t0, h0 in [(3,1,6,2311), (4,1,6,2001),
                         (8,1,3,1415), (9,4,3,1334), (8,1,3,450)]:
        for H in (*range(h0, h0+80), 1_000_003, 2_000_003):
            if gcd(H,30) != 1:
                continue
            for D in (2 if h0 == 450 else 7, H-2, H, H+pow(4*t0*q,-1,H),
                      8192 if h0 == 450 else 1_000_003):
                if q == 4 and D % 2 == 0:
                    D += H
                m = G*D*H
                if m <= 16_000_000:
                    continue
                for e in (-1,1):
                    t = t0*e
                    for A in (1, m*m//3+17):
                        if q == 4:
                            A -= (A+t*pow(m,-1,4)) % 4
                        B = (4 if G == 8 else G)*A
                        X = (m*B+G*t)//q
                        for a in starts(m):
                            integral(G,q,D,H,B,t,X,a)
    for H in range(7,450):
        if gcd(H,30) == 1:
            R = 1 << (2_000_000//H).bit_length()
            m = 8*R*H
            for e in (-1,1):
                for A in (1,m*m//7+1):
                    for a in starts(m):
                        small(R,H,A,e,4*m*A+24*e,a)


def primes(low):
    return [p for p in range(low, low+600) if p % 3 == 2 and
            all(p % d for d in range(2,isqrt(p)+1))]


def cubes():
    # Choose prime factors 2 mod 3 to invert cubing by Euler's theorem.
    # For g=9 the congruence mod 3 is imposed separately by the modulus.
    for G, q, t0 in [(3,1,6),(4,1,6),(8,1,3),(9,4,3)]:
        g = 4 if G == 8 else G
        p, h = primes(2500)[:2]
        shapes = [(p,h), (p,p)]
        if G == 8:
            shapes.extend((1 << 18,H) for H in (11,17,23,59,71,401))
        for D,H in shapes:
            m = G*D*H
            for e in (-1,1):
                # x=3y, 2y, 3y respectively.
                coeff, target, mod, mul = {
                    3:(3,2*e,m//3,3), 4:(1,3*e,m//2,2),
                    9:(4,e,m//3,3)}[g]
                factors = [r for r in {2,3,D,H} if mod % r == 0 and
                           (r == 2 or r % 2 == 1)]
                phi = prod(r-1 for r in factors)*(mod//prod(factors))
                y = pow(target*pow(coeff,-1,mod),pow(3,-1,phi),mod)
                x = mul*y
                X = x**3
                t = t0*e
                A, rem = divmod(q*X-G*t,g*m)
                assert 0 < x < m and gcd(x*x,m) == g and not rem and gcd(A,q) == 1
                counts["actual digits"] += 1
                for a in starts(m):
                    if H < 450:
                        small(D,H,A,e,X,a)
                    else:
                        integral(G,q,D,H,g*A,t,X,a)


if __name__ == "__main__":
    controls()
    cubes()
    print(sorted(counts.items()))
    print("windows", sum(counts.values())-counts["actual digits"])
