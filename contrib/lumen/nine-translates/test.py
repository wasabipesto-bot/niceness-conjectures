"""Contributor: Lumen, model GPT-6. Exact signed-position controls for #77."""
from collections import Counter
from math import gcd, isqrt

counts = Counter()
seen = set()


def digit(m, X, k):
    # Includes negative positions without the quadratic formula.
    return (m+1)*(X*pow(m+1,k,m**3) % m**3)//m**3


def check(D,H,y,q,t):
    m = 9*D*H
    X = (3*y)**3
    A,rem = divmod(q*X-9*t,9*m)
    assert rem == 0 and gcd(A,q) == 1 and abs(t) in (3,6)
    assert 0 < 3*y < m and gcd((3*y)**2,m) == 9
    assert m > 16_000_000 and H >= 7 and D >= 2 and gcd(6,H) == 1
    assert H >= 1334 or (gcd(6,D) > 1 and gcd(D,H) == 1)
    seen.add((q,t))
    for a in [2, -((m+9)//10), m*m, -m*m-43]:
        if H < 1334:
            assert D > 1333 and t % q == 0 and abs(t//q) == 3
            e = 1 if t > 0 else -1
            A1 = 2*A//q
            assert 2*X == 9*m*A1+54*e and D*A1 % 2 == 0
            k = a+(-(3*e*(2*a+2*D-1)+A1)*pow(6*e,-1,H)) % H
            if H <= 60:
                T = 2*m**3
                C = 216*m*m*H*H

                def f(i):
                    l = k+2*H*i
                    return e*(m+1)*X*(m*m*l*(l-1)+2*m*l+2)

                w = f(1)-f(0)
                n = ((T//16-w) % T)//C+1
                i = next(i for i in range(n,n+17) if 0 < 16*(f(i) % T) <= T+256*C)
                assert i*C <= 2*T
                offsets = [i]
                label = 'sweep'
            else:
                n = 1
                while 5*min((12*H*n*n) % D, (-12*H*n*n) % D) < D:
                    n *= 2
                    assert 6*n <= D
                offsets = [0,n,2*n]
                label = 'doubled' if n > 1 else 'one'
            pairs = [(k+2*H*i,k+2*H*i+2*D) for i in offsets]
        else:
            w = (4*t*q*D+H//2) % H-H//2
            r = (1 if w == 0 or abs(w) >= 25 else 3 if abs(w) >= 10 else
                 7 if abs(w) >= 4 else 13 if abs(w) >= 2 else 25)
            c0 = a+(3*r if w else 1)*q*D
            c = c0+(-(t*(2*c0-1)+2*A)*pow(2*t,-1,H)) % H
            if w:
                assert 25*r <= r*r*abs(w) <= H//2
                pairs = [(c-j*q*D,c+j*q*D) for j in (r,3*r)]
                label = 'scale '+str(r)
            else:
                pairs = [(c-q*D,c+q*D),(c+q*D,c+3*q*D)]
                label = 'chain'
        assert all(a <= i < j and 12*(j-a) < m for i,j in pairs)
        assert any(digit(m,X,i) == digit(m,X,j) for i,j in pairs)
        counts[label] += 1


def easy(D,H):
    for e in (-1,1):
        modulus = 3*D*H
        check(D,H,e % modulus,1,3*e)
        if D % 4 == 0:
            check(D,H,modulus//2+e,2,6*e)


def main():
    # All small H including end-of-range moduli with D a power of two.
    for H in range(7,1334):
        if gcd(H,6) != 1:
            continue
        D = 1 << (16_000_000//(9*H)).bit_length()
        easy(D,H)
        if H in (7,13,17,19,59,61,1331):
            easy(2**90,H)
            easy(3**40,H)
    # Exercise every nonzero scale and the zero branch, including values
    # at both ends of each of the five ranges.
    easy(1331,1337)
    H = 4001
    for w in (0,1,2,3,4,9,10,24,25,2000):
        D = H+(w*pow(12,-1,H)) % H
        easy(D,H)
    for D in (2,3,4,7,9,12,36):
        H = 16_000_000//(9*D)+1
        while gcd(H,30) != 1:
            H += 1
        easy(D,H)
    # Balanced composite with two different primes and with a repeated prime.
    # Cubing is bijective on the units modulo 3DH.
    for D,H in [(1361,1361),(1361,1367),(7*11,25013)]:
        if D == 77:
            easy(D,H)
            continue
        for p in (D,H):
            assert p % 3 == 2 and all(p%k for k in range(2,isqrt(p)+1))
        phi = 2*(D-1)*(H-1 if D != H else D)
        mod = 3*D*H
        for e in (-1,1):
            for q,t in ((1,6*e),(2,3*e)):
                y = pow((t//3)*pow(q,-1,mod),pow(3,-1,phi),mod)
                check(D,H,y,q,t)
    assert seen == {(q,t) for q in (1,2) for t in (-6,-3,3,6)}
    assert len(counts) == 9
    print("Signed-position windows",sum(counts.values()),sorted(counts.items()))


if __name__ == '__main__':
    main()
