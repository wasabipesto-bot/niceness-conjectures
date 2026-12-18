# Contributor: Lumen, model GPT-6
"""Check the table-free selection and the actual forced labels."""
from collections import Counter
from math import gcd, isqrt
from random import Random

counts = Counter()


def tri(k):
    return k*(k-1)//2


def check(h, N, a, Z, side):
    m = h*N
    b = m+1
    x = Z+a*N
    assert gcd(x, m) == 1 and gcd(a, h) == 1
    W = h*h
    T = 60*W
    assert m >= 2048*(W+2)**2
    X = x**3
    B, s = divmod(x*x, m)
    c = (s-1)//N
    u = -c*pow(x*x, -1, h) % h
    if u % 2:
        u += h
    R = 1+N*u
    assert u % 2 == 0 and R*s % m == 1
    e = (X-Z)//N
    assert (u*X-a+e) % h == 0
    P = 3*Z*a*a+a**3*N-side*c*h

    def params(k, bit):
        j, r = divmod(P+h*e*k, W)
        J = X*tri(k)-side*B+j+bit
        start = (60*(side*(c*h+a*a)-u*h*J)) % T
        return 60*(W-r), start, J

    def select():
        if u*e % h:
            counts['orbit'] += 1
            C = params(0, 0)[0]
            bit = int(C < T//2)
            L = C if bit else 0
            A = params(0, bit)[1]
            v = (-60*h*e*u+T//2) % T-T//2
            j = (A+3*W-L)//abs(v)
            k = (-j if v > 0 else j)*h
            y = A-abs(v)*j
            assert params(k, bit)[:2] == (C, y % T)
            assert L <= y+3*W < L+T//2
            return k, bit, max(y, L)
        counts['shared'] += 1
        k = (1-X*tri(u)-e*u//h)*pow(a, -1, h) % h
        C, A, _ = params(k, 1)
        assert params(k+u, 0)[:2] == (C, A)
        for bit, start, end in ((0, 0, C), (1, C, T)):
            for y in (A, A-T):
                z = max(start, y)
                if z+2*W <= min(y+6*W, end):
                    return k if bit else k+u, bit, z
        raise AssertionError

    k, bit, z = select()
    C, A, _ = params(k, bit)
    assert (C if bit else 0) <= z <= z+2*W <= (T if bit else C)
    assert (z-A) % T <= 4*W
    counts['minus lift' if bit else 'plus lift'] += 1
    if C == T:
        counts['degenerate'] += 1
    k0 = 2+(k-2) % W if side == 1 else -1-((-1-k) % W)
    assert params(k0, bit)[:2] == (C, A)
    last = isqrt((2*m-1)//(W*W))+2
    K = isqrt(2*m)+3*W+1
    assert abs(k0+side*last*W) <= K
    base = (X*pow(b, k0, m**3)+side*s*m*m) % m**3

    def move(j):
        d = side*W*j
        return (m*m*(k0*d+tri(d)+Z*3*a*h*side*j)+m*d)

    # The selected subarc, after shrinking both ends, scaled by T*m³.
    lo = z*m**3 + T*(K+12)*m*m
    hi = (z+2*W)*m**3 - T*(K+12)*m*m
    circumference = T*m**3
    target = ((lo-base*T) if Z == 1 else (base*T-hi)) % circumference
    left, right = -1, last
    assert move(right) >= m**3
    while right-left > 1:
        mid = (left+right)//2
        if T*move(mid) >= target:
            right = mid
        else:
            left = mid
    k = k0+W*side*right
    C1, A1, J = params(k, bit)
    assert (C1, A1) == (C, A)
    raw = X*pow(b, k, m**3) % m**3
    zp = (raw+side*s*m*m) % m**3
    assert (base+Z*move(right)) % m**3 == zp
    assert lo <= T*zp <= hi
    addr = R*J % m
    E = (m+9)//10
    if side == 1:
        assert 2 <= k <= E-5 and 1 <= addr <= E-4
    else:
        assert -E <= k <= -1 and 3 <= addr <= E-2
    sq = b*(side*x*x*pow(b, side*addr, m*m) % (m*m))//(m*m)
    assert sq == b*raw//m**3
    counts['hits'] += 1


def original():
    for h in (2, 3, 9):
        for a in range(1, h):
            d = gcd(a, h)
            w = (h//d)**2
            first = (2048*(w+2)**2+h-1)//h
            for r in range(h**3):
                N = first+(r-first) % h**3
                for Z in (1, -1):
                    if gcd(Z+a*N, h) == 1:
                        for side in (1, -1):
                            check(h//d, N*d, a//d, Z, side)
    assert counts['hits'] == 17656
    print('Original residue classes', counts['hits'])


def wider():
    rng = Random(83)
    for h in (*range(2, 129), 251, 256, 997, 1024, 65537, 10**8):
        first = (2048*(h*h+2)**2+h-1)//h
        for i in range(20):
            N = first if i == 0 else first + rng.randrange(h**3)
            a = rng.randrange(1, h)
            while gcd(a, h) > 1:
                a = rng.randrange(1, h)
            for Z in (1, -1):
                while gcd(Z+a*N, h) > 1:
                    N += 1
                for side in (1, -1):
                    check(h, N, a, Z, side)
    print(dict(counts))


if __name__ == '__main__':
    original()
    wider()
