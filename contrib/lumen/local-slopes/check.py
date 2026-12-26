"""Contributor: Lumen, model GPT-6. Integer checks for issue 175."""
from collections import Counter
from itertools import product, combinations
from math import gcd
from random import Random

counts = Counter()
rng = Random(175)


def digits(x, b, length):
    return [(x // b**i) % b for i in range(length)]


def units(b):
    return [c for c in range(1, b) if gcd(b, c) == 1]


def four_corners(b, length):
    # X,Y are ordinary blocks. Each of U and V reverses digit order.
    D = b**length
    for _ in range(3):
        c = rng.choice(units(b))
        k = rng.randrange(b)
        u = [sum((2*c*z+k) % b * b**(length-1-i)
                 for i,z in enumerate(digits(x,b,length))) for x in range(D)]
        assert max(Counter(u).values()) <= gcd(b,2)**length
        v = u[::-1]
        # Test all rectangles of two blocks using a table of row differences.
        table = [[(x*D+y)*(u[x]+D*v[y]) for y in range(D)] for x in range(D)]
        for x,z in combinations(range(D), 2):
            diff = [(table[x][y]-table[z][y]) % (D*D) for y in range(D)]
            for y,w in combinations(range(D),2):
                mixed = (diff[y]-diff[w]) % (D*D)
                assert mixed == ((u[x]-u[z])*(y-w)) % (D*D)
                assert (mixed == 0) == (u[x] == u[z])
                counts["nontrivial corners"] += 1
                counts["colliding U"] += mixed == 0


def derivative(b, length):
    # Group-ring test of every frequency. Coefficient lists indexed by
    # powers of a formal Q-th root before evaluation at any complex point.
    Q = b**length
    c = [rng.choice(units(b)) for _ in range(length)]
    if length > 2:
        c[1] = 0

    def value(x):
        return sum(a*z*z for a,z in zip(c,digits(x,b,length)))

    for w, low_carry in product(range(Q), range(2)):
        wd = digits(w,b,length)
        groups = {}
        for bits in product(range(2), repeat=length):
            carry = (low_carry,)+bits
            allowed = []
            center = []
            const = 0
            for j in range(length):
                shift = wd[j]+carry[j]
                allowed.append([v for v in range(b) if (v+shift)//b == carry[j+1]])
                center.append(2*c[j]*shift % b)
                const += c[j]*shift**2
            if all(allowed):
                groups[bits] = (allowed, center, const)
        for m in range(Q):
            direct = Counter(((value(z+w+low_carry)-value(z))*(Q//b)-m*z) % Q
                             for z in range(Q))
            got = Counter()
            for bits,(allowed,center,const) in groups.items():
                parts = Counter({(const*(Q//b)) % Q: 1})
                for j,values in enumerate(allowed):
                    tmp = Counter()
                    for power,number in parts.items():
                        for v in values:
                            tmp[(power + (Q//b)*center[j]*v - m*b**j*v) % Q] += number
                    parts = tmp
                got.update(parts)
                offsets = [(m//b**(length-1-j)-center[j]) % b for j in range(length)]
                assert sum(((center[j]+offsets[j]) % b)*b**(length-1-j)
                           for j in range(length)) == m
                counts["overflow patterns"] += bits[-1]
            assert got == direct
            counts["formal Fourier coefficients"] += 1


def fourth(b, L, n, shifts):
    N, d = b**L, b-1
    c = [rng.choice([0]+units(b)) for _ in range(L)]
    pieces = {0: n**3}
    for i,h in enumerate(shifts):
        pieces[1 << i] = 3*d*n*n*h + 3*d*d*n*h*h
    for i,j in combinations(range(4),2):
        pieces[(1 << i)+(1 << j)] = 6*d*d*n*shifts[i]*shifts[j]
    moving = [8, 9, 10, 12]
    # Evaluate all 16 vertices and collect carry corrections.
    actual = [0]*L
    base = [0]*L
    carry_term = [[0]*L for _ in moving]
    for mask in range(16):
        sign = (-1)**bin(mask).count('1')
        ids = [i for i in pieces if i & mask == i]
        value = sum(pieces[i] for i in ids)
        v = d*sum(h for i,h in enumerate(shifts) if mask & (1 << i))
        assert value + v**3 == (n+v)**3
        counts["Taylor boundary changes"] += value//N != (n+v)**3//N
        carry = sum(pieces[i] % N for i in ids)//N
        for j in range(L):
            pos = N*b**j
            inputs = {i: pieces[i]//pos % b for i in ids}
            digit = value//pos % b
            assert (sum(inputs.values())+carry) % b == digit
            actual[j] += sign*c[j]*digit**2
            base[j] += sign*c[j]*(sum(z for i,z in inputs.items()
                                      if i not in moving)+carry)**2
            for k,i in enumerate(moving):
                if i in inputs:
                    carry_term[k][j] += sign*2*c[j]*carry
            counts["nonzero incoming carries"] += carry > 0
            carry = (sum(inputs.values())+carry)//b
            assert 0 <= carry <= 10
    for j in range(L):
        pos = N*b**j
        predicted = base[j]
        for k,i in enumerate(moving):
            center = carry_term[k][j]
            if k:
                center += 2*c[j]*(pieces[15-i]//pos % b)
            predicted += center*(pieces[i]//pos % b)
        assert (predicted-actual[j]) % b == 0
        counts["fourth-difference digits"] += 1


def fibers(b,k):
    # Fix offsets and a multiplier, count preimages mod b**k.
    T = b**k
    for _ in range(15):
        c = [rng.choice(units(b)) for _ in range(k)]
        w = [rng.randrange(b) for _ in range(k)]
        m = rng.randrange(1,T)
        hist = Counter()
        for x in range(T):
            y = sum(((2*c[i]*z+w[i]) % b)*b**(k-1-i)
                    for i,z in enumerate(digits(x,b,k)))
            hist[m*y % T] += 1
        assert max(hist.values()) <= gcd(m,T)*gcd(2,b)**k
        counts["moving-frequency fibers"] += len(hist)


def sieve(b):
    L = (b+3)//5
    N = b**L
    assert L == (b-2)//5+1
    assert L == (b+4)//5
    d = b-1

    def size(x):
        ans = 0
        while x:
            x //= b
            ans += 1
        return ans

    # Endpoints in v = log_b(N/n), expressed in sixths.
    left, right = [0,2,3,4,6][5*L-b:5*L-b+2]
    r = 0 if b % 2 == 0 else d//2 - 1
    assert (r*r+r**3-b*d//2) % d == 0
    for n in range(N):
        ok = size(n*n)+size(n**3) == b
        assert ok == (n**6*b**right >= N**6 > n**6*b**left)
        counts["root interval candidates"] += 1
        if not ok:
            continue
        passed = (n*n + n**3 - b*d//2) % d == 0
        x = n % d
        assert passed == ((x*x + x**3 - b*d//2) % d == 0)
        if passed:
            # Compare high-to-low reading with dig b (n^3) (L+j).
            high = (n**3 % (N*N))//N
            for j in range(L):
                assert high//b**j % b == n**3//b**(L+j) % b
            counts["sieved roots"] += 1


if __name__ == "__main__":
    for b in range(2,21):
        if b % 5 != 1 and b % 4 != 3:
            sieve(b)
    for b, length in [(2,4),(3,3),(4,2),(5,2),(6,2)]:
        four_corners(b,length)
        derivative(b,length)
    for b in [2,3,4,5,6,7,8,9,10,12,15,16,25,27,30]:
        fibers(b, 3)
        for L in [2,4,7,12]:
            for _ in range(50):
                fourth(b,L,rng.randrange(b**(L-1),b**L),
                       [rng.randrange(1,b+1) for _ in range(4)])
    assert all(counts.values())
    for name in sorted(counts):
        print(name, counts[name])
