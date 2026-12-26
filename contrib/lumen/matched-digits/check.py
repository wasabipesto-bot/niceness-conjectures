"""Contributor: Lumen, model GPT-6. Exact controls for issue 181."""
from collections import Counter
from itertools import product
from math import gcd, isqrt
from random import Random

rng = Random(181)
counts = Counter()


def digits(x, b, width):
    return tuple(x//b**i % b for i in reversed(range(width)))


def words(b, width):
    # Half-cell grid so both values of the incoming tail carry occur.
    Q = b**width
    digit = [digits(x, b, width) for x in range(Q)]
    c = [rng.choice([j for j in range(b) if gcd(j,b) == 1]) for _ in range(width)]
    def phase(word):
        return sum(v*x*x for v,x in zip(c,word)) % b
    phases = [phase(x) for x in digit]
    for t,x in product(range(2*Q), repeat=2):
        s, a, z = t//2, x//2, ((x+t)//2) % Q
        r = (t%2 + x%2)//2
        shift, old, new = digit[s], digit[a], digit[z]
        total = 0
        for i in reversed(range(width)):
            v = shift[i]+r
            r, y = divmod(old[i]+v, b)
            assert y == new[i]
            assert (old[i] == y) == (v % b == 0)
            if old[i] == y:
                assert shift[i] in (0, b-1)
                counts["zero-only mutant failures"] += shift[i] != 0
            total += c[i]*(2*v*old[i]+v*v)
        assert (phases[z]-phases[a]-total) % b == 0
        counts["carry pairs"] += 1
        counts["overflow pairs"] += r
    for mask in range(2**width-1):
        free = [i for i in range(width) if (mask >> i) & 1]
        S = [v for v in digit if all(v[i] in (0,b-1) for i in free)]
        assert len(S) == 2**len(free)*b**(width-len(free))
        for _ in range(15):
            offsets = [rng.randrange(b) for _ in range(width)]
            # Guarantee at least one zero in half the tests.
            if rng.randrange(2):
                sample = rng.choice(S)
                offsets = [(-2*e*t) % b for e,t in zip(c,sample)]
            def freq(v):
                return sum(b**i*((2*e*t+o)%b)
                           for i,(t,e,o) in enumerate(zip(v,c,offsets)))
            num = sum(freq(v)==0 for v in S)
            assert num*b**(width-len(free)) <= len(S)*2**(width-len(free))
            counts["conditional words"] += len(S)
            counts["conditional zeros"] += num


def branches(b,L,a,D):
    N, Q, d = b**L, b**(L-a), b-1
    for h in (1,2,5):
        u = D*h
        s = d*u
        W = 3*s
        for shift in (-6,0,5):
            # Include negative kernel offsets. Work over denominator 7*N².
            den = 7*N*N
            groups = Counter()
            for n in range(N//b, N+1):
                diff = (n+s)**3-n**3
                assert 12*diff == W*(3*(2*n+s)**2+s*s)
                assert diff == u*(3*d*n*n + 3*d*d*u*n + d**3*u*u)
                j,t = divmod(7*diff+shift*N*N, den)
                assert j*den+t-shift*N*N == 7*diff
                assert (j*den+t-shift*N*N)*12-7*W*s*s == 21*W*(2*n+s)**2
                groups[j, Q*t//den] += 1
                counts["integer slopes"] += 1
                counts["negative branch"] += j < 0
            assert (max(groups.values())-1)*W*Q <= b*N
            counts["branch cells"] += len(groups)


def periods():
    for H,D in product([7,16,31,64,127], [1,2,3,10]):
        for m in range(1,251):
            tau = sum(m % i == 0 for i in range(1,m+1))
            total = sum(gcd(D*h, m) for h in range(1,H+1))
            assert total <= D*H*tau
            counts["averaged gcd"] += 1
            h = rng.randint(1,H)
            u = D*h
            g = gcd(u,m)
            assert g <= D*gcd(h,m)
            # Integer branch rotation including arbitrary intercept, both signs.
            start = rng.randint(-3,3)
            length = rng.randint(u,5*u)
            off = rng.randint(-10000,10000)
            mod = 13*u
            hits = sum(50*abs((13*m*j+off+mod//2)%mod-mod//2) <= mod
                       for j in range(start,start+length))
            assert 25*hits <= (length*g//u+1)*(u//g+25)
            counts["rotation indices"] += length
        # m(h)=Dh gives every branch at zero intercept.
        assert all(all((D*h*j)%(D*h)==0 for j in range(3*D*h)) for h in range(1,H+1))
        counts["dependent frequency full hits"] += H
        assert sum(gcd(D*h,0) for h in range(1,H+1)) == D*H*(H+1)//2
        counts["zero frequency sums"] += 1


def mixed():
    # Alternating differences of sqrt((j+t)/W - offset). Check by
    # outward integer enclosures after squaring lower/upper derivative bounds.
    scale = 10**100
    for order in range(2,10):
        factorial = 1
        for i in range(order):
            factorial *= abs(1-2*i)
        for _ in range(40):
            W = rng.randint(2000,100000)
            steps = [rng.randint(1,W//(5*order))*rng.choice([-1,1]) for _ in range(order)]
            first = W//2-sum(min(0,x) for x in steps)
            den = 12*W*W
            offset = rng.randint(-W,W)
            delta, affine = 0,0
            for mask in range(2**order):
                sign = (-1)**bin(mask).count("1")
                j = first+sum(r for i,r in enumerate(steps) if mask >> i & 1)
                arg = 12*W*j + offset
                assert den <= 4*arg and arg <= den
                delta += sign*isqrt(scale*scale*arg//den)
                affine += sign*(12345*j-781)
            assert affine == 0
            numerator = factorial*scale
            for r in steps:
                numerator *= abs(r)
            err = 2**(order-1)
            # On 1/2 <= Z <= 1 the absolute derivative factor
            # Z^(1-2*order) lies in [1,2^(2*order-1)].
            assert (abs(delta)+err)*(2*W)**order >= numerator
            assert (abs(delta)-err)*(2*W)**order <= numerator*2**(2*order-1)
            assert abs(delta)>err
            counts["root differences"] += 1


if __name__ == "__main__":
    for b,width in [(2,6),(3,4),(4,4),(5,3),(6,3),(10,2)]:
        words(b,width)
    for params in [(2,11,4,2),(3,8,3,3),(4,7,3,1),(6,5,2,1),
                   (8,5,3,1),(10,4,2,1),(15,4,2,1)]:
        branches(*params)
    periods()
    mixed()
    assert all(counts.values())
    for name in sorted(counts):
        print(name, counts[name])
