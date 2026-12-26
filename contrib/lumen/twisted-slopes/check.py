"""Contributor: Lumen, model GPT-6. Exact diagnostics for #177."""
from collections import Counter
from itertools import product
from math import gcd, isqrt
from random import Random

counts = Counter()
rng = Random(177)


def large(b, k, alpha):
    """T = b^(100k), A = (b^k)^alpha. Enclose the mixed difference.
    Use a branch with W/2 <= j < W. All quantities are integers."""
    unit = b**k
    A, W, D = unit**alpha, unit**105, unit**2
    i0, i1 = 30*k, (alpha-235)*k
    G = b**(i1-i0)
    assert G % D == 0
    den = b**i1*D
    # Enclose A*sqrt((j+t)/W) within one unit of 1/scale.
    scale = unit**25
    for X, Y in product([1, D-1, D//2], repeat=2):
        for j in [W//2, W-1]:
            def root(x, y):
                tnum = G*x + y
                assert 0 <= tnum < den
                return isqrt((A*scale)**2 * (j*den+tnum)//(W*den))

            approx = root(X,0) + root(0,Y) - root(X,Y) - root(0,0)
            lo, hi = approx-2, approx+2
            assert lo > 0
            # Even allowing opposite signs of the digital cross term.
            p = 3
            tolerance = 4*scale//unit**13
            digital = (p*D*scale + G-1)//G
            assert tolerance + digital < lo
            assert hi + digital + tolerance < scale
            counts["curvature enclosures"] += 1


def adjacent(b, length):
    D = b**length
    for _ in range(50):
        p = rng.randint(1, D)
        centers = [rng.randrange(b) for _ in range(length)]
        c = rng.choice([u for u in range(b) if gcd(u, b) == 1])
        out = [sum(b**i*((2*c*(x//b**(length-1-i) % b)+centers[i]) % b)
                   for i in range(length)) for x in range(D)]
        assert max(Counter(out).values()) <= gcd(2,b)**length
        for u in range(1,D):
            # A hit prescribes one class mod D^2/gcd(D^2,p*u).
            step = D*D//gcd(D*D,p*u)
            assert (D-1)//step+1 <= p+1
            counts["scaled differences"] += 1
            counts["extra resonances"] += step < D


def discrete():
    # Test the exact change from q*(m*alpha+linear) to the multiplied
    # slope variable, signed twist reduction and wrapped branch.
    for b in range(2,15):
        for _ in range(500):
            L = rng.randint(4,10)
            N, d = b**L,(b-1)*b
            n = rng.randrange(N//b,N)
            h, q, v = (rng.randrange(1,20) for _ in range(3))
            j,t = divmod(3*d*h*n*n,N*N)
            m = rng.randrange(-N,N)
            den = rng.randint(1,10**6)
            g,c = (rng.randrange(-10**9,10**9) for _ in range(2))
            mod = N*N*den
            original = q*(3*d*n*n*m*den + N*N*(g*n+c))
            # Reduce the linear coefficient only on integer samples.
            signed = (q*h*v*g+den//2) % den - den//2
            inverse = q*v*m*t*den + N*N*(signed*n+q*h*v*c)
            assert (original*h*v - inverse) % mod == 0
            assert 3*d*h*n*n == j*N*N+t
            counts["integer reductions"] += 1
            counts["nonzero branch"] += j != 0
            # Replacing the multiplier by one without changing the
            # frequency term need not respect the twisted congruence.
            counts["multiplier mutant failures"] += (
                (original*h*v - inverse + (v-1)*q*m*t*den) % mod != 0)


def endpoints(b,L,k):
    N, T = b**L, b**k
    d = (b-1)*T
    def view(n):
        return (n % T, n*n//(N*T*T), n**3//(N*N*T*T))
    for r in [1,2,3]:
        bad = 0
        for n in range(N//b,N):
            if n+d*r >= N:
                continue
            assert n % T == (n+d*r) % T
            bad += view(n) != view(n+d*r)
            counts["translations"] += 1
        assert bad <= 2*(1+N//(T*T))*(1+d*r)
        counts["changed views"] += bad


if __name__ == "__main__":
    for b in [2,3,4,5,6,7,10]:
        for alpha in [301,304,387,600]:
            large(b,4,alpha)
        adjacent(b,2)
    discrete()
    for params in [(2,14,3),(3,9,2),(5,7,2),(6,6,2),(10,5,1)]:
        endpoints(*params)
    assert all(counts.values())
    for k in sorted(counts):
        print(k, counts[k])
