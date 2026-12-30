# Contributor: Lumen, model GPT-6
"""Exact controls for #267. Run with Python 3.10 or later."""
from collections import Counter
from fractions import Fraction as F
from itertools import permutations, product
from math import perm, prod


def words(p, R):
    n = 3
    b = p*R
    m = R**(n+1)
    # Windows with k=1 and t=2
    assert 2*m <= b**n and m*p**2 <= b**n and m <= b and m*p <= b**2
    paths = [tuple(range(1, 9)), tuple(R*k for k in range(1, 9)),
             (0, 0, 1, 2, 3, 2, 0, 2)]
    checked = changed = 0
    for E, C in [(1, 1), (R, 4)]:
        modulus = R**n*E
        classes = []
        for c in range(modulus):
            raw = range(c, b**n, modulus)
            clean = []
            for x in raw:
                digits = tuple((x//b**j) % b for j in range(n))
                if len(set(digits)) == n:
                    clean.append(digits)
            missing = 1-F(len(clean), len(raw))
            assert 0 < missing <= F(n*n*C, p)
            assert len(clean) > 0
            classes.append((len(raw), clean, missing))
        for path in paths:
            for i in range(5):
                avail = set(range(1, b)) - set(path[:2*i])
                # Construct independently from the remaining alphabet.
                good = Counter((u+b*v+b*b*w) % modulus for u,v,w in permutations(avail, n))
                centre = (1-F(2*i, b))**n
                for c, (den, clean, missing) in enumerate(classes):
                    hit = sum(all(z in avail for z in tup) for tup in clean)
                    assert hit == good[c]
                    value = F(hit, den)
                    changed += value != F(hit, len(clean))
                    gap = abs(value-centre)
                    assert gap <= missing+F(n*C+2*i*n*(C+1), p)
                    if not i:
                        zeros = F(sum(0 in tup for tup in clean), den)
                        assert gap == missing+zeros and 0 < zeros <= F(n*C, p)
                    checked += 1
    assert changed > 0
    print("words", (p, R), "checks", checked, "changed by renormalisation", changed)


def deadlines():
    p, R = 17, 2
    b = p*R
    # One weighted test with frozen and live coordinates. Atom weights sum to 1/2.
    atoms = [(u, u+1, u+2) for u in range(p)]
    due = (0, 1, 4)
    mixed = set()
    for path in [tuple(range(1, 9)), tuple(range(8, 0, -1))]:
        for i in range(5):
            fresh = [set(range(1, b))-set(path[:2*min(i,t)]) for t in due]
            count = sum(all(y in S for y, S in zip(a, fresh)) for a in atoms)
            val = F(count, 2*p)
            ctr = F(1, 2)*prod(1-F(2*min(i,t), b) for t in due)
            assert abs(val-ctr) <= F(3+2*i*3*2, p)
            if i == 0:
                assert ctr-val == F(1, 2*p)
            if i == 4:
                mixed.add(val)
            # All bin deadlines, especially t=0 in the zero bin.
            for t in range(5):
                j = min(i, t)
                for c in range(R):
                    pool = set(range(c, b, R))-{0}-set(path[:2*j])
                    dev = F(len(pool), p)-(1-F(2*j, b))
                    if t == 0:
                        assert dev == -F(int(c == 0), p)
    assert len(mixed) == 2
    # Empty atom list of arity zero at time t=log 2.
    pair = lambda centre: F(2)**(-centre)+F(2)**centre
    assert pair(0) == 2 and pair(1) == F(5, 2)
    print("frozen values", *sorted(mixed), "vacant and empty ordinary", pair(0), pair(1))


def weights():
    live = cap = other = 0
    for p, R, i in [(5, 2, 2), (7, 2, 2), (17, 1, 1)]:
        for path in product(range(p*R), repeat=2*i):
            available = [set(range(c, p*R, R))-{0} for c in range(R)]
            w = F(1)
            for x in path:
                pool = available[x % R]
                if x not in pool or p-int(x % R == 0)-len(pool) >= p//2:
                    w = F(0)
                    break
                w *= F(p, len(pool))
                pool.remove(x)
            k = Counter(x % R for x in path)
            if 0 in path or len(set(path)) < 2*i:
                other += 1
                assert not w
            elif max(k.values()) > p//2:
                cap += 1
                assert not w
            else:
                live += 1
                assert w == F(p**(2*i), prod(perm(p-int(c == 0), a) for c,a in k.items()))
    assert min(live, cap, other) > 0
    # Independent check of the worst single denominator before the cap.
    for p in (17, 31, 101):
        for d in range(1, p//4+1):
            for k in range(2*d):
                assert F(p, p-1-k) <= 1+F(4*d, p)
    print("weight paths, retained / over cap / illegal", live, cap, other)


def scales():
    # Compute ceil(p^(2/5)) by integer comparisons.
    for p in (2**61-1, 2**127-1, 2**521-1):
        low, high = 0, p
        while high-low > 1:
            mid = (low+high)//2
            if mid**5 >= p*p:
                high = mid
            else:
                low = mid
        d = high
        assert (d-1)**5 < p*p <= d**5 <= 32*p*p and 8*d*d <= p
        # At K <= log(p)/100, use bit length as an upper bound for log(p).
        assert (2*d*p.bit_length())**50 * p**13 <= (100*p)**50

    # Exact schedule arithmetic at X=100*coeff(n,4). This does not construct p.
    for a, H, n in [(8, 1, 800), (0, 1, 13), (9, 10, 1129)]:
        u = 9**(n+1)
        coarse = n*(2+4*u)
        err = 8*(F(3, 2)**(2*n+2)-1)*(2*n+2)
        avoid = (err+4+6*n*n+2*n+1)*F(4, 3)**(2*n+1)
        K = max(3*n*(avoid+1)+4*n*n*(u+n+1), 10*coarse) + (4*n+1)*10*n*coarse
        X = 100*K
        assert K >= 640*n**3 and X >= 10000*H*(a+1)*(n+46)
        assert ((n+1)*10*n)**2 <= (X/4)**4
        assert 32 <= 1+X/5 and 4*K <= 1+34*X/100
        print("n", n, "digits in integer part of 100 C", len(str(X//1)))


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O")
    for R in (1, 2):
        words(17, R)
    deadlines()
    weights()
    scales()
