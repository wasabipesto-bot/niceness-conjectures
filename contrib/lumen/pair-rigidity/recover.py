"""Contributor: Lumen, model GPT-6. Ordered-pair decoder and controls."""
from random import Random
from itertools import product


def first(lo, hi, f, threshold):
    """First n in [lo,hi) with f(n) >= threshold, or hi."""
    while lo < hi:
        mid = (lo+hi)//2
        if f(mid) < threshold:
            lo = mid+1
        else:
            hi = mid
    return lo


def length(b, u):
    out = 0
    while u:
        out += 1
        u //= b
    return out


def interval(b):
    L = (b+3)//5
    low, high = b**(L-1), b**L
    f = lambda n: length(b,n*n)+length(b,n**3)
    return (first(low, high, f, b), first(low, high, f, b+1))


def code(b, n):
    L = (b+3)//5
    return [(n**2//b**(r+L-2)%b//2, n**3//b**(r+2*L-3)%b//2)
            for r in reversed(range(L+3))]


def recover(b, symbols, *, check=False):
    """Return (unique compatible root or None, peak live states)."""
    assert b >= 64 and b%5 and len(symbols) == (b+3)//5+3
    return walk(b, interval(b), symbols, check)


def walk(b, limits, symbols, check):
    a, end = limits
    if a >= end:
        return None, 0
    L = (b+3)//5
    states = [(0,0,a,end)]
    peak = 1
    for r, (i,j) in zip(reversed(range(L+3)), symbols):
        ds, dc = b**(r+L-2), b**(r+2*L-3)
        new = []
        for s, c, left, right in states:
            for u, v in product((2*i,2*i+1), (2*j,2*j+1)):
                if not (0 <= u < b and 0 <= v < b):
                    continue
                sq, cu = b*s+u, b*c+v
                lo, hi = left, right
                for power, target, scale in [(2,sq,ds), (3,cu,dc)]:
                    f = lambda n: n**power
                    lo = first(lo,hi,f,target*scale)
                    hi = first(lo,hi,f,(target+1)*scale)
                if lo < hi:
                    new.append((sq,cu,lo,hi))
        if not new:
            return None, peak
        if check:
            assert len(new) <= 31
            assert max(t[3] for t in new)-min(t[2] for t in new) <= b**r
        peak = max(peak,len(new))
        states = new
    assert len(states) == 1 and states[0][2]+1 == states[0][3]
    return states[0][2], peak


if __name__ == "__main__":
    rng = Random(147)
    total = peak = 0
    for b in list(range(64,85))+[128,256]:
        if b%5 == 0:
            continue
        a, end = interval(b)
        if a == end:
            assert b%5 == 1
            continue
        L = (b+3)//5
        # Include valuation extremes, both endpoints and all length splits.
        samples = {a, end-1, a+1, end-2}
        for i in range(L):
            q = b**i
            n = a+(-a)%q
            if n < end:
                samples.add(n)
        samples.update(rng.randrange(a,end) for _ in range(8))
        for n in sorted(samples):
            symbols = code(b,n)
            root, count = recover(b,symbols,check=True)
            assert root == n
            peak = max(peak,count)
            total += 1
            assert recover(b,[(1,0)]+symbols[1:])[0] is None
    print("round trips and impossible prefixes", total, "peak", peak)
    # Below threshold, controls only. Compare exact fibres at b=8 (L=2).
    b = 8
    a, end = interval(b)
    keys = [tuple(code(b,n)) for n in range(a,end)]
    print("base 8", end-a, "roots", len(set(keys)), "distinct codes")
    assert all(walk(8,(a,end),k,False)[0] == a+t for t,k in enumerate(keys))
