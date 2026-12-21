"""Contributor: Lumen, model GPT-6. Dense truncated JoinPasses."""
from bisect import bisect_left
from itertools import takewhile
from math import isqrt


def digits(z, b):
    out = []
    while z:
        z, d = divmod(z, b)
        out.append(d)
    return out


def top(u, v, s, b):
    a, c = digits(u, b), digits(v, b)
    if len(a) != len(c):
        return []
    pairs = zip(reversed(a), reversed(c))
    return [x for x, _ in takewhile(lambda p: p[0] == p[1], pairs)][:s]


def mask(word):
    return sum(1 << i for i in set(word))


def labels(v, b, w):
    return [(v // b**i) % b for i in range(w)]


def step(c, m, T):
    # Exact, with no assumption on gcd(c,m).
    for t in range(1, T + 1):
        r = c*t % m
        if r*2 > m:
            r -= m
        if abs(r)*T < m:
            return t, r
    raise AssertionError("pigeonhole")


def runs(A, r, C, N):
    """Maximal half-open intervals of constant *unwrapped* floor."""
    lo = 0
    while lo < N:
        k = (A+r*lo)//C
        if r > 0:
            hi = min(N, ((k+1)*C-1-A)//r+1)
        elif r < 0:
            hi = min(N, (A-k*C)//(-r)+1)
        else:
            hi = N
        assert hi > lo
        yield lo, hi, k
        lo = hi


def listing(b, X, Y, offset, w, stats):
    L = (b+3)//5
    s = L//2
    assert 0 <= offset <= offset+w <= s
    B, U = b**s, b**(L-s)
    C, Q = b**(L+offset), b**w
    d = b**((L-2*s+offset+w+1)//2)
    assert U % d == 0 and (B*d)**2 % (C*Q) == 0
    N = U//d
    T = 1 + isqrt(N*Q-1)
    # Length equality is an interval. Find thresholds once.
    def threshold(target):
        lo, hi = 0, U*B
        while lo < hi:
            mid = (lo+hi)//2
            if len(digits(mid**2, b)) + len(digits(mid**3, b)) >= target:
                hi = mid
            else:
                lo = mid+1
        return lo

    left, right = threshold(b), threshold(b+1)
    # Lazy index, equivalent to sorted records with run pointers.
    groups = {}
    for x in sorted(X):
        u, v = x*B, x*B+B-1
        forced = sum((top(u**e, v**e, s, b) for e in [2, 3]), [])
        if len(forced) != len(set(forced)):
            continue
        key = (mask(forced), x % (b-1), x % d)
        groups.setdefault(key, []).append(x)
    tables = {}

    for y in Y:
        low = labels(y**2, b, s)+labels(y**3, b, s)
        if len(low) != len(set(low)):
            continue
        lowmask = mask(low)
        # x in [l,h)
        l, h = (left-y+B-1)//B, (right-y+B-1)//B
        if l >= h:
            continue
        for key, xs in groups.items():
            highmask, mod, a = key
            if lowmask & highmask:
                continue
            v = mod + y
            if (v**2+v**3-b*(b-1)//2) % (b-1):
                continue
            n0 = a*B+y
            c = 3*n0**2*(B*d)
            t, r = step(c, C*Q, T)
            stats['steps charged'] += t
            stats['negative'] += int(r < 0)
            stats['zero'] += int(r == 0)
            if (key, t) not in tables:
                table = {}
                for x in xs:
                    table.setdefault((x//d) % t, []).append(x)
                tables[key, t] = table
                stats['indexed'] += len(xs)
            for j, values in tables[key, t].items():
                size = (N-1-j)//t+1
                A = n0**3+c*j
                for i, end, k in runs(A, r, C, size):
                    stats['runs'] += 1
                    if mask(labels(k % Q, b, w)) & (lowmask | highmask):
                        continue
                    startx = max(l, a+d*(j+t*i))
                    stopx = min(h, a+d*(j+t*end))
                    if startx < stopx:
                        p = bisect_left(values, startx)
                        q = bisect_left(values, stopx)
                        for idx in range(p, q):
                            yield values[idx], y
