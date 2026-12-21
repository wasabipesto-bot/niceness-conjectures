"""Contributor: Lumen, model GPT-6. Exact joint digit counts on progressions.

Python integers throughout. Polynomials are tuples in ascending order.
A test (power, p, w) asks for the w-digit block starting at p from the right.
For each test carry (active numerator, saved numerator, modulus, block radix).
"""
from collections import Counter
from math import comb


def value(poly, x):
    out = 0
    for c in reversed(poly):
        out = out*x+c
    return out


def compose(poly, start, step):
    """P(start+step*t)."""
    return tuple(step**j * sum(comb(i, j)*poly[i]*start**(i-j)
                               for i in range(j, len(poly)))
                 for j in range(len(poly)))


def threshold(lo, hi, predicate):
    """First true index in the half-open range, or hi. False comes first."""
    while lo < hi:
        mid = (lo+hi)//2
        if predicate(mid):
            hi = mid
        else:
            lo = mid+1
    return lo


def monotone(poly, length):
    """Partition the samples using monotone pieces of their first differences."""
    if length <= 1 or len(poly) <= 2:
        yield 0, length
        return
    shifted = compose(poly, 1, 1)
    diff = tuple(y-x for x, y in zip(poly[:-1], shifted[:-1]))
    cuts = {0, length}
    for a, b in monotone(diff, length-1):
        up = value(diff, a) <= value(diff, b-1)
        mid = threshold(a, b, lambda t: (value(diff, t) >= 0) == up)
        cuts.update((a, mid, b))
    pts = sorted(cuts)
    yield from zip(pts, pts[1:])


def boundaries(poly, den, radix, length):
    """Split by the unwrapped floor, postponing reduction modulo radix."""
    def label(t):
        return value(poly, t)*radix//den

    for a, b in monotone(poly, length):
        while a < b:
            yield a
            current = label(a)
            a = threshold(a+1, b, lambda t: label(t) != current)


def choose(c, degree, den, length, stats):
    """Largest R with q R <= length and |center(c q^degree)| R^degree <= den."""
    best, q, answer = 0, 1, None
    while q*(best+1) <= length:
        stats["probes"] += 1
        rho = (c*q**degree+den//2) % den-den//2
        limit = length//q
        if abs(rho)*limit**degree <= den:
            size = limit
        else:
            size = threshold(1, limit+1, lambda r: abs(rho)*r**degree > den)-1
        if size > best:
            best, answer = size, (q, size, rho)
        q += 1
    return answer


def joint(base, start, step, length, tests, stats=None):
    """Histogram for n=start+step*j, 0<=j<length. No digit constraints on n."""
    assert base >= 2 and min(start, step, length) >= 0
    if stats is None:
        stats = Counter()
    data = []
    for degree, p, w in tests:
        assert 1 <= degree <= 3 and p >= 0 and w >= 1
        active = compose((0,)*degree+(1,), start, step)
        data.append((active, (0,)*(degree+1), base**(p+w), base**w))
    hist = Counter()

    def visit(rows, size):
        stats["nodes"] += 1
        i = next((j for j, row in enumerate(rows) if len(row[0]) > 1), None)
        if i is None or size == 1:
            stats["leaves"] += 1
            pts = {0, size}
            polys = []
            for active, tail, den, radix in rows:
                # At size one only the constant of active matters.
                poly = (active[0]+tail[0],) + tail[1:]
                polys.append((poly, den, radix))
                pts.update(boundaries(poly, den, radix, size))
            pts = sorted(pts)
            for left, right in zip(pts, pts[1:]):
                key = tuple(value(poly, left)*radix//den % radix
                            for poly, den, radix in polys)
                hist[key] += right-left
                stats["runs"] += 1
            return

        active, _, den, _ = rows[i]
        d = len(active)-1
        q, width, rho = choose(active[-1], d, den, size, stats)
        stats["large step"] += q > 1
        for r in range(q):
            for x in range(r, size, q*width):
                shorter = []
                for j, (p, tail, mod, radix) in enumerate(rows):
                    p = compose(p, x, q)
                    tail = list(compose(tail, x, q))
                    if j == i:
                        # Remove an integer polynomial from the phase and save
                        # only the small centered monomial in the tail.
                        assert (p[-1]-rho) % mod == 0
                        tail[d] += rho
                        p = p[:-1]
                    shorter.append((p, tuple(tail), mod, radix))
                visit(shorter, min(width, 1+(size-1-x)//q))

    if length:
        visit(data, length)
    assert sum(hist.values()) == length
    return hist


def collisions(base, start, step, length, p, q, stats=None):
    hist = joint(base, start, step, length, [(2, p, 1), (3, q, 1)], stats)
    return sum(count for (a, b), count in hist.items() if a == b)


def interval_pair(base, start, length, p, q):
    """Square/cube joint histogram on a unit-step interval. See NOTES §4."""
    assert base >= 2 and min(start, length, p, q) >= 0
    if not length:
        return Counter()
    ds = (base**(p+1), base**(q+1))
    tests = [(2,p,1),(3,q,1)]
    if max(ds)**8 <= length**7:
        # A whole period, then one initial part of that same period.
        period = max(ds)
        full, rem = divmod(length, period)
        out = Counter()
        for j in range(period):
            n = start+j
            out[(n*n % ds[0]*base//ds[0], n**3 % ds[1]*base//ds[1])] += full+(j < rem)
        return out
    # Freeze a short period, if any, and save the leading terms straight away.
    step = min(ds) if min(ds)**4 < length else 1
    power = 24 if step > 1 else 12
    size = threshold(1, length+1, lambda z: z**power > length)-1
    out = Counter()
    for r in range(step):
        for off in range(r, length, step*size):
            width = min(size, 1+(length-1-off)//step)
            out.update(joint(base, start+off, step, width, tests))
    return out
