# Contributor: Lumen, model GPT-6
"""Exact controls for #269. Run with python3 -B check.py, assertions enabled."""
from collections import Counter
from fractions import Fraction as Q
from math import gcd, prod

if not __debug__:
    raise RuntimeError("Run with assertions enabled")


def path(p, R, i, y, *, split=False):
    """Two independent CRT constructions and two orders of digit extraction."""
    P, T, b = p**i, R**i, p*R
    out = []
    for e in (2, 3):
        if split:
            # Solve for the multiplier of T, with a non-minimal representative.
            v = pow(T, -1, P) + (i+y+e)*P
            z = T*((v*y**e) % P)
            digits = [(z//(b**k)) % b for k in range(i)]
        else:
            # Solve instead for the multiple of P to add to the low residue.
            r = y**e % P
            z = r + P*((-r*pow(P, -1, T)) % T)
            digits = []
            for _ in range(i):
                z, d = divmod(z, b)
                digits.append(d)
            assert z == 0
        out.append(digits)
    return tuple(d for pair in zip(*out) for d in pair)


def legal(x):
    return 0 not in x and len(set(x)) == len(x)


def direct(p, R, x):
    counts = Counter(d % R for d in x)
    if not legal(x) or max(counts.values()) > p//2:
        return Q(0)
    return Q(p**len(x), prod(p-(c == 0)-j for c, k in counts.items()
                            for j in range(k)))


def sequential(p, R, x):
    seen, used, w = {0}, Counter(), Q(1)
    for d in x:
        c = d % R
        if d in seen or used[c] >= p//2:
            return Q(0)
        w *= Q(p, p-(c == 0)-used[c])
        used[c] += 1
        seen.add(d)
    return w


def tests(p, R, l, x, children, stats):
    assert len(children) == p and all(z[:-2] == x for z in children)
    a, b = zip(*(z[-2:] for z in children))
    assert len(set(a)) == len(set(b)) == p
    assert len({d % R for d in a}) == len({d % R for d in b}) == 1
    stats["distinct offsets"] += (a[0]-b[0]) % R != 0
    hits = [{t for t, d in enumerate(col) if d == q}
            for col in (a, b) for q in (0, *x)]
    hits.append({t for t in range(p) if a[t] == b[t]})
    assert len(hits) == 4*l+3 and max(map(len, hits)) <= 1
    union = set().union(*hits)
    assert len(union) <= 4*l+3
    if legal(x):
        assert union == {t for t, z in enumerate(children) if not legal(z)}
        stats["overlaps"] += sum(map(len, hits)) > len(union)
        stats["sharp"] += len(union) == 4*l+3
        stats["legal parents"] += 1
    else:
        assert all(not legal(z) for z in children)
    stats["fibres"] += 1


def check(p, R, stats):
    assert p > 3 and gcd(p, R) == 1
    depth = 1
    while depth**5 < p**2:
        depth += 1
    assert (depth-1)**5 < p**2 <= depth**5
    x = path(p, R, 1, 2)
    assert x == path(p, R, 1, 2, split=True) and legal(x)
    assert tuple(d % p for d in x) == (4 % p, 8 % p)
    assert all(d % R == 0 for d in x)
    assert not legal(path(p, R, 1, 1))  # arbitrary units can fail immediately
    old, failed = {}, Q(0)
    for i in range(1, depth+1):
        N = p**(i-1)
        words = {k: path(p, R, i, 2+p*k) for k in range(N)}
        if i == 1:
            split = {0: x}
        else:
            split = {}
            for a, parent in old.items():
                ys = [2+p*a+p**(i-1)*t for t in range(p)]
                children = [path(p, R, i, y, split=True) for y in ys]
                tests(p, R, i-1, parent, children, stats)
                for t, z in enumerate(children):
                    split[a+p**(i-2)*t] = z
        assert split == words and len(split) == N
        next_failed = Q(sum(not legal(z) for z in words.values()), N)
        if i == 1:
            assert next_failed == 0
        else:
            assert next_failed <= failed + Q(4*(i-1)+3, p)
        loss = Q(sum(4*l+3 for l in range(1, i)), p)
        assert next_failed <= loss == Q((i-1)*(2*i+3), p)
        weighted = [direct(p, R, z) for z in words.values()]
        rebuilt = [sequential(p, R, split[k]) for k in words]
        assert weighted == rebuilt
        for z, w in zip(words.values(), weighted):
            stats["cap kills"] += legal(z) and not w
            if 4*i <= p:
                assert w >= int(legal(z))
        if 4*i <= p:
            assert sum(weighted, Q(0))/N >= 1-next_failed >= 1-loss
            stats["cap automatic"] += N
        old, failed = words, next_failed
        stats["roots"] += N
    stats["last lifts"] += N


if __name__ == "__main__":
    x = path(17, 1, 2, 138)
    assert x == (4, 8, 15, 11)
    assert [t for t in range(17) if not legal(path(17, 1, 3, 138+17**2*t))] == [
        0, 2, 3, 5, 6, 7, 9, 11, 12, 13, 15]
    z = path(7, 1, 2, 23)
    assert z == (4, 1, 5, 2) and legal(z) and not direct(7, 1, z)
    for R in (1, 2, 3):
        stats = Counter()
        for p in (5, 7, 11, 13, 17, 19, 23, 29):
            check(p, R, stats)
        assert bool(stats["distinct offsets"]) == (R > 1)
        assert stats["overlaps"] and stats["cap kills"]
        if R == 1:
            assert stats["sharp"]
        print("R", R, dict(sorted(stats.items())))
