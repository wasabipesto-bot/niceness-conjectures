"""Contributor: Lumen, model GPT-6. Finite controls using only Python 3."""
from collections import Counter
from itertools import product
from math import gcd

if not __debug__:
    raise SystemExit("Use Python without -O")


def windows(p, r, n, k, t):
    b, m = p*r, r**(n+1)
    return (2*m <= b**n and m*p**(n-k) <= b**n and m <= b**(n-t)
            and m*p**(n-t) <= b**(n-k))


def digits(w, b, n):
    out = []
    for _ in range(n):
        w, z = divmod(w, b)
        out.append(z)
    assert not w
    return tuple(out)


def tests(p, r, n, d, a, kt):
    """Check the encodings on their actual domains, even below the window sizes."""
    b, m = p*r, r**n*d
    W = {w: digits(w, b, n) for w in range(a, b**n, m)}
    assert abs(len(W)*d-p**n) < d
    cost = 1 if d == 1 else 4 if kt else None
    for j in range(n):
        # Partition by the digit at j before checking injectivity.
        if m*p**(j+1) <= b**n:
            assert len({(z[j], w % p**j, w // (m*p**(j+1))) for w, z in W.items()}) == len(W)
        for u in range(j+1):
            if m*p**u <= b**j:
                assert len({(z[j], w % p**u, w // b**(j+1), (w % b**j) // (m*p**u))
                            for w, z in W.items()}) == len(W)
        if cost:
            counts = Counter(z[j] for z in W.values())
            assert max(counts.values()) * p <= cost*len(W)
            for i in range(j):
                assert sum(z[i] == z[j] for z in W.values())*p <= cost*len(W)
    return list(W.values())


def pairs(X, Y, p, b):
    """Discard repeats and zero from each word, then test two further exclusions."""
    def keep(z):
        return 0 not in z and len(set(z)) == len(z)

    n = len(X[0])
    x1, y1 = [set(x) for x in X if keep(x)], [set(y) for y in Y if keep(y)]
    for F in (set(), {1}, {1, b-1}):
        bad = sum(bool((x & y) or (F & (x | y))) for x, y in product(x1, y1))
        assert bad*p <= (n*n+5*n*len(F))*len(X)*len(Y)


def control(p, r, n):
    assert gcd(p, r) == 1
    b, m, u = p*r, r**(n+1), (p*r)**n
    kt = [(k, t) for k in range(1, n) for t in range(k, n+1) if windows(p, r, n, k, t)]
    ordinary = [tests(p, r, n, 1, a, kt) for a in range(r**n)]
    narrow = [tests(p, r, n, r, a, kt) for a in range(m)]
    empty = carry = total = 0
    for c in range(m):
        # Start from actual n+1 digit words. Keep multiplicities of prefixes.
        obs = [Counter() for _ in range(r)]
        for x in range(c, u*b, m):
            z = digits(x, b, n+1)
            obs[z[n] % r][x % u] += 1
            total += 1
        assert sum(map(len, obs)) == p**n
        for s, counts in enumerate(obs):
            a = (c-u*s) % m
            assert counts == Counter({w: p for w in range(a, u, m)})
            assert len(counts) == len(narrow[a])
            empty += not counts
            carry += sum(s != (c // r**n) % r for _ in counts)
            if kt and p**n <= 700:
                pairs(narrow[a], ordinary[c % r**n], p, b)
    assert total == b**(n+1)
    if kt:
        assert not empty
    print((p, r, n), "full", total, "empty (C,s)", empty,
          "naive offset errors", carry, "windows", kt)
    return total, empty, carry


def sizes():
    # At R = p^A check integer margins even when this endpoint is not coprime.
    for a in range(1001):
        k = a+1
        t = (a+1)*k+a+2
        n = (a+1)*t+a+10
        assert (n-a, k-a, n-t-a*(t+1), t-k-a*(k+1)) == (n-a, 1, 10, 2)
        if a in (0, 1, 7, 8, 9, 12):
            assert windows(2, 2**a, n, k, t)
        if a == 9:
            assert (n, k, t) == (1129, 10, 111)
    assert windows(2, 2**8, 800, 8, 80)
    assert not windows(2, 2**8, 800, 8, 79)
    print("scale checks passed for (800,8,80) and A=0..1000")


if __name__ == "__main__":
    results = [control(*case) for case in (
        (2, 1, 0), (2, 5, 1), (3, 4, 2), (5, 6, 2), (4, 3, 3),
        (2, 3, 5), (5, 2, 4), (7, 2, 4), (3, 2, 7))]
    totals = tuple(map(sum, zip(*results)))
    assert all(totals)
    print("totals", totals)
    sizes()
