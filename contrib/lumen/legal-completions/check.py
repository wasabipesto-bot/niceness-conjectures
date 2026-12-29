"""Contributor: Lumen, model GPT-6. Compare exact counts, Python 3.10+."""
from collections import Counter
from math import gcd

if not __debug__:
    raise SystemExit("Assertions required")


def check(p, R, n, A, B, z, F, deleted, window=None):
    b = p*R
    S = set(range(b)) - deleted
    assert gcd(p, R) == 1 and z in S & F
    sizes = [sum(d % R == c for d in S) for c in range(R)]
    L, U = min(sizes), max(sizes)

    def digits(x, h):
        return tuple(x // b**i % b for i in range(h))

    def words(C, h, D=1):
        return range(C % (D*R**h), b**h, D*R**h)

    # Read complete ordinary pairs directly. Check all 2(n+1)
    # digits together. F is forbidden only in the earlier positions.
    direct = Counter()
    other = [(digits(v, n+1), v % b**n) for v in words(B, n+1)]
    for w in words(A, n+1):
        left = digits(w, n+1)
        if left[-1] != z:
            continue
        for right, y in other:
            letters = set(left + right)
            if len(letters) != 2*n+2 or not letters <= S:
                continue
            if F.isdisjoint(left[:-1]) and F.isdisjoint(right[:-1]):
                direct[w % b**n, y, right[-1]] += 1

    # Independently screen prefixes by their own tests, apply the
    # cross test and recover the unique bin of the unpinned slot.
    X = words(A - b**n * z, n, R)
    Y = words(B, n)

    def tested(W):
        out = {}
        for x in W:
            s = set(digits(x, n))
            if len(s) == n and s <= S:
                out[x] = s
        return out

    left, right = tested(X), tested(Y)
    a = len(left)*len(right)
    G = 0
    if window is not None:
        k, t = window
        M = R**(n+1)
        assert 2*M <= b**n and M*p**max(n-k, 0) <= b**n
        assert M <= b**max(n-t, 0) and M*p**max(n-t, 0) <= b**max(n-k, 0)
    equal = different = last_F = 0
    original = direct.total()
    for y, V in right.items():
        c = (B-y)//R**n * pow(p**n, -1, R) % R
        options = set(range(c, b, R)) & S
        for x, W in left.items():
            if not F.isdisjoint(V | W) or not V.isdisjoint(W):
                continue
            G += 1
            allowed = options - V - W - {z}
            assert L - (2*n+1) <= len(allowed) <= U
            for d in allowed:
                assert direct.pop((x, y, d)) == 1
                equal += c == z % R
                different += c != z % R
                last_F += d in F
    assert not direct and original == equal + different
    assert G*(L-2*n-1) <= original <= G*U
    loss = n*n + 5*n*len(F)
    if window is not None:
        assert a*p <= G*p + loss*len(X)*len(Y)
        assert a*L <= original + (loss + 2*n+1)*len(X)*len(Y) and original <= a*U
    print(f"p={p} R={R} n={n} a={a} G={G} H={original} equal={equal}"
          f" different={different} other-in-F={last_F} windows={window}")
    return equal, different, last_F


check(7, 4, 0, 3, 7, 3, {3, 7}, {0})
check(29, 1, 1, 0, 0, 1, {1, 2}, {0, 7}, (0, 0))
check(5, 6, 2, 41, 13, 5, {5, 9}, {0, 1, 2})
check(5, 6, 2, 13, 41, 9, {5, 9}, set(range(30)) - {5, 9})
assert all(check(9, 2, 3, 11, 7, 3, {3, 4}, {0, 8}, (1, 2)))
