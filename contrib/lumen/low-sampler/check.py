"""Contributor: Lumen, model GPT-6

Reference implementation of the low trial and finite regression tests.
Use Python 3.10+ without -O. No heuristic success rates enter the proof.
"""
from collections import Counter
from fractions import Fraction
from itertools import combinations, permutations
from math import factorial, gcd, perm
from pathlib import Path
from random import Random
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[3] / "W3" / "c4a"))
import pinned


class Fail(Exception):
    pass


def rank(rng, b, k):
    if k:
        for _ in range(b):
            j = rng.getrandbits((k - 1).bit_length())
            if j < k:
                return j
    raise Fail


def sample(rng, b, m, a):
    pool = list(range(m))
    return [pool.pop(rank(rng, b, len(pool))) for _ in range(a)]


def balanced(T, p, Q):
    return all(5 * v <= 2 * p for v in Counter(e % Q for e in T).values())


def public(rng, p, Q, d):
    # Caller supplies a prime p > 5.
    b = p * Q
    assert p > 5 and gcd(p, Q) == 1 and b % 10 == 0 and 100*d <= b
    z = 3*b//4
    digits = sample(rng, b, b, b)
    Z, M, T = set(digits[:z]), digits[z:z+d], set(digits[z+d:])
    if not balanced(T, p, Q):
        raise Fail
    return Z, M, T, rank(rng, b, b-1), rank(rng, b, p**(b//10))


def extensions(p, Q, i, u):
    b = p * Q
    step = p**i
    mod = step * p
    scale = Q**(i+1)
    inv = pow(scale, -1, mod)
    for t in (range(p) if i else (2,)):
        v = u + t*step
        yield v, tuple(scale * (inv*v**k % mod) // b**i for k in (2, 3))


def choices(p, Q, i, u, word, V, T, schedule):
    seen = set(word) | {0}
    return [(v, word + pair) for v, pair in extensions(p, Q, i, u)
            if pair[0] != pair[1] and seen.isdisjoint(pair)
            and all(e in (V if 2*i+j in schedule else T)
                    for j, e in enumerate(pair))]


def terminal(p, Q, u, word, V, T, r):
    b = p * Q
    s = b//10
    eta = pow(Q**s, -1, p**s)*u % p**s
    y = Q**s * eta
    low = pinned.E_list(b, y)
    assert list(word[::2] + word[1::2]) == low
    E = set(low)
    if (y >= b**s or y % (b-1) != r or 0 in E or len(E) != 2*s
            or not V <= E <= V | T):
        raise Fail
    return y, eta, E


def window(p, Q, y, eta, H):
    b = p * Q
    s = b//10
    value = y**3 // b**(2*s) + 3*Q**s*eta**2*H
    return pinned.low_digits(b, value, s)


def trial(rng, p, Q, data, support, I):
    """One private draw. On failure raise Fail. Entries of support index M."""
    _, M, T, r, H = data
    b = p * Q
    s = b//10
    V = {M[j] for j in support}
    schedule = set(sample(rng, b, 2*s, len(V)))
    u, word = 0, ()
    for i in range(s):
        pool = choices(p, Q, i, u, word, V, T, schedule)
        u, word = pool[rank(rng, b, len(pool))]
    y, eta, E = terminal(p, Q, u, word, V, T, r)
    w = window(p, Q, y, eta, H)
    if any(w[j] not in T - E for j in I):
        raise Fail
    return y


def matching():
    # Tiny abstract permutations. The low word is the identity on [0,m).
    b, m, d, l = 7, 4, 2, 4
    for a in range(d+1):
        hist = Counter()
        for dig in permutations(range(b)):
            V, T = set(dig[:a]), set(dig[d:d+l])
            if V <= set(range(m)) <= V | T:
                hist[tuple(sorted(V))] += 1
        for A in combinations(range(m), a):
            prob = Fraction(hist[A], factorial(b))
            assert prob == Fraction(factorial(a)*perm(l, m-a), perm(b, m))
            left = [a, l]
            prod = Fraction(1)
            for j in range(m):
                k = int(j not in A)
                prod *= Fraction(left[k], b)
                left[k] -= 1
            assert prod == prob * Fraction(perm(b, m), b**m)
        print("a, schedules, matches per schedule:", a, len(hist), hist[tuple(range(a))])


def audit_roots(p, Q):
    b = p * Q
    s = b//10
    inv = pow(Q**s, -1, p**s)
    witness = None
    clean = leaves = 0

    def visit(i, u, word):
        nonlocal leaves, clean, witness
        if i == s:
            y = Q**s * (inv*u % p**s)
            assert pinned.E_list(b, y) == list(word[::2] + word[1::2])
            leaves += 1
            if 0 not in word and len(set(word)) == 2*s:
                clean += 1
                if witness is None and balanced(word[1:], p, Q):
                    witness = word, y
            return
        children = list(extensions(p, Q, i, u))
        if i:
            for j, slope in enumerate((4, 12)):
                seq = [pair[j] for _, pair in children]
                assert len(set(seq)) == p and len({e % Q for e in seq}) == 1
                assert all((e-seq[0]) % b == Q*(t*slope*pow(Q**(i+1), -1, p) % p)
                           for t, e in enumerate(seq))
        for v, pair in children:
            visit(i+1, v, word+pair)

    visit(0, 0, ())
    assert leaves == p**(s-1) and witness is not None
    print("roots, clean, witness:", leaves, clean, witness)
    return witness


def audit_seed(p, Q, witness):
    # Deliberate compatible seed for an exact conditional check only.
    word, y = witness
    b = p * Q
    s = b//10
    V, T, r = {word[0]}, set(word[1:]), y % (b-1)
    for digit in range(b):
        if len(T) == b-3*b//4-1:
            break
        if digit not in V and balanced(T | {digit}, p, Q):
            T.add(digit)
    assert len(T) == b-3*b//4-1 and balanced(T, p, Q)
    total = Fraction(0)
    for j in range(2*s):
        paths = [(0, (), Fraction(1), Fraction(1))]
        for i in range(s):
            more = []
            for u, w, mass, q in paths:
                pool = choices(p, Q, i, u, w, V, T, {j})
                for v, ww in pool:
                    more.append((v, ww, mass/len(pool), q*Fraction(len(pool), p if i else 1)))
            paths = more
        for u, w, mass, q in paths:
            assert mass*p**(s-1)*q == 1
            candidate = Q**s * (pow(Q**s, -1, p**s)*u % p**s)
            _, _, E = terminal(p, Q, u, w, V, T, candidate % (b-1))
            assert E & V == {w[j]}
            try:
                yy, _, _ = terminal(p, Q, u, w, V, T, r)
            except Fail:
                continue
            assert yy % (b-1) == r
            total += mass/(2*s)
    assert 0 < total <= 1
    print("T, exact success before window:", sorted(T), total)
    return T


def audit_window(p, Q, witness, exterior):
    _, y = witness
    b = p * Q
    s = b//10
    eta = y // Q**s
    sets = [(), (0, 3), (1, 5), tuple(range(s))]
    first = None
    counts = [0]*len(sets)
    inv = pow(p**(2*s), -1, b-1)
    for H in range(p**s):
        t = (-y-p**s*H)*inv % (b-1)
        x = p**s*H+p**(2*s)*t
        w = window(p, Q, y, eta, H)
        assert (x+y) % (b-1) == 0 and w == pinned.join_window(b, x, y)
        for j, I in enumerate(sets):
            ok = all(w[i] in exterior for i in I)
            counts[j] += ok
            if j == 2 and ok and first is None:
                first = H
    for count, I in zip(counts, sets):
        assert count <= p**(s-len(I))*(2*p//5)**len(I)
    assert first is not None
    print("exterior, shifts passing (), (0,3), (1,5), all:", sorted(exterior), counts)
    return first


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Assertions are required")
    matching()
    example = audit_roots(7, 10)
    T = audit_seed(7, 10, example)
    word, y = example
    H = audit_window(7, 10, example, T - set(word))
    data = (set(range(70)) - T - {word[0]}, [word[0]], T, y % 69, H)
    rng = Random(219)
    for _ in range(1000):
        try:
            if trial(rng, 7, 10, data, {0}, [1, 5]) == y:
                break
        except Fail:
            pass
    else:
        raise AssertionError("low trial did not replay witness")
    print("replayed private trial at shift", H)
    # Smoke test of the public draw too. No success assumption at b=110.
    for _ in range(20):
        try:
            trial(rng, 11, 10, public(rng, 11, 10, 1), {0}, [0, 3])
        except Fail:
            pass
