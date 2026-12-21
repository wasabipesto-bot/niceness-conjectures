"""Contributor: Lumen, model GPT-6. Author differential checks."""
from collections import Counter
from random import Random
from listing import listing, step, runs

rng = Random(153)


def word(q, b):
    s = ()
    while q:
        s = (q % b,) + s
        q //= b
    return s


def direct(b, X, Y, r, w):
    L = (b+3)//5
    s = L//2
    B = b**s
    for x in X:
        high = []
        for e in (2, 3):
            u, v = word((x*B)**e, b), word(((x+1)*B-1)**e, b)
            if len(u) == len(v):
                for p, q in zip(u[:s], v[:s]):
                    if p != q:
                        break
                    high.append(p)
        for y in Y:
            n = x*B+y
            square, cube = word(n*n, b), word(n**3, b)
            if len(square)+len(cube) != b:
                continue
            if (sum(square+cube)-b*(b-1)//2) % (b-1):
                continue
            forced = high + list(((0,)*s+square)[::-1][:s])
            forced += list(((0,)*s+cube)[::-1][:s])
            if len(set(forced)) != len(forced):
                continue
            window = (cube[::-1]+(0,)*(L+s))[L+r:L+r+w]
            if set(window).isdisjoint(forced):
                yield x, y


def arithmetic():
    checks = Counter()
    for b in range(7, 46):
        L = (b+3)//5
        s = L//2
        B = b**s
        U = b**(L-s)
        for offset in range(s):
            for w in range(1, s-offset+1):
                C, Q = b**(L+offset), b**w
                d = b**((L-2*s+offset+w+1)//2)
                for _ in range(15):
                    T = rng.randrange(1, 200)
                    a, y = rng.randrange(d), rng.randrange(B)
                    c = 3*(a*B+y)**2*B*d
                    t, r = step(c, C*Q, T)
                    assert 1 <= t <= T and abs(r)*T < C*Q
                    j = rng.randrange(min(U//d, t))
                    A = (a*B+y)**3+c*j
                    size = min(257, (U//d-1-j)//t+1)
                    pieces = list(runs(A, r, C, size))
                    assert (len(pieces)-2)*T < size*Q
                    got = [k % Q for i, end, k in pieces for _ in range(i, end)]
                    want = [(((a+d*(j+t*i))*B+y)**3//C) % Q
                            for i in range(size)]
                    assert want == got
                    checks['terms'] += size
                    checks['trajectories'] += 1
    for A in range(-6, 7):
        for r in range(-13, 14):
            for C in range(1, 9):
                got = [k for i, end, k in runs(A, r, C, 53) for _ in range(i, end)]
                assert got == [(A+r*i)//C for i in range(53)]
                checks['signed floors'] += 1
    print(checks)


def joins():
    stats, checks = Counter(), Counter()

    def compare(b, X, Y, offset, w):
        got = sorted(listing(b, X, Y, offset, w, stats))
        want = sorted(direct(b, X, Y, offset, w))
        assert got == want, (b, offset, w, got[:4], want[:4])
        checks['instances'] += 1
        checks['pairs'] += len(X)*len(Y)
        checks['answers'] += len(got)
        checks['empty'] += int(not want)
        checks['nonempty odd L'] += int(want != [] and (b+3)//5 % 2 == 1)
        checks['nonempty w>=2'] += int(want != [] and w >= 2)

    for b in range(2, 22):
        L = (b+3)//5
        s = L//2
        X = list(range(b**(L-s-1), b**(L-s)))
        Y = list(range(b**s))
        for r in range(s+1):
            for w in range(s-r+1):
                compare(b, X, Y, r, w)
    for b in [10, 13, 17, 19, 22, 24, 27, 28, 30, 32, 34, 37, 40, 42]:
        L = (b+3)//5
        s = L//2
        U = b**(L-s)
        for r, w in sorted({(0, 1), (0, 2 if s >= 2 else 1), (s-1, 1),
                            (s//2, s-s//2)}):
            X = rng.sample(range(U//b, U), min(U-U//b, 87))
            Y = rng.sample(range(b**s), min(b**s, 93))
            compare(b, X, Y, r, w)
        compare(b, [], Y, 0, 1)
        compare(b, X, [], 0, 1)
    assert all(stats[x] > 0 for x in ['zero', 'negative', 'indexed'])
    assert checks['nonempty w>=2'] and checks['nonempty odd L']
    print(checks)
    print(stats)


if __name__ == "__main__":
    arithmetic()
    joins()
