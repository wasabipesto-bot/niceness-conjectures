"""Exact regression tests. All Fourier arithmetic here is over finite fields."""
from collections import Counter
from itertools import combinations_with_replacement
from math import comb, gcd
from random import Random

rng = Random(42107)
stats = Counter()


def gap_trial(b, k, trial):
    m, L = b-1, (b+4)//5
    holes = [rng.randrange(4) for _ in range(k+1)]
    if trial % 5 == 0:
        holes = [0]*(k+1)
    left = L-sum(holes)
    # Include very short early intervals and a later long anchor.
    lengths = [1]*k
    middle = trial % k
    for _ in range(left-k):
        lengths[middle if trial % 2 else rng.randrange(k)] += 1
    word, selected, changes = [], [], []
    for j in range(k):
        start = len(word)
        word.extend(rng.randrange(b) for _ in range(holes[j]))
        t = len(word)
        changes.append((L-t, L-start))
        a = rng.randrange(b) if trial % 4 else (0 if t else m)
        if not t:
            a = max(a, 1)
        selected.append((t, lengths[j], a))
        word += [a]*lengths[j]
    changes.append((0, L-len(word)))
    word.extend(rng.randrange(b) for _ in range(holes[-1]))
    word[0] = max(word[0], 1)
    assert len(word) == L
    n = 0
    for a in word:
        n = b*n+a
    padded = [0]+word+[0]
    y = {L-j: padded[j+1]-padded[j] for j in range(L+1) if padded[j+1] != padded[j]}
    z = y
    stats["words"] += 1
    for p in [2, 3]:
        zz = Counter()
        for i, a in y.items():
            for j, d in z.items():
                zz[i+j] += a*d
        z = zz
        clusters = sorted((sum(x[0] for x in J), sum(x[1] for x in J))
                          for J in combinations_with_replacement(changes, p))
        assert len(clusters) == comb(k+p, p)
        merged = []
        for lo, hi in clusters:
            if not merged or lo > merged[-1][1]:
                merged.append((lo, hi))
            else:
                merged[-1] = (merged[-1][0], max(merged[-1][1], hi))
        assert all(any(lo <= i <= hi for lo, hi in merged) for i in z)
        gaps = [(x[1], w[0]) for x, w in zip(merged, merged[1:])]
        assert len(gaps) <= comb(k+3, 3)-1
        for t, l, a in selected:
            if l > 4*t+8:
                ab = (p*L-t-l, p*L-p*t)
                assert ab in gaps and sum(v for i, v in z.items() if i >= ab[1]) == a**p
                stats["anchors"] += 1
                stats["later anchors"] += int(t > holes[0])
        power = n**p
        digits = []
        for _ in range(p*L):
            power, u = divmod(power, b)
            digits.append(u)
        kept = 0
        for lo, hi in gaps:
            if lo+2*p+1 >= hi:
                continue
            X = sum(v for e, v in z.items() if e >= hi)
            W = sum(e*v for e, v in z.items() if e >= hi)
            S = sum(e*e*v for e, v in z.items() if e >= hi)
            g = gcd(X, m)
            q = m//g
            labels = []
            for i in range(lo+2*p+1, hi):
                a = i+1
                r = X+m*(W-a*X)
                if p == 3:
                    r += m*m*((S-(2*a+1)*W+a*(a+1)*X)//2)
                u = r % (m**p)
                label = (b*u)//(m**p)
                if u:
                    assert label == digits[i]
                else:
                    assert digits[i] in (0, m)
                    stats["zero phases"] += 1
                kept += 1
                labels.append(label)
            # The same local truncation test even on unsplit candidates.
            stride = 1 if p == 2 else q
            for j in range(min(stride, len(labels))):
                seq = labels[j::stride]
                period = len(set(seq))
                assert len(set(seq[:period])) == period
                assert seq[period:] == seq[:len(seq)-period]
                stats["period cuts"] += int(period < len(seq))
        assert p*L-kept <= len(clusters)*(p*sum(holes)+2*p+1)
        stats["gap digits"] += kept


def projection(n):
    # 193 is prime, 5 is a primitive root. Choose a random symmetric
    # frequency set containing zero. The support identity is algebraic.
    mod = 193
    z = pow(5, 192//n, mod)
    tab = [pow(z, i, mod) for i in range(n)]
    assert len(set(tab)) == n
    inv = pow(n, -1, mod)

    def ft(x):
        return [sum(v*tab[h*j % n] for j, v in enumerate(x))*inv % mod
                for h in range(n)]

    def conv(x, y):
        return [sum(v*y[(h-j) % n] for j, v in enumerate(x)) % mod
                for h in range(n)]

    lin, A, B = [], [], []
    for _ in range(n):
        l = rng.choice([0, 0, 0, 1, 2, 3])
        a = rng.randrange(3)
        b = rng.randrange(3)
        u, v = int(not l and a > 0), int(not l and not a and b > 0)
        assert l*u == 0 and abs(1-l-u-v) <= abs(1-l-a-b)
        assert (a-u)+(b-v) <= max(l+a+b-1, 0)
        lin.append(l)
        A.append(u)
        B.append(v)
    C = [1-v for v in lin]
    assert all(x*y == x for x, y in zip(A, C))
    a, c = ft(A), ft(C)
    theta = sum(B)*inv % mod
    S = {0}
    for _ in range(rng.randrange(1, 5)):
        j = rng.randrange(n)
        S.update({j, -j % n})
    S2 = {(i+j) % n for i in S for j in S}
    S3 = {(i+j) % n for i in S2 for j in S}
    p = [a[i] if i in S else 0 for i in range(n)]
    local = [(p[i]+theta*(i == 0)-c[i]) if i in S3 else 11 for i in range(n)]
    first = conv(p, local)
    second = conv([x-y for x, y in zip(p, a)], c)
    for i, val in enumerate(conv(p, p)):
        Q = (val-(1-theta)*p[i]) % mod
        if i in S2:
            assert Q == (first[i]+second[i]+a[i]-p[i]) % mod
        else:
            assert Q == 0
    stats["projections"] += 1
    stats["proper 3S with negative C"] += int(len(S3) < n and min(C) < 0)


def scale_test():
    for H in range(2, 20):
        U = H**3  # small analogue, with entries on both endpoints
        for q in [H-1, H, H+1, U-1, U, U+1]:
            for g in [H, H+1, U]:
                for N in range(1, 40):
                    yN = min(q*N, max(g*N, q*g))
                    if H*N < yN < U*N:
                        continue
                    assert (q <= H or (g <= H and q*g <= H*N)
                            or (q >= U and (g >= U or q*g >= U*N)))
                    stats["scale cases"] += 1


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Assertions must be enabled.")
    scale_test()
    for b in [257, 301, 422, 505, 721, 1025, 1156]:
        for k in range(1, 6):
            for trial in range(12):
                gap_trial(b, k, trial)
    for n in [8, 12, 16, 24, 32, 48, 64, 96]:
        for _ in range(50):
            projection(n)
    assert min(stats[x] for x in ["later anchors", "zero phases", "period cuts",
                                  "proper 3S with negative C"]) > 0
    for key in sorted(stats):
        print(key, stats[key])
