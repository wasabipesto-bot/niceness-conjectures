"""Exact checks of changes, gaps, digits and the projected phase example."""
from collections import Counter
from fractions import Fraction
from math import gcd
from random import Random

counts = Counter()
rng = Random(613)


def make_word(b, k, trial):
    L = (b+4)//5
    # Each unselected piece can contain many distinct digits. The
    # retained intervals are sampled disjointly in high-to-low order.
    width = min(9, L//(4*(k+1)))
    gaps = [rng.randrange(width+1) for _ in range(k+1)]
    if trial % 5 == 0:
        gaps = [0]*(k+1)
    left = L - sum(gaps)
    sizes = [left//k + (j < left % k) for j in range(k)]
    word, intervals = [], []
    for j in range(k):
        word.extend(rng.randrange(b) for _ in range(gaps[j]))
        s = len(word)
        x = rng.randrange(b)
        if trial % 4 == 0:
            x = b-1
        if trial % 4 == 1:
            x = 0
        if not s:
            x = max(x, 1)
        intervals.append((s, s+sizes[j]))
        word.extend([x]*sizes[j])
    word.extend(rng.randrange(b) for _ in range(gaps[-1]))
    word[0] = max(1, word[0])
    assert len(word) == L
    return word, intervals


def multiply(z, y):
    out = Counter()
    for i, a in z.items():
        for j, b in y.items():
            out[i+j] += a*b  # retain the potential support at zero
    return out


def check(b, word, intervals):
    m, L = b-1, len(word)
    n = 0
    for a in word:
        n = n*b+a
    padded = [0] + word + [0]
    exps = set(range(L+1))
    for s, t in intervals:
        assert len(set(word[s:t])) == 1
        exps.difference_update(range(s+1, t))
    y = {L-j: padded[j+1]-padded[j] for j in exps}
    assert sum(a*b**e for e, a in y.items()) == m*n
    z = y
    counts["words"] += 1
    counts["uncovered root positions"] += L-sum(t-s for s, t in intervals)
    for p in (2, 3):
        z = multiply(z, y)
        assert sum(abs(a) for a in z.values()) <= b**(2*p)
        assert sum(a*b**e for e, a in z.items()) == (m*n)**p
        s, t = intervals[0]
        if p*s < t:
            high = p*L-p*s
            assert sum(a for e, a in z.items() if e >= high) == word[s]**p
            assert max(e for e in z if e < high) == p*L-t
            counts["leading cluster checks"] += 1
            counts["zero leading retained digit"] += word[s] == 0
        digits = []
        power = n**p
        for _ in range(p*L):
            power, r = divmod(power, b)
            digits.append(r)
        assert not power
        xs = sorted(z)
        for lo, hi in zip(xs, xs[1:]):
            if lo+2*p+1 >= hi:
                continue
            X = sum(z[e] for e in xs if e >= hi)
            g = gcd(X, m)
            q = m//g
            counts["nonempty gaps"] += 1
            if p == 3 and min(g, q) >= 5:
                counts["cube gaps with gcd and order at least five"] += 1
                for j in range(1, min(q, 30)):
                    r = (j*X) % m
                    assert min(r, m-r) >= g
            # Compute (2) from moments, without iterating the orbit.
            W = sum(e*z[e] for e in xs if e >= hi)
            U = sum(e*e*z[e] for e in xs if e >= hi)
            for i in range(lo+2*p+1, hi):
                numerator = X + m*(W-(i+1)*X)
                if p == 3:
                    twice = U-(2*i+3)*W+(i+1)*(i+2)*X
                    assert twice % 2 == 0
                    numerator += m*m*(twice//2)
                phase = numerator % (m**p)
                d = b*phase//m**p
                counts["positions"] += 1
                if phase:
                    assert digits[i] == d
                else:
                    assert digits[i] in (0, m)
                    counts["zero phases"] += 1
                    counts["zero phase changes"] += digits[i] != d


def synthetic(q):
    # Section 6. Test both marginal uniformity and the forbidden joint
    # inference. Count 4 equal bins per residue in coordinate z.
    R = 7
    m, t, X = q*(q+1), q-1, q+1
    assert m % R and gcd(t, m) == 1 and gcd(X, m) == q+1
    N = (m+4)//5
    hist = [0]*(4*R)
    for i in range(N):
        choose = (i+1)*(i+2)//2
        # F/m = choose/q - (i+1)/(q*m) + 1/(q*m*m).
        num = (choose*m*m - (i+1)*m + 1) % (q*m*m)
        d = (m+1)*num//(q*m*m)
        r = d % R or R
        index = (4*(r*m-d)//m) % (4*R)
        hist[index] += 1
        # Circular distance of (1+t)*d/m from -(i+1)/m + 1/m².
        rem = (q*d*m + (i+1)*m - 1) % (m*m)
        assert min(rem, m*m-rem) <= q*m
    B = len(hist)
    tv = Fraction(sum(abs(B*x-N) for x in hist), 2*B*N)
    print("q", q, "positions", N, "projected TV", f"{float(tv):.7f}",
          "joint phase tolerance", Fraction(q, m))


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("enable assertions")
    for b in [125, 193, 251, 361, 421, 512, 730, 997, 1001, 1025, 1729, 2188]:
        for k in range(1, 6):
            for trial in range(12):
                check(b, *make_word(b, k, trial))
    for name, value in sorted(counts.items()):
        print(name, value)
    for q in [32, 128, 512, 2048]:
        synthetic(q)
