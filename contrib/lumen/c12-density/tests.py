"""Diagnostics on exact powers and numerical Fourier transforms.
Only the convolution check and reported norm use floating point.
"""
from collections import Counter
from itertools import product
from math import gcd
from random import Random

import numpy as np

rng = Random(123410)
counts = Counter()
max_norm = 0.0


def check_linear(m, first, step, digits):
    global max_norm
    g = gcd(step, m)
    period = m//g
    n = min(len(digits), period)
    assert len(set(digits[:n])) == n
    assert digits[n:] == digits[:len(digits)-n]
    # The pre-carry residues and their lifts should be ordered.
    residues = [(first+i*step) % m for i in range(n)]
    lifts = sorted((residues[i], digits[i]-residues[i]) for i in range(n))
    assert all(e in (0, 1) for _, e in lifts)
    assert all(x[1] <= y[1] for x, y in zip(lifts, lifts[1:]))
    counts["linear blocks"] += 1
    counts["truncated positions"] += len(digits)-n
    if n >= 3:
        a = np.bincount(digits[:n], minlength=m+1)
        absolute = np.abs(np.fft.fft(a))/(m+1)
        j = np.arange(m, dtype=np.int64)
        l = (j*(step//g)) % period
        K = 6/(1+np.minimum(j, m-j))
        V = 1/(g*(1+np.minimum(l, period-l)))
        upper = np.fft.ifft(np.fft.fft(K)*np.fft.fft(V)).real
        assert np.all(absolute <= upper[np.arange(m+1) % m] + 1e-10)
        norm = np.sum(absolute**1.01)**(1/1.01)
        assert norm < 2_000_000
        max_norm = max(max_norm, float(norm))
        counts["frequency comparisons"] += m+1
    return digits[:n]


def check_word(b, a, c, u, v):
    length, m = u+v, b-1
    n = (a*(b**length-b**v) + c*(b**v-1))//m
    padded, original, model = [], [], []
    linear, cubic = [], []
    zeros = edits = omitted = 0
    for p in (2, 3):
        x, real = n**p, []
        while x:
            x, r = divmod(x, b)
            real.append(r)
        original.extend(real)
        real.extend([0]*(p*length-len(real)))
        padded.extend(real)
        terms = Counter()
        for comb in product([(0,-c), (v,c-a), (length,a)], repeat=p):
            exponent = sum(e for e, _ in comb)
            z = 1
            for _, y in comb:
                z *= y
            terms[exponent] += z
        exps = sorted(terms)
        for lo, hi in zip(exps, exps[1:]):
            start = min(lo+p+1, hi)
            omitted += start-lo
            if start == hi:
                continue
            high = [(e, z) for e, z in terms.items() if e >= hi]
            X = sum(z for _, z in high)
            group = []
            for k in range(start, hi):
                rem = 0
                for e, z in high:
                    j = e-k-1
                    rem += z*(1 + m*j + (m*m*j*(j-1)//2 if p == 3 else 0))
                rem %= m**p
                d = b*rem//m**p
                if rem:
                    assert real[k] == d
                else:
                    zeros += 1
                    assert real[k] in (0, m)
                edits += real[k] != d
                group.append((rem, d))
                model.append(d)
            # Split some cubic intervals by the minimal legal q and
            # others by twice that q. Keep other cubic intervals intact.
            if p == 3 and rng.randrange(2):
                cubic.extend(d for _, d in group)
                continue
            q = 1 if p == 2 else (1+rng.randrange(2))*(m//gcd(X, m))
            for i in range(min(q, len(group))):
                seq = group[i::q]
                divs = [divmod(rem, m**(p-1)) for rem, _ in seq]
                first, beta = divs[0]
                step = divs[1][0]-first if len(seq) > 1 else 0
                assert all((y, f) == ((first+j*step) % m, beta)
                           for j, (y, f) in enumerate(divs))
                linear.extend(check_linear(m, first, step, [d for _, d in seq]))
    deficit = b-len(set(original))
    excess = len(model)-len(set(model))
    missing = b-len(set(model))
    cuts = len(model)-len(linear)-len(cubic)
    assert omitted <= 51 and len(padded) <= b+4
    assert edits <= zeros <= deficit+6
    assert missing <= 2*deficit+57 and excess <= 2*deficit+61
    assert 0 <= cuts <= excess
    l, c = Counter(linear), Counter(cubic)
    height = max([1, *l.values()])
    assert sum(abs(1-l[i]-c[i]) for i in range(b)) <= missing+excess+cuts
    assert sum((z*(z-1))**2 for z in l.values()) <= height**3*excess
    counts["words"] += 1
    counts["zero phases"] += zeros
    counts["edits at zero phase"] += edits
    counts["model positions"] += len(model)


def spacing():
    # Exact small analogues. Only test with 2 J D^2 < m/g, the actual
    # sufficient condition for uniqueness, for orders at most D.
    for m in [101, 509, 999, 4096, 15625, 65535, 120120]:
        for _ in range(150):
            X = rng.randrange(1, m)
            g = gcd(X, m)
            D = rng.randrange(2, 16)
            J = min(200, (m//g-1)//(2*D**2))
            h = rng.randrange(1, m+1)
            survivors = 0
            for j in range(-J, J+1):
                nu = h+j*(m+1)
                order = m//gcd(X*nu, m)
                assert order == (m//g)//gcd(h+j, m//g)
                assert g*order % (m//gcd(nu, m)) == 0
                survivors += order <= D
            assert survivors <= 1
            counts["spacing trials"] += 1
            counts["isolated bins"] += survivors


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("enable assertions")
    for b in [*range(30, 101), 127, 128, 257, 512, 729, 1000, 1001, 2003, 4096]:
        L, m = (b+4)//5, b-1
        for a, c in [(m, m), (1, 0), (m, 1), (1, 1), (m, 0),
                     *((rng.randint(1, m), rng.randint(0, m)) for _ in range(15))]:
            for u in [1, L-1, L//2, rng.randrange(1, L)]:
                check_word(b, a, c, u, L-u)
    spacing()
    for name, value in sorted(counts.items()):
        print(name, value)
    print("largest sampled Fourier norm", round(max_norm, 6))
