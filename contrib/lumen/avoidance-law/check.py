"""Contributor: Lumen, model GPT-6. Exact checks, Python 3.10+."""
from collections import Counter
from fractions import Fraction as Q
from itertools import product
from math import gcd, perm

if not __debug__:
    raise SystemExit("Do not disable assertions")


def trials(p, R, n, z, F, *, window=None, direct=False, strong=False):
    b, h, t = p*R, n+1, 2*(n+1)
    M = R**h
    k, m = 1, h + 2
    lower = (1, 2)
    # Freeze a nonempty prefix and leave another digit above the block.
    roots = (b**m - 4*b + 3, b**m - 8*b + 4)
    A, B = (w//b for w in roots)
    initial = lower + tuple(w % b for w in roots)
    assert gcd(p, R) == 1 and len(set(initial)) == len(initial)
    assert z in F and F.isdisjoint(initial) and all(0 < d < b for d in F)
    assert len(F) <= n and 0 not in initial
    u = 1 - Q(len(initial), b)
    banned = {0, *initial}

    # A digit's residue modulo M suffices to update both the current
    # bin and every later offset. Withdraw copies for distinctness.
    counts = [len(range(c, b, M)) for c in range(M)]
    for d in banned:
        counts[d % M] -= 1
    bins = [sum(counts[c::R]) for c in range(R)]
    D = max(abs(Q(s, p)-u) for s in bins)
    by_class = Counter()

    def test_words(i, v, mult):
        if i == n:
            by_class[v % M] += mult
            return
        for c, amount in enumerate(counts):
            if amount:
                counts[c] -= 1
                test_words(i+1, v + b**i*c, mult*amount)
                counts[c] += 1

    test_words(0, 0, 1)
    assert by_class.total() == perm(sum(bins), n)
    for modulus in (R**n, M):
        for c in range(modulus):
            size = max(0, (b**n - c + modulus - 1) // modulus)
            passed = sum(by_class[a] for a in range(c, M, modulus))
            if size:
                D = max(D, abs(Q(passed, size)-u**n))
    if window is not None:
        l, s = window
        assert 2*M <= b**n and M*p**(n-l) <= b**n
        assert M <= b**(n-s) and M*p**(n-s) <= b**(n-l)
        assert 20*t <= 3*p and Q(3, 4) <= u <= 1 and D <= Q(1, 10)
        assert R*p <= p**n

    # Enumerate both prefixes square first. Choices in F stay in the
    # denominators. They are disallowed as outcomes only before the cut.
    for d in F:
        counts[d % M] -= 1
    left = bins.copy()
    hist = [Counter(), Counter()]
    equal = [0, 0]
    other_F = [0, 0]

    def offset(v, i):
        assert v % R**i == 0
        return (v//R**i * pow(p**i, -1, R)) % R

    def visit(a, c, i, mult, den):
        if i == 2*n:
            slots = offset(a, n), offset(c, n)
            same = slots[0] == slots[1]
            denom = den * left[slots[0]] * (left[slots[1]]-same)
            for side, required in enumerate(slots):
                if required != z % R:
                    continue
                other = slots[1-side]
                hits = mult * (left[other]-same)
                hist[side][denom] += hits
                if same:
                    equal[side] += hits
                other_F[side] += mult * sum(d % R == other for d in F - {z})
            return
        j = i//2
        residue = offset(c if i % 2 else a, j)
        size = left[residue]
        assert size > 0
        left[residue] -= 1
        for d in range(residue, M, R):
            amount = counts[d]
            if amount:
                counts[d] -= 1
                v = b**j*d
                visit(a if i % 2 else a-v, c-v if i % 2 else c, i+1, mult*amount, den*size)
                counts[d] += 1
        left[residue] += 1

    visit(A, B, 0, 1, 1)
    if direct:
        # No grouping. Compare the iterated ZMod shifts with the
        # complete block readout, path legality and the full-word law.
        observed = [Counter(), Counter()]
        wrapped = False
        for indices in product(range(p), repeat=t):
            path = []
            words = list(roots)
            den = 1
            for i, a in enumerate(indices):
                slot, j = i % 2, k+i//2
                raw = words[slot] + b**j * R**(m-j) * a
                wrapped |= raw >= b**m
                words[slot] = raw % b**m
                d = words[slot] // b**j % b
                options = [v for v in range(d % R, b, R) if v not in banned and v not in path]
                den *= len(options) if d in options else 0
                path.append(d)
            assert tuple(w % b for w in words) == initial[-2:]
            X, Y = (w // b**k % b**h for w in words)
            assert X % M == A % M and Y % M == B % M
            digits = [w // b**j % b for j in range(h) for w in (X, Y)]
            assert digits == path
            legal = len(set(digits)) == t and banned.isdisjoint(digits)
            assert bool(den) == legal
            for side in (0, 1):
                pick = digits[-2+side] == z and F.isdisjoint(digits[:-2])
                if pick and legal:
                    observed[side][den] += 1
        assert wrapped and observed == hist

    E = 4*(Q(3, 2)**t-1)*(D+Q(t, p))
    cost = n*n + 5*n*len(F) + 2*n+1
    delta = Q(R, p**n) + 3*D + Q(cost, p)
    final = (8*(Q(3, 2)**t-1)*t + 4 + 6*n*n + 2*n+1)*Q(4, 3)**(2*n+1)*(D+Q(1, p))
    for side in (0, 1):
        H = hist[side].total()
        Mref = Q(H, p**t)
        P = sum((Q(cnt, den) for den, cnt in hist[side].items()), Q(0))
        residual = abs(b*u*P-1)
        if window is not None:
            assert abs(u**t*P-Mref) <= E*Mref
            assert b*Mref <= 2 and abs(b*Mref-u**(2*n+1)) <= delta
            assert residual <= (2*E+delta)/u**(2*n+1) <= final
            assert residual <= E + (1+E)*delta/u**(2*n+1)
        if strong:
            assert 0 < equal[side] < H and other_F[side] > 0
            assert final < Q(1, 10)
            # A missing hit or charging it twice must be detectable.
            assert 1 > final and abs(b*u*(2*P)-1) > final
        print(f"p={p} R={R} n={n} slot={side} H={H} equal={equal[side]} "
              f"other_F={other_F[side]} residual={float(residual):.7g} "
              f"bound={float(final) if window is not None else 'outside'}")


trials(5, 12, 1, 29, {29}, direct=True)
trials(5, 4, 1, 19, {19}, direct=True)
trials(7, 4, 1, 7, {7}, direct=True)
trials(9, 2, 1, 8, {8}, direct=True)
trials(27, 1, 1, 5, {5}, direct=True, window=(0, 0))
trials(61, 2, 3, 7, {7, 8, 11}, window=(1, 2))
trials(10000001, 2, 3, 7, {7, 8, 11}, window=(1, 2), strong=True)

# Compare the two sufficient thresholds without constructing huge words.
for n in (800, 1129):
    t = 2*(n+1)
    e = 4*(Q(3, 2)**t - 1)*t
    d = 4 + 6*n*n + 2*n+1
    scale = Q(4, 3)**(2*n+1)
    K = (2*e+d)*scale

    def first_power(value):
        power = 0
        while value(Q(1, 10**power)) >= Q(1, 10):
            power += 1
        return power

    uniform = first_power(lambda x: K*x)
    precise = first_power(lambda x: e*x + (1+e*x)*scale*d*x)
    print(f"n={n} sufficient exponents for <1/10: uniform={uniform} precise={precise}")
