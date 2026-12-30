# Contributor: Lumen, model GPT-6
"""Exact rational diagnostics for the resonant shell, including noncubes."""
from collections import Counter, defaultdict
from fractions import Fraction as Q
from math import ceil, floor

stats = Counter()


def direct(K, beta):
    # Closed square, then impose the two different shell endpoints.
    out = set()
    for u in range(-2*K, 2*K+1):
        for v in range(-2*K, 2*K+1):
            if not (v and K <= max(abs(u), abs(v)) < 2*K):
                continue
            t = Q(-u, 3*v)
            if not Q(1, 4) <= t <= 1:
                continue
            x = beta*u*u/(3*v)
            d = abs(x-round(x))
            # d <= 2 min(beta, K^(-1/3)).
            if d <= 2*beta and d**3*K <= 8:
                out.add((u, v))
                stats["ties"] += d == Q(1, 2)
                stats["radius equality"] += d == 2*beta or d**3*K == 8
                stats["left vertex"] += t == Q(1, 4)
                stats["right vertex"] += t == 1
                stats["lower edge"] += max(abs(u), abs(v)) == K
    return out


def grouped(K, beta):
    # Use positive magnitudes and the sign forced by the location.
    # Collect all witnesses in the closed interval, allowing overlaps.
    out = set()
    for b in range(1, 2*K):
        buckets = defaultdict(list)
        start = max((3*b+3)//4, K if b < K else 1)
        for a in range(start, min(3*b, 2*K-1)+1):
            assert K <= 3*b
            x = beta*a*a/(3*b)
            assert x <= 2*beta*K
            for z in range(ceil(x-2*beta), floor(x+2*beta)+1):
                if abs(x-z)**3*K <= 8:
                    assert abs(z) <= floor(4*beta*K)
                    buckets[z].append(a)
        indices = set()
        for z, bucket in buckets.items():
            assert len(bucket) <= 9 and bucket[-1]-bucket[0] <= 8
            for i, j in zip(bucket, bucket[1:]):
                assert beta*(j*j-i*i)/(3*b) >= beta*(j-i)/2
            indices.update(bucket)
        assert len(indices) <= (8*beta*K+1)*9
        if beta**3*K <= 1:
            assert len(indices)**3 <= 81**3*K**2
        for a in indices:
            out.add((-a, b))
            out.add((a, -b))
    return out


def small_shells():
    for K in [1, 2, 3, 4, 5, 7, 8, 12, 16, 27, 32, 64, 65]:
        for beta in map(Q, ("1/200", "1/9", "1/6", "1/4", "1/3", "1/2", "3/4", "1")):
            A, B = direct(K, beta), grouped(K, beta)
            assert A == B
            assert all((-u, -v) in A for u, v in A)
            assert len(A)**3 <= 500**3*K**5  # trivial bound on these bounded shells
            stats["shells"] += 1
            stats["pairs"] += len(A)
    for key in ("ties", "radius equality", "left vertex", "right vertex", "lower edge"):
        assert stats[key] > 0


def scales():
    # Exact comparisons after cubing or squaring nonnegative expressions.
    for m in (1, 2, 3, 4, 10, 101, 100000):
        for sign in (-1, 0, 1):
            K = (10*m)**3+sign
            H = m-int(sign < 0)
            assert (10*H)**3 <= K < (10*(H+1))**3
            if K < 8000:
                assert (5*K)**3 <= 100**3*K**2
                stats["bounded"] += 1
                continue
            assert H >= 1 and K <= (20*H)**3 and (4*H)**3 <= K
            assert (4*K+1)**3 <= (100*H)**3*K**2
            for beta in (Q(1, 10*m+1), Q(1, 10*m), Q(1, 10*m-1), Q(1)):
                if beta**3*K <= 1:
                    assert ((8*beta*K+1)*9)**3 <= 81**3*K**2
                    stats["spacing"] += 1
                if beta**3*K == 1:
                    stats["transition"] += 1
                if beta**3*K < 1:
                    continue
                for v in ((K+2)//3, K, 2*K-1, 2*K):
                    L = 2*beta/(3*v)
                    assert L*K <= 2 and (3*L*K)**3*K >= 1
                    assert (H*L)**3*K**2 <= 1
                    assert (64*H*L)**3*K**4 >= 1
                    stats["Fourier scales"] += 1


if __name__ == "__main__":
    small_shells()
    scales()
    print("checks passed", dict(stats))
