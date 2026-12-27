"""Contributor: Lumen, model GPT-6. Exact controls for issue 195."""
from collections import Counter
from math import gcd
from pathlib import Path
from random import Random
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[3] / "W3" / "c4a"))
from pinned import join_passes, join_window, root_len


def divisors(b, s):
    """Divisors of b**s, including 1."""
    out = [1]
    p = 2
    while b > 1:
        a = 0
        while b % p == 0:
            b //= p
            a += 1
        out = [d * p**i for d in out for i in range(a*s + 1)]
        p += 1
    return out


def levels(b, s, e, d):
    B = b**s
    H, k = 1, 0
    for _ in range(1 + (s-1).bit_length()):
        C, K = b**k, d*H
        assert 0 <= k < s-e and K % C == 0
        T = B*C // gcd(B*C, K*K)
        assert B % (K*T) == 0 and (K*T)**2 >= B*C
        yield H, k, T
        H *= T
        if k == s-e-1:
            assert B // (d*H) <= b
            return
        k = min(s-e-1, (s+k)//2)
    raise AssertionError("schedule")


def cyclic():
    # Direct double averages versus the count of offset pairs.
    checks = 0
    for N in range(2, 27):
        for D in range(1, N+1):
            if N % D:
                continue
            M = N//D
            for J in range(1, N//2+1):
                for shift in range(M):
                    pairs = sum((j-i-shift) % M == 0 for i in range(J)
                                for j in range(J))
                    hits = sum((-t) % N < J and (shift+M*v-t) % N < J
                               for v in range(D) for t in range(N))
                    assert hits == pairs
                    assert 4*(M*hits-J*J) <= M*M
                    checks += 1
    print("cyclic counts", checks)


def pinned():
    checked = passed = 0
    for b in range(2, 32):
        L = root_len(b)
        s = L//2
        B = b**s
        for n in range(b**(L-1), min(b**L, b**(L-1)+8000)):
            x, y = divmod(n, B)
            w = join_window(b, x, y)
            assert w == [n**3 // b**(L+k) % b for k in range(s)]
            checked += 1
            if join_passes(b, x, y) and s:
                assert y*y % b not in w and y % b
                passed += 1
    assert passed
    print("pinned pairs, passing with s positive", checked, passed)


def sample():
    rng = Random(195)
    count = repeats = steps = long_period = 0
    for b in [2, 3, 4, 6, 10, 12, 15, 18, 30, 42, 60]:
        for s in [2, 3, 5, 8, 13]:
            B = b**s
            ds = divisors(b, s)
            for e in (0, 1):
                F = b**(e+1)
                for d in ds:
                    chain = list(levels(b, s, e, d))
                    steps += len(chain)
                    if len(ds) > 120 and d not in (1, B) and rng.randrange(10):
                        continue
                    for H, k, T in chain:
                        C, K = b**k, d*H
                        N = B*B*F*C
                        r = rng.randrange(F*H)
                        z = rng.randrange(B//d)
                        u = z % H + H*rng.randrange(B//K)
                        j = rng.randrange(4*T)
                        w = (z*z-u*u)//H

                        def phase(v, a):
                            y = d*a
                            n = (r+F*H*v)*B+y
                            return (n**3 - (y*y % b)*(N//b)) % N

                        inc = 3*F*H*B*d*d*z*z
                        assert (phase(j, z)-phase(0, z)-j*inc) % N == 0
                        assert ((phase(j, z)-phase(j, u)-phase(0, z)+phase(0, u))
                                - 3*F*B*K*K*j*w) % N == 0
                        slope = (phase(1, z)-phase(1, u)-phase(0, z)+phase(0, u))
                        D = T//gcd(T, 3*w)
                        assert N//gcd(N, slope) == D
                        repeats += j >= T
                        long_period += T*inc % N != 0
                        count += 1
    assert long_period and repeats
    print("levels, sampled pairs, repeated periods, single phases changing after T",
          steps, count, repeats, long_period)


def projection():
    # Genuine cube values on structured inputs, including higher nodes.
    # Select one unit per occupied z class. Compute the integral over t
    # via pairwise intersection lengths on the circle.
    cases = rows = selected = 0
    for b, s in ((2, 5), (3, 4), (4, 3), (6, 3), (10, 2)):
        B = b**s
        for e in (0, 1):
            F = b**(e+1)
            for d in divisors(b, s):
                for H, k, T in levels(b, s, e, d):
                    N = B*B*F*b**k
                    J = N//(2*b)
                    Z = [z for z in range(1, H*T+1, H) if gcd(z, B//d) == 1]
                    # Lift to any available representative in [0,B/d).
                    Z = [(z % (H*T)) + H*T*(B//(d*H*T)-1) for z in Z]
                    n = len(Z)
                    assert len(set(Z)) == n and 3*b*J >= N
                    total = good = 0
                    for z in Z:
                        orders = Counter(T//gcd(T, 3*((z*z-u*u)//H)) for u in Z)
                        assert sum(m*(T//D)**2 for D, m in orders.items()) <= 18*b*b*T*T
                    for j in range(T):
                        x = F*H-1 + F*H*(j+T*(j % 3))
                        vals = [((x*B+d*z)**3 - ((d*z)**2 % b)*(N//b)) % N for z in Z]
                        # V = N^2 times variance over t.
                        counts = Counter(vals)
                        V = N*sum(a*c*max(0, J-min(abs(v-w), N-abs(v-w)))
                                  for v, a in counts.items() for w, c in counts.items())
                        V -= (n*J)**2
                        assert V >= 0
                        if min(vals) >= N//b:
                            assert 27*b**3*V >= n*n*N*N
                            good += 1
                        total += V
                    assert 4*total <= T*n*18*b*b*N*N
                    assert good*n <= 122*b**5*T
                    cases += 1
                    rows += T
                    selected += good
    assert selected
    print("projections, period rows, avoiding rows", cases, rows, selected)


if __name__ == "__main__":
    assert __debug__
    cyclic()
    pinned()
    sample()
    projection()
