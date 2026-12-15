"""Exact integer checks of greedy transitions, congruence fibres and denominators."""
from collections import Counter
from fractions import Fraction as F
from math import factorial, gcd
from random import Random


def transition(b, a, B):
    # k >= 2, B = b**k. C and E are the two unreduced quotients.
    C, E = a*a//B, a**3//B
    c, f = C % b, E % b
    for d in range(b):
        A, J = (c-2*d) % b, (f+3*d) % b
        p = (C//b + 2*d + (c-2*d)//b) % b
        q = (E//b - 6*d + (f+3*d)//b) % b
        yield d, A, J, p, q


def carries():
    rng = Random(271)
    lines = digits = peak = 0
    for b in range(5, 101):
        for k in (2, 3, 4, 7, 19):
            B = b**k
            for _ in range(6):
                a = b-1 + b*b*rng.randrange(B//(b*b))
                I = (3*(a*a//B)+2*(a**3//B)) % b
                cnt, pa, pb = Counter(), Counter(), Counter()
                for d, A, J, p, q in transition(b, a, B):
                    x = a+d*B
                    assert (A, J) == (x*x//B % b, x**3//B % b)
                    assert (p, q) == (x*x//(B*b) % b, x**3//(B*b) % b)
                    assert (3*A+2*J) % b == I
                    assert (A+J-a**2//B-a**3//B) % b == d
                    cnt[(3*p+2*q) % b] += 1
                    pa[p % 2] += 1
                    pb[q % 3] += 1
                    digits += 1
                assert b % 2 or min(pa[0], pa[1]) == b//2
                assert b % 3 or min(pb[0], pb[1], pb[2]) == b//3
                peak = max(peak, max(cnt.values()))
                assert peak <= 72
                lines += 1
    print("carry lines", lines, "extensions", digits, "max multiplicity", peak)


def greedy():
    rng = Random(272)
    paths = steps = fallback = hits = 0
    for b in (35, 42, 54, 60, 72, 89, 96, 120, 150, 175, 210, 256, 300):
        s = b//5
        for _ in range(3):
            a, B = b-1, b*b
            used = {1, b-2, b-1, 2}
            success = True
            for k in range(2, s):
                good = []
                valid = 0
                # alpha_* = 1/4, beta = 1/16. Exact one-step lookahead.
                for d, A, J, p, q in transition(b, a, B):
                    if A == J or A in used or J in used:
                        continue
                    valid += 1
                    new = used | {A, J}
                    count = 0
                    for e in range(b):
                        y, z = (p-2*e) % b, (q+3*e) % b
                        if y != z and y not in new and z not in new:
                            count += 1
                        if 16*count >= b:
                            good.append((d, A, J))
                            break
                if 16*valid >= b and 32*len(good) >= b:
                    d, A, J = rng.choice(good)
                else:
                    fallback += 1
                    d, A, J, _, _ = rng.choice(list(transition(b, a, B)))
                success &= A != J and A not in used and J not in used
                used.update((A, J))
                a += d*B
                B *= b
                steps += 1
            low = {a**e//b**k % b for k in range(s) for e in (2, 3)}
            assert low == used and (len(low) == 2*s) == success
            paths += 1
            hits += success
    print("sample paths", paths, "steps", steps, "fallback", fallback, "all distinct", hits)


def fibres():
    cases = pairs = 0
    # Multiset of all positive differences with their original starting roots.
    for b in range(3, 14):
        for s, T in ((1, 1), (2, 1), (1, 2), (2, 2)):
            X, S, P, Q = b**T, b**s, b**(T+s), b-1
            H = b//2
            for r in range(Q):
                actual = Counter()
                for a in range(S):
                    F_a = [H*P+a+x*S for x in range(X) if (H*P+a+x*S) % Q == r]
                    assert abs(len(F_a)*Q-X) <= Q
                    for i, n in enumerate(F_a):
                        for m in F_a[i+1:]:
                            assert (m-n) % (S*Q) == 0
                            actual[n, (m-n)//(S*Q)] += 1
                predicted = Counter((n, h) for h in range(1, X//Q+1)
                                    for n in range(H*P, (H+1)*P-h*S*Q) if n % Q == r)
                assert actual == predicted
                cases += 1
                pairs += sum(actual.values())
    print("fibre identities", cases, "ordered positive differences", pairs)


def denominators():
    rng = Random(273)
    count = 0
    for b in (6, 10, 12, 18, 24, 30, 36, 42, 60, 64, 72, 90, 97, 120, 210):
        for _ in range(1000):
            T = rng.randint(25, 130)
            j = rng.randint(1, 8)
            # Shifted levels l-s.
            levels = sorted(rng.sample(range(T, 4*T), j), reverse=True)
            R = b**2
            hs = [rng.randrange(1, R)*rng.choice((-1, 1)) for _ in levels]
            if j > 1 and hs[0] % b == 0:
                hs[0] += 1
            den = b**levels[0]
            num = sum(h*b**(levels[0]-l) for h, l in zip(hs, levels))
            q = den//gcd(num, den)
            assert (q*j*R)**j >= b**T
            count += 1
    # Coefficient losses and forces of integrality in §2.
    assert 5+8 < 20 and 2+5 == 7 and 17+2*7+1 == 32 and 2+2*2+1 == 7
    assert max(32, 30, 2*7, 17+7) < 1000
    print("denominators", count)


def constants():
    # Alternating series at 3/5, and log(3/5) from 2*atanh(-1/4).
    x = F(3, 5)
    even = sum((-x)**i/factorial(i) for i in range(11))
    odd = even - x**11/factorial(11)
    assert F(670713, 10**6) < 1-x*even < 1-x*odd < F(670714, 10**6)
    t = F(1, 4)
    partial = 2*sum(t**i/i for i in range(1, 16, 2))
    rem = 2*t**17/(17*(1-t*t))
    assert F(935046, 10**7) < 1-x-x*(partial+rem) < 1-x-x*partial < F(935047, 10**7)
    print("theta > 0.670713 and cost < 0.0935047")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Assertions must be enabled.")
    carries()
    greedy()
    fibres()
    denominators()
    constants()
