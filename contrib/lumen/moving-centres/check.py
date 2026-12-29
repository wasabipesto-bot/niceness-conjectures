"""Contributor: Lumen, model GPT-6. Exact controls for the change of centre."""
from fractions import Fraction as Q
from itertools import product
from math import prod

if not __debug__:
    raise SystemExit("Run without -O")


def lam(b, i):
    return Q(b-2*i, b)


def target(b, due, weighted, w, j):
    if not weighted:
        return lam(b, j)**len(due)
    return w * prod(lam(b, min(j, t)) for t in due)


def centres():
    checked = strict = still = wrong = 0
    for b in (6, 10, 13):
        for i in range(b//2):
            # Include deadlines exactly on either side of the final step,
            # earlier deadlines, and deadlines strictly past both endpoints.
            for k in range(4):
                for due in product(range(i+3), repeat=k):
                    for weighted, w in ((False, Q(1, 3)), (True, Q(0)),
                                        (True, Q(2, 3)), (True, Q(1))):
                        u = [target(b, due, weighted, w, d) for d in range(i+2)]
                        a = sum(t > i for t in due) if weighted else k
                        amp = w if weighted else Q(1)
                        assert u[i+1] == u[i]*(lam(b, i+1)/lam(b, i))**a
                        loss = u[i]-u[i+1]
                        assert 0 <= loss <= amp*Q(2*a, b)
                        for j in range(i+1):
                            approx = 2*a*u[j]/(b*lam(b, j))
                            error = approx-loss
                            bound = amp*Q(4*a*(k-1)*(i+1-j), b*b)
                            assert 0 <= error <= bound
                            assert 0 <= u[j]-u[i] <= amp*Q(2*k*(i-j), b)
                            checked += 1
                            strict += error > 0
                            still += not a
                            # Wrong convention includes coordinates due at i.
                            if weighted:
                                wrong += u[i+1] != u[i]*(lam(b, i+1)/lam(b, i))**sum(
                                    t >= i for t in due)
    assert strict and still and wrong
    print("centre cases, positive errors, inactive, wrong cutoff errors",
          checked, strict, still, wrong)


def signed():
    # Specialize exp(t*x) with t = ± 6*b^k log 2. Both signs and
    # exponentials are then checked as exact integer powers of two.
    b, i = 6, 2
    count = twice = losses = 0
    for k in range(3):
        atoms = ((tuple(range(1, k+1)), Q(1, 3)),
                 (tuple(range(k, 0, -1)), Q(1, 6)))
        w = sum(m for _, m in atoms)
        for due in product(range(i+3), repeat=k):
            for old in ((4, 5, 4, 5), (3, 4, 1, 5), (1, 2, 3, 4)):
                for square, cube in product(range(b), repeat=2):
                    d = old+(square, cube)

                    def live(x, depth):
                        return all(z and z not in d[:2*min(t, depth)] for z, t in zip(x, due))

                    def value(depth):
                        return sum((m for x, m in atoms if live(x, depth)), Q(0))

                    lost = Q(0)
                    for x, m in atoms:
                        if live(x, i):
                            hits = sum(z in (square, cube) and t > i for z, t in zip(x, due))
                            if hits:
                                lost += m
                                twice += hits > 1
                    assert value(i)-value(i+1) == lost
                    losses += lost > 0
                    for weighted in (False, True):
                        u = target(b, due, weighted, w, i)
                        v = target(b, due, weighted, w, i+1)
                        for s in (-1, 1):
                            def exponential(q):
                                power = s*6*b**k*q
                                assert power.denominator == 1
                                return Q(2)**int(power)

                            first = exponential(value(i)-u)
                            second = exponential(value(i+1)-v)
                            assert second-first == first*(exponential(u-v-lost)-1)
                            count += 1
    assert twice and losses
    print("signed cases, positive loss paths, double-hit atoms", count, losses, twice)


if __name__ == "__main__":
    centres()
    signed()
