"""Contributor: Lumen, model GPT-6. Exact controls only, issue 201."""
from fractions import Fraction
from math import gcd, isqrt, prod


def components(b):
    for p in range(2, isqrt(b) + 1):
        if b % p:
            continue
        e = 0
        while b % p == 0:
            e += 1
            b //= p
        yield p, e
        if b == 1:
            return
    if b > 1:
        yield b, 1


def cuts():
    count = 0
    for u, v in [(1, 20), (2, 43), (1, 137)]:
        for b in range((20 * v + u - 1) // u, 8001):
            g = 3 * u * ((b + 3) // 5) // v
            for w in range(g // 2 + 1):
                assert u * b <= 4 * v * (g - w)
                count += 1
    # The cut restriction matters. A coefficient 3 in place of 4
    # would also be too small for the actual window.
    g = 3 * ((400 + 3) // 5) // 20
    assert 4 * 20 * (g - (g // 2 + 2)) < 400
    assert 3 * 20 * (g - g // 2) < 400
    print("allowed cuts", count)


def rationals():
    count = 0
    for b in range(2, 91):
        for a in range(1, 5):
            A = b**a
            fail = min(p ** (e * a + 1) for p, e in components(b))
            assert gcd(Fraction(A, fail).denominator, b) > 1
            for q in range(1, min(512, fail - 1) + 1):
                for r in (-17, -1, 0, 1, 6):
                    x = Fraction(r * A, q)
                    y = x % 1
                    assert 0 <= y < 1 and gcd(y.denominator, b) == 1
                    assert y.denominator <= q and (x - y).denominator == 1
                    count += 1
    print("signed fractions", count)


def margins():
    # Component threshold 2^200. Work with exponents for the largest examples.
    for m in [192, 193, 255, 256, 1000, 10000]:
        for i in range(6 * m, 6 * m + 6):
            r = i - m
            assert 8 * i + 7 <= 50 * (m - 1)
            for p in (2, 3, 5, 17, 97):
                e = 1
                while p**e < 2**200:
                    e += 1
                assert p**((e + 2) // 3) // 4 >= 1000 * 2314**2
                for f in (e, e + 1, 100000):
                    assert ((f * r + 1)**16).bit_length() <= 200 * m
    ps = [p for p in range(2, 450) if list(components(p)) == [(p, 1)]]
    powers = []
    for p in ps:
        A = p
        while A < 2**3000:
            A *= p
        powers.append(A)
    b = prod(powers)
    assert b % 20 == 0 and 2**120000 <= b
    assert max(powers)**40 < b
    print("all components below fortieth root", len(ps))
    # At b = A^40 the old power comparison can be tight.
    assert 4**40 == (2**40)**2
    # H^40 <= b^a alone does not suffice. Here a = 1, H = 4.
    b = 2 * 3**51
    assert 4**40 <= b and gcd(b, Fraction(b, 4).denominator) == 2


def periodic():
    # Cross-check the finite local product and a progression for toy cutoffs.
    for K in (6, 8, 10):
        step = 1
        density = Fraction(1)
        for p in range(2, K):
            if list(components(p)) != [(p, 1)]:
                continue
            power = p
            while power < K:
                power *= p
            step *= power
            units = {2: Fraction(1, 4), 5: Fraction(3, 5)}.get(p, Fraction(p-1, p))
            density *= units + Fraction(1, power)
        def eligible(b):
            return b % 4 != 3 and b % 5 != 1 and all(p**e >= K for p, e in components(b))
        good = sum(eligible(b) for b in range(1, step + 1))
        assert good == density * step
        assert all(eligible(step * j) for j in range(1, 101))
        print("cutoff, period, accepted", K, step, good)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("assertions must be enabled")
    cuts()
    rationals()
    margins()
    periodic()
