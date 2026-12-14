"""Exact finite-field and integer checks. No random floating point comparisons."""
from collections import Counter
from fractions import Fraction
from math import gcd, isqrt
from random import Random

totals = Counter()


def field(order):
    def prime(q):
        return q > 1 and all(q % i for i in range(2, isqrt(q) + 1))
    p = order + 1
    while not prime(p):
        p += order
    factors = [i for i in range(2, order + 1) if order % i == 0 and prime(i)]
    for a in range(2, p):
        r = pow(a, (p - 1)//order, p)
        if all(pow(r, order//q, p) != 1 for q in factors):
            assert pow(r, order, p) == 1
            return p, r
    raise AssertionError


def check_bins(m):
    # e(1/(bM)) is modelled by a primitive bM-th root in a prime field.
    M, b = m**3, m+1
    p, r = field(M*b)
    for h in range(-(b-1)//2 + (b % 2 == 0), b//2 + 1):
        if h == 0:
            continue
        assert -b < 2*h <= b
        table = []
        for j in range(-(M-1)//2 + (M % 2 == 0), M//2+1):
            nu = h + j*b
            ratio = pow(r, -nu, p)
            coeff = (1-pow(ratio, M, p))*pow((1-ratio)*M, -1, p) % p
            table.append((nu, coeff))
            z = Fraction(nu, m)
            assert (z.denominator*h + z.numerator) % b == 0
            for X in [-8, 1, 3, m, m*m - 1]:
                g = gcd(X, m)
                d = m//gcd(nu*X, m)
                assert (m//g)//gcd(j+h, m//g) == d
                assert z.denominator <= g*d
                totals['orders'] += 1
        assert len(table) == M
        for x in range(M):
            digit = x*b//M
            direct = pow(r, h*digit*M, p)
            value = sum(c*pow(r, nu*x*b, p) for nu, c in table) % p
            assert value == direct
            totals['bins'] += 1


def check_chain():
    # Frequencies live in Q, mapped by z -> m*z mod b.
    # With denominator dividing 12, lifted sums have no wrap here.
    m = 12*41
    b = m+1
    prime, root = field(b)
    rng = Random(126)
    for _ in range(7):
        numerators = sorted(rng.sample(range(-30, 31), 16))
        z = {m*i//12 % b: i*pow(12, -1, prime) % prime for i in numerators}
        assert len(z) == len(numerators)
        u = {h: rng.randrange(1, prime) for h in z}
        G, D = [], []
        for d in range(b):
            a = sum(u[h]*pow(root, h*d, prime) for h in z) % prime
            v = sum(z[h]*u[h]*pow(root, h*d, prime) for h in z) % prime
            G.append((3*a**2-2*a**3) % prime)
            D.append((6*v*(a-a**2)) % prime)
        for h in z:
            assert sum((z[h]*G[d]-D[d])*pow(root, -h*d, prime)
                       for d in range(b)) % prime == 0
            totals['chain coefficients'] += 1
    # A torn relation really can invalidate the chain rule.
    # b=5, m=4, modes z=1,-2. Three copies of 1 hit -2 modulo 5.
    assert (4*(3-(-2))) % 5 == 0 and 3 != -2
    assert -2*(-2) != -2*3


def check_drift():
    rng = Random(314159)
    for _ in range(25000):
        m = rng.randrange(2, 2000)
        X, W, A, B = [rng.randrange(-m**3, m**3) for _ in range(4)]
        k = rng.randrange(-m, m)
        def raw(i):
            poly = X*i*(i-1)//2 + A*i+B
            return m*m*poly + m*(W-(i+1)*X) + X  # m^2 F
        nu = rng.randrange(-m*m, m*m)
        z = Fraction(nu, m)
        p, r = z.numerator, z.denominator
        assert (nu*(raw(k+2*r)-raw(k))+2*p*X*m*m) % m**3 == 0
        assert (raw(k+2)-2*raw(k+1)+raw(k)) == m*m*X
        totals['drift steps'] += 1
        q = m//gcd(m, X)
        assert (raw(k+q)-raw(k)) % m**2 == 0
        assert (raw(k+2*q)-2*raw(k+q)+raw(k)) % m**3 == 0
        totals['linear splits'] += 1


def check_roots():
    # Compare the segment reduction with ordinary integer powers.
    rng = Random(122)
    for _ in range(1500):
        b = rng.randrange(9, 1000)
        m = b-1
        L = (b+4)//5
        u = rng.choice([1, L-1, L//2, rng.randrange(1, L)])
        v = L-u
        a, c = rng.randrange(1, b), rng.randrange(b)
        n = 0
        for x in [a]*u + [c]*v:
            n = b*n+x
        for power in (2, 3):
            coeff = {0: 1}
            for _ in range(power):
                new = Counter()
                for i, z in coeff.items():
                    for e, y in [(L, a), (v, c-a), (0, -c)]:
                        new[i+e] += z*y
                coeff = new
            top, number = sorted(coeff), n**power
            digits = []
            while number:
                number, d = divmod(number, b)
                digits.append(d)
            for lo, hi in zip(top, top[1:]):
                X = sum(z for e, z in coeff.items() if e >= hi)
                W = sum(e*z for e, z in coeff.items() if e >= hi)
                for k in range(lo+power+1, min(hi, len(digits))):
                    y = X + m*(W-(k+1)*X)
                    if power == 3:
                        y += m*m*sum(z*(e-k-1)*(e-k-2)//2
                                     for e, z in coeff.items() if e >= hi)
                    rem = y % (m**power)
                    if rem:
                        assert rem*b//m**power == digits[k]
                        totals['nonzero phases'] += 1
                    else:
                        assert digits[k] in (0, m)
                        totals['zero phases'] += 1
        totals['words'] += 1


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('run with assertions enabled')
    for m in range(2, 9):
        check_bins(m)
    check_chain()
    check_drift()
    check_roots()
    for name, number in sorted(totals.items()):
        print(f'{name}  {number:,}')
    print('all checks passed')
