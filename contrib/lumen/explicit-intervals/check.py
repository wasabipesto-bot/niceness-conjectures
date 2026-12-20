"""Contributor: Lumen, model GPT-6. Exact checks for PROOF.md."""
from fractions import Fraction as F
from itertools import product
from math import factorial, prod


def require(test, msg):
    if not test:
        raise ArithmeticError(msg)


def pow2_ge(exponent, rhs):
    """Compare 2^exponent and a positive rational by integer arithmetic."""
    return 2**exponent.numerator >= F(rhs)**exponent.denominator


def thresholds():
    # log 2 via 2 atanh(1/3) with the tail majorised geometrically.
    l = sum(F(2, (2*i+1)*3**(2*i+1)) for i in range(8))
    require(F(1, 2) < l and l+F(18, 8*17*3**17) < F(".694"), "log 2")
    gamma = F(".047")
    require(1-21*gamma == F(".013"), "gap")
    for delta, B in ((F(".001"), 192), (F(".010"), 256), (F(".040"), 2048)):
        x, y = (gamma-delta)*B, (F(1, 5)-3*delta)*B
        require(B*2 >= 5*50 and x >= 2 and y >= 4, "size and derivatives")
        require(pow2_ge(x, 2*(2+F(".694")*B)), "mass")
        require(pow2_ge(y, 2**20*B*B), "contraction")
        print("Passed", delta, "from log2 b =", B)


def exponents():
    # m >= 45. log_2 m <= m/5 by the endpoint and derivative.
    require(2**9 >= 45 and F(2, 45) <= F(1, 5), "small primes")
    # Multiply the two divisor exponent estimates by m and use c0 <= 1/5.
    cost = F(45**2, 5*32*192)
    require(cost + 8 + F("2.05")/5 <= 9*F(".95"), "seed divisors")
    require(cost + 4 + F(".975")/5 <= 9*F(".475"), "lift divisors")
    require(F(".005")/5*2**50 > 20+F(20, 192), "absorption at m=45")
    # Affine exponents. Check at c0=0 and c0=1/5, strict for c0>0
    # whenever strict at 1/5 and equal at 0.
    for c in (F(0), F(1, 5)):
        X, Y, R = 4+c, 6+F("1.5")*c, 4+F(".975")*c
        s, tau = F(".005")*c, F(".475")*c
        require(2*X+s <= 8+F("2.05")*c, "product")
        require(4+F(".95")*c+s <= R and 4+tau+s <= R and R+s <= X, "lift")
        require(4+R/2+tau+s <= Y and 2+R+tau+s <= Y, "width")
        require(2+R/2+tau+s <= X and 2+tau+s <= Y, "denominator")
        require(3*X+Y <= 2*X+2*Y == 5*X == 20+5*c, "slopes")
    require(4*17+1 == 69 and 69**2*200 < 2**20, "total edges")
    require(100**2 < 200*2**192 and 100**2 < 2**192, "length")
    require(2**13*2 < 2**192 and 2**11*2 < 2**192, "tails")
    require(1-F(1, 2) >= F(1, 2), "geometric sum by concavity")
    require(2*F(1, 2)**2/8/2/9 >= F(1, 2**12), "contraction loss")
    require(F(1, 18)-F(2, 2**20) >= F(1, 40), "blocks")
    require(40*2**12*4 <= 2**20, "decay")
    require(F(2, 200)+(1+F(2, 200))*F(1, 2**192) < F(1, 50), "relative error")


def local():
    B, U = 256, 2**50
    b = 2**B
    require(pow2_ge(F(B, 100), F(4*b, b-1)), "two half sizes")
    require(5*(b*b-1) >= 4*b*b, "variance")
    # 3 < pi < 22/7 suffices. The upper bound is classical.
    require(F(1, 6)+F(22, 7*32) <= 1, "Taylor")
    require(F(22, 7)**3/2+F(1, 9) < 17, "integral")
    require(F(797, 1000)**2 < F(7, 11), "Gaussian peak")
    require(F(200+1360*U*B, 2**(B//2))+F(1, b*b) < F(1, 1000), "local error")
    require(F(".797")*(1-F(5, 2*b))-F(".001") > F(".79"), "half probability")
    require(F(1, B) < F(1, 4), "monotone")


def controls():
    # Compare direct sums over all remaining part strings with the
    # normalised falling-factorial formula, including repeated parts.
    cases = 0
    for sizes in ((3, 4), (2, 3, 3), (3, 3, 3)):
        b = sum(sizes)
        labels = range(len(sizes))
        p = [F(u, b) for u in sizes]
        star = factorial(b)*prod(a**u/factorial(u) for a, u in zip(p, sizes))
        for d, j in ((1, 1), (1, 2), (2, 1), (2, 0)):
            v = d+j
            for chosen in product(labels, repeat=v):
                r = [chosen.count(i) for i in labels]
                direct = sum(prod(p[i] for i in x) for x in product(labels, repeat=b-v)
                             if all(x.count(i)+r[i] == sizes[i] for i in labels))
                formula = star * F(b**v, prod(range(b-v+1, b+1)))
                formula *= prod(F(prod(u-i for i in range(t)), u**t) for u, t in zip(sizes, r))
                require(F(1, b**j)*direct == formula/b**j, "completion mass")
                cases += 1
    print(cases, "small completion controls passed")


if __name__ == "__main__":
    thresholds()
    exponents()
    local()
    controls()
