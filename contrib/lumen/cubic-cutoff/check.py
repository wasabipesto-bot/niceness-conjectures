"""Contributor: Lumen, model GPT-6. Run with python3 -I check.py."""
from fractions import Fraction as F
from itertools import product


def require(condition, name):
    if not condition:
        raise ArithmeticError(name)


def constants():
    # Elementary bounds for pi by Machin's formula and alternating remainders.
    def atan(n, terms):
        return sum(F((-1)**i, (2*i + 1) * n**(2*i + 1)) for i in range(terms))
    require(F("3.14") < 16 * atan(5, 6) - 4 * atan(239, 3), "lower pi")
    require(16 * atan(5, 7) - 4 * atan(239, 2) < F(22, 7), "upper pi")
    # log 2 = 2 atanh(1/3). Majorise the tail by a geometric series.
    approx = sum(F(2, (2*i + 1)*3**(2*i + 1)) for i in range(8))
    require(F(1, 2) < approx < approx + F(18, 8*17*3**17) < F(".694"), "log 2")


K, U = 125, 2**50
b, D = 2**K, 16*U
X, Y, R = map(F, ("4.20", "6.30", "4.195"))
slack = F(".001")
tau0, tau1 = F(".19"), F(".095")


def inverse():
    # 2^20 b^20 <= T^.001 and Lambda >= 1+3 log M from log M <= b log b.
    require(20 + F(20, K) <= U*slack and 1+3*b*b <= b**3, "absorption")
    cost = F(6*2**45, K*U)
    require(F("8.41")/45 + cost <= tau0 and R/45 + cost <= tau1, "divisors")
    # H >= T^X/2, R/H <= 2 T^(4.195-4.20), L^2 <= 4 T^(2X).
    require(2*X + slack <= F("8.41") and R + slack <= X, "block length")
    require(2*27*2 < 2**20 and 4 < 2**20, "27R/H and initial product")
    # Coefficients of 1/r, 1/L and r/L^3 in (4) after expansion.
    require(10 + 16*(2+4+1+2) <= 256 and R-tau0-slack > 4, "initial block")
    require(10+16*4 <= 100 and X-slack > 4 and 4+tau1+slack <= R, "lift")
    require(2*2*100 <= 2**20 and 32 <= 2**20, "lift factors")
    # M >= T^Y. Good shifts of weight >= 1/(8T^2).
    require(Y > 2 + slack and F(1, 2)-F(1, 8)-F(1, 8) >= F(1, 4), "good shifts")
    require(1+8+2 <= 16 and 4*4 == 16 and 12+9 <= 32 and 8 <= 32, "class")
    # g/eta, g M epsilon/eta and u. Absorb 2^20 b^20 only once per bound.
    a, v = tau1 + 4 + R/2, tau1 + 2 + R
    require((a, v) == (F("6.1925"), F("6.290")), "error exponents")
    require(2+tau1+slack <= Y and 2*16*16 <= 2**20, "H prime")
    require(max(a, v)+slack <= Y and 32*1024 <= 2**20, "spacing tolerance")
    require(2+R/2+tau1+slack <= X and 32*16 <= 512, "square denominator")
    require(16*16*2*1024 <= 2**20 and 4+F(3, 2) <= 20, "square radius")
    require(R+slack <= X and 64 <= 2**20, "cube")


def envelope():
    # (1+log b)/b is decreasing. Bound it and pi/b at K.
    log2 = F(".694")
    require((1+K*log2)/b <= slack and F(22, 7*b) <= slack, "tiny terms")
    # J <= j0 + j1 log b.
    j1 = 2/F("3.14")
    j0 = j1 + 1 + F(1, 2) + slack + F(22, 7*8) + slack/4
    require(2+slack+(1+slack)*j0 <= 5 and (1+slack)*j1 <= F(".64"), "weight")
    require(2+slack+(2+slack)*j0 <= 10 and (2+slack)*j1 <= F("1.28"), "free")
    require(3*X+Y <= 21 and 2*X+2*Y <= 21 and 5*X == 21, "mass slopes")
    require(4 <= K and 10 <= K and 3+4+F(10, K) <= 8, "word intercepts")
    G = 5 + F(".64")*log2*K
    require(G**421 < b**20 and F(421, 20*K) < F(1, 2), "endpoint and derivative")
    require(2*1023**421 > 1024**421 and 22+K*(1-U//421) < -2*K, "small tail")
    print("G^421 / b^20 at the endpoint is below", (10**6*G**421 // b**20 + 1),
          "millionths (using the majorant)")


def comparison():
    # Check all inequalities in sufficiency form, increasing b or b/log b.
    require((b-11) >= 5*(Y*U+2), "M")
    require(X <= 5 and Y <= 7 and 10*U+1 < D and 7*U+3 < D, "edges")
    require(10 + 21*U <= F("21.05")*U, "edge mass")
    require(7*U-D-1 == -9*U-1 and 2-9*U <= -3*U, "dyadic")
    # floor((w-2D)/(5U+1)) >= b/(20U) by subtracting 1 before comparison.
    require(40*U > 5*(5*U+1), "increasing block margin")
    require(20*U*(2*b-7-10*D-5*(5*U+1)) >= 5*b*(5*U+1), "blocks")
    require(b >= 2000*U**2*K*F(".694"), "exponential decay")
    require(11-2*U*K < -2*K, "large tail")
    require(12*D <= b and 797**2*11 < 7*1000**2, "Wallis")
    require(797*(b-1)*(b-32*D**2)-2000*b > 790*b*b, "central probability")


def controls():
    # Diagnostic only. Check translated coefficient cancellation for signed
    # inputs, and one complete residue period in the lifting calculation.
    from math import gcd
    count = 0
    for r in range(1, 51):
        for h in range(1, 61):
            g = gcd(r, h)
            q, j = r//g, h//g
            for a in range(1, r+1):
                if gcd(a, r) == 1:
                    require(sorted((j*a*i) % q for i in range(q)) == list(range(q)),
                            "residue permutation")
            for c, first, s, t in product((2, 7), (0, 5), (-2, 3), (-1, 2)):
                cubic = c**3*t
                square = c**2*(s+3*first*t)
                A, B = 3*h*cubic, 2*h*square + 3*h**2*cubic
                require(c*(2*q*B)-(c*h+2*first)*(2*q*A) == 4*r*j*c**3*s,
                        "translation")
                count += 1
    print(count, "signed coefficient controls passed")


if __name__ == "__main__":
    constants()
    inverse()
    envelope()
    comparison()
    print("All exact sufficient inequalities passed at k =", K)
    controls()
