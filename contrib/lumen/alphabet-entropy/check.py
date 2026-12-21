"""Contributor: Lumen, model GPT-6. Rational inequalities and finite model checks."""
from fractions import Fraction as F
from itertools import combinations, product
from math import comb, factorial, prod


def log_interval(x, n=100):
    # x >= 1. Tail bound by dropping all remaining odd denominators.
    z = (F(x)-1)/(F(x)+1)
    assert 0 <= z < 1
    lo = 2*sum(z**j/j for j in range(1,2*n,2))
    return lo, lo+2*z**(2*n+1)/(1-z*z)


# log(141) = 7 log(2) + log(141/128).
cost = (7*log_interval(2)[1]+log_interval(F(141,128))[1])/28 + 5*log_interval(F(141,140))[1]
assert cost < F(213,1000)
assert log_interval(5)[0] > F(1609,1000)
assert (1+log_interval(F(1609,1000))[0])/5 > F(295,1000)
assert 2*F(3,2)*F(1,100)+F(1,200) < F(1,28)
print("verified code exponent < 0.213, reservoir penalty > 0.295")

# Sum words by their unordered leftover alphabet, and also directly by
# a fixed t-element reservoir. This is the uniform model, no root assumption.
for b in range(2,101):
    L = (b+3)//5
    total = comb(b,L)*factorial(b-L)*L**L
    for t in range(L+1):
        fixed = prod(range(L-t+1,b-t+1))*t**L
        ratio = F(comb(L,t),comb(b,t))*F(t,L)**L
        assert fixed == ratio*total
        assert ratio <= F(L,b)**t*F(t,L)**L

# Direct audit of the ratio allowing repeated middle letters.
for b in (7,8,12):
    L = (b+3)//5
    alphabet = range(b)
    for t in range(L+1):
        middle = set(range(t))
        count = sum(middle <= set(S) and set(word) <= middle
                    for S in combinations(alphabet,L) for word in product(S,repeat=L))
        assert count == comb(b-t,L-t)*t**L
print("fixed-set ratios checked for bases 2 to 100 and by enumeration at 7, 8, 12")
