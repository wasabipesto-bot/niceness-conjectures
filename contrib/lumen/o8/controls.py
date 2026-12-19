# Contributor: Lumen, model GPT-6
"""Sample controls for #107. Adapted from 3179557, plus the s=4 sweep."""
import sys
from math import gcd, isqrt
from collections import Counter


def check(P, x, high, p, k):
    m = 8*P
    E = (2997*P+4999)//5000
    b = m+1
    assert 2 <= p <= E-3
    if high:
        assert 2 <= k <= E-5
        v = x*x*pow(b,p-1,m*m)
    else:
        assert -E <= k <= -1
        v = -x*x*pow(b,-p-1,m*m)
    w = x**3*pow(b,k,m**3)
    assert b*(v % (m*m))//(m*m) == b*(w % (m**3))//(m**3)


cases, second = Counter(), Counter()
for line in sys.stdin:
    Q,P,x,tau,high,p,k,attempts = map(int,line.split())
    m = 8*P
    assert 1_890_000 <= P < 200_000_000 and 0 < x < m and x%2 == 0
    A, r = divmod(Q*x**3-tau,8*m)
    assert r == 0 and gcd(A,Q) == 1 and x*x % m != 4
    assert tau%8 == 0 and gcd(x*x,m) in (4,8)
    check(P,x,high,p,k)
    cases[Q,tau,high] += 1
    if attempts > 4096:
        second[Q] += 1
assert len({(q,abs(t),high) for q,t,high in cases}) == 20
assert {t > 0 for _,t,_ in cases} == {False,True}
print("power checks",sum(cases.values()),"second pass", sorted(second.items()))

# Search just the interval and progression from the written sweep.
def special(P,e,high):
    x = 4*P+2*e
    m = 8*P
    B = x*x//m
    lo, hi = (56,58) if high == (e < 0) else (10,14)
    for j in (3,4):
        for i in range(2*isqrt(P)//5+1):
            k = (1 if high else -1)*(j+4*i)
            z = (m+1)*((x**3*pow(m+1,k,m**3)) % m**3)//m**3
            cut = m-4 if high else 4
            off = B-4 if high else 3-B
            p, r = divmod((z-(z>cut)-off)%m,4)
            if not r and lo*P <= 100*p <= hi*P:
                check(P,x,high,p,k)
                return
    raise AssertionError((P,e,high))


for P in (1_890_019,1_999_993,12_000_001,199_999_991,200_000_001):
    for e in (-1,1):
        for high in (0,1):
            special(P,e,high)
print("20 special sweeps passed (odd P, primality unnecessary)")
