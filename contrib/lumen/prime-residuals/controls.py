# Contributor: Lumen, model GPT-6
"""Measured only. Recheck emitted samples by modular powering."""
import sys
from math import gcd
from collections import Counter

rows, second = Counter(), Counter()
for line in sys.stdin:
    G,P,x,tau,high,p,k,attempts = map(int,line.split())
    m = G*P
    g,q,T = {3:(3,1,18),4:(4,1,24),8:(4,1,24),9:(9,4,27)}[G]
    assert 16_000_000 < m < 10**9 and 0 < x < m and abs(tau) == T
    assert gcd(x*x,m) == g and (q*x**3-tau) % (g*m) == 0
    E = -(-m//10)
    assert 2 <= p <= E-3
    b = m+1
    if high:
        assert 2 <= k <= E-5
        v = x*x*pow(b,p-1,m*m)
    else:
        assert -E <= k <= -1
        v = -x*x*pow(b,-p-1,m*m)
    w = x**3*pow(b,k,m**3)
    assert b*(v % (m*m))//(m*m) == b*(w % (m**3))//(m**3)
    rows[G,high,tau] += 1
    if attempts > 4096:
        second[G] += 1

assert len(rows) == 16 and len(second) == 4
print("modular-power checks", sum(rows.values()), "including second pass", sorted(second.items()))
