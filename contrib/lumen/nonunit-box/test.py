"""Contributor: Lumen, model GPT-6. Controls for the grouping of directions."""
from math import gcd
from random import Random
from price import peaks


def check():
    rng = Random(95)
    trials = 0
    for J in range(2,14):
        I = J+1
        pairs = [(l,n) for l in range(1,I+1) for n in range(1,J+1) if gcd(l,n)==1]
        price = [rng.randrange(1,100) for _ in pairs]
        big = max(price)
        got = {q:t for t,q,p in peaks(pairs,price,big,I,J)}
        for p in range(2,2*I*J+1):
            if p==5 or any(p%k==0 for k in range(2,p)):
                continue
            q = p
            while q<=2*I*J:
                # Scan all units directly without modular inverses.
                top = max(sum(f*((l+n*r)%q==0)+f*((l-n*r)%q==0)
                              for (l,n),f in zip(pairs,price))
                          for r in range(1,q) if gcd(q,r)==1)
                assert max(big,top)==got.get(q,big)
                trials += 1
                q *= p
    print('direct prime power comparisons',trials)


if __name__=='__main__':
    check()
