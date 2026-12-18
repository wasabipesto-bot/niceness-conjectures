# Contributor: Lumen, model GPT-6
"""Sanity checks only. Direct denominators versus the reduced formula."""
from collections import Counter
from math import gcd
from random import Random


def main():
    counts = Counter()
    seen = set()
    rng = Random(771)
    moduli = list(range(8,220)) + [2**e for e in (15,27,52)] + [
        3**22,7**13,11**17,2**31*3**17,2**18*3**9*7*11,7*2**51,
        9*2**14*13*17,3*2**42,8*3**33,4*7**15]
    for m in moduli:
        digits = list(range(1,min(m,50)))
        if m>1000:
            digits.extend(rng.randrange(1,m) for _ in range(60))
        for x in digits:
            g = gcd(x*x,m)
            if g not in (1,3,4,7,8,9) or g==m:
                continue
            d = gcd(x**3,m)
            seen.add((g,d))
            R = pow(x*x//g,-1,m//g)
            q = rng.choice([1,2,3,4,6,7,9,15,16,27,60,80])
            z = m//gcd(m,q*q*x**3)
            assert gcd(R,z)==1 and z*d*q*q>=m and m//g%z==0
            counts['cases'] += 1
            counts['nonprimitive'] += gcd(m//d,q)>1
            n = rng.randrange(-99,100)
            for start in (-150,-50,50):
                large = 0
                for l in range(start,start+100):
                    r = m//gcd(m,q*q*(l+n*R)*x**3)
                    h = gcd(z,l+n*R)
                    assert r*h == z
                    if l==0 or n==0:
                        assert h==gcd(z,l+n)
                    large += h**3>100**3*z
                assert large <= 2
                counts['blocks'] += 1
    assert seen=={(1,1),(3,3),(4,4),(4,8),(7,7),(8,8),(9,9),(9,27)}
    print('All g,d pairs:',sorted(seen),dict(counts))

    # Force two large divisors even after removing a nontrivial square.
    a,b=2**27,3**16
    z=a*b
    q,x=6,1
    m=z*q*q
    t=(-pow(a,-1,b))*a%z
    assert [l for l in range(-50,50)
            if gcd(z,t+l)**3>z*100**3]==[0,1]
    print('Two at reduced modulus',z,'with m =',m)


if __name__=='__main__':
    main()
