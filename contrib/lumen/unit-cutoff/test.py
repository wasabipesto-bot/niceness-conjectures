# Contributor: Lumen, model GPT-6
"""Tests of the two denominator savings. No floating point decisions."""
from math import gcd


def blocks():
    total = double = 0
    # Every signed translate modulo m. There is no unit restriction on t.
    for m in list(range(2,600))+[1024,2048,2592,2187,3125,5005,8192,9936]:
        for L in (2,3,4,8,16,64,256):
            large = [int(gcd(j,m)**3 > m*L**3) for j in range(m)]
            n = sum(large[j%m] for j in range(L))
            for i in range(m):
                assert 0 <= n <= 2
                total += 1
                double += n==2
                n += large[(i+L)%m]-large[i]
    assert double>0
    print('blocks, with two exceptions',total,double)
    # CRT forces simultaneous large divisors on this actual unit line,
    # R=X=x=1, with opposite signed blocks included.
    a,b = 2**28,3**17
    m = a*b
    t = a*((-pow(a,-1,b))%b)
    for side in (1,-1):
        l = [j for j in range(1,257)
             if gcd(side*(j+t-1),m)**3>m*256**3]
        assert l == [1,2]
    print('CRT test at',m,'attains two')


def diagonal():
    total = 0
    for m in list(range(2,80))+[128,162,243,343,512,1001,2592]:
        for x in range(1,m):
            if gcd(m,x)>1:
                continue
            R = pow(x*x,-1,m)
            X = x**3
            for q in (1,2,3):
                r = m//gcd(m,q*q*(1-R)*X)
                for l in range(-5,6):
                    for n in range(-5,6):
                        if l+n==0:
                            continue
                        s = m//gcd(m,q*q*(l+n*R)*X)
                        assert (r*s*q*q*(l+n))%m == 0
                        assert m <= s*q*q*r*abs(l+n)
                        total += 1
    print('off-diagonal checks',total)


if __name__=='__main__':
    blocks()
    diagonal()
