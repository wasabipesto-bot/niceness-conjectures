"""Contributor: Lumen, model GPT-6. Controls, outside the proof."""
from collections import Counter
from cmath import exp
from math import pi, sin, gcd
from random import Random
from grid import STEP,UP

a=.5-1e-9
rng=Random(89)


def tent(z):
    return max(1-abs(z-.5)/a,0)


def hat(t):
    return a if not t else a*(sin(pi*a*t)/(pi*a*t))**2


def e(z):
    return exp(2j*pi*(z%1))


def letters():
    # Compare the spaced series with literal choices of the square
    # address. Include both signs and cases where d>g.
    counts=Counter()
    worst=0
    for g in STEP:
        for _ in range(150):
            while True:
                m=g*rng.randrange(100,10000)
                x=rng.randrange(1,m)
                if gcd(x*x,m)==g:
                    break
            X=x**3
            R=pow(x*x//g,-1,m//g)
            d=gcd(m,X)
            assert d<=UP[g]
            n=rng.randrange(-16,17)
            for side in [-1,1]:
                k=side*rng.randrange(3,m)
                b=m+1
                counts[g,d]+=1
                raw=X*pow(b,k,m**3)%m**3
                z=(raw+side*m*m*x*x)%m**3
                f=X*(m*m*(k*(k-1)//2)+m*k+1)
                assert raw==f%m**3
                j,t=divmod(f-side*m*x*x,g*m*m)
                val=0j
                for bit in [0,1]:
                    addr=R*(j+bit)%(m//g)
                    u=t-bit*g*m*m
                    val+=tent(z/m**3)*tent(z/m**3+u/m**2)*e(n*addr/(m//g))
                    if m**3//b+1<=z<m**3-m**3//b-1 and 0<=z+u*m<m**3:
                        sq=(side*x*x*pow(b,side*addr,m*m))%(m*m)
                        assert b*sq//(m*m)==b*raw//m**3
                        counts['hit']+=1
                alpha=(n*R%(m//g))/(m//g)
                shift=z/m**3+t/m**2-.5
                series=tent(z/m**3)*e(n*(R*j%(m//g))/(m//g))/g*sum(
                    hat((s+alpha)/g)*e((s+alpha)*shift/g) for s in range(-512,513))
                worst=max(worst,abs(series-val))
    print('spacing',dict(counts),'worst truncation error',worst)
    assert worst<.005


def translates():
    count=shared=0
    for r in range(1,71):
        for _ in range(100):
            u=rng.randrange(1,3*r+1)
            if gcd(r,u)>1:
                continue
            h=rng.randrange(1,200)
            Z=r*h
            R=rng.choice([-1,1])*(u*h-1)
            if gcd(Z,R)>1:
                continue
            for t in range(1,33):
                count+=1
                s=gcd(t,h)
                shared+=gcd(r,h//s)>1
                row=[gcd(Z,i*h*u+t*R) for i in range(-18,19)]
                assert any(all(s*gcd(r,i-b)%G==0 for i,G in enumerate(row,-18))
                           for b in range(r))
    print('translate rows and non-coprime cases',count,shared)


if __name__=='__main__':
    letters()
    translates()
