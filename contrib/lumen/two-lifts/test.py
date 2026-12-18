"""Contributor: Lumen, model GPT-6. Measurements only."""
from cmath import exp
from math import gcd, pi, sin, floor
from random import Random

rng=Random(87)
a=.5-1e-9


def e(z):
    return exp(2j*pi*(z%1))


def tent(z):
    return max(1-abs(z-.5)/a,0)


def hat(y):
    if y==0:
        return a
    return a*(sin(pi*a*y)/(pi*a*y))**2


def lift():
    # At one fixed address frequency compare direct lifts with the
    # Fourier series in the lift variable, leaving z' unexpanded.
    hits=[0,0]
    trials=wrap=0
    worst=0
    for _ in range(4000):
        m=rng.randrange(50,20001)
        x=rng.randrange(1,m)
        if gcd(m,x)>1:
            continue
        X=x**3
        R=pow(x*x,-1,m)
        n=rng.randrange(-12,13)
        b=m+1
        for side in [-1,1]:
            k=side*rng.randrange(2,m)
            F=X*(k*(k-1)//2*m*m+k*m+1)
            raw=X*pow(b,k,m**3)%m**3
            assert raw==F%m**3
            z=raw+side*(x*x%m)*m*m
            wrap+=not 0<=z<m**3
            z%=m**3
            A=F-side*x*x*m
            q,t=divmod(A,m*m)
            v=z/m**3
            val=0j
            for bit in [0,1]:
                j=q+bit
                u=t-bit*m*m
                addr=R*j%m
                val+=tent(v)*tent(v+u/m**2)*e(n*addr/m)
                if m**3//b+1<=z<m**3-m**3//b-1 and 0<=z+u*m<m**3:
                    sq=(side*x*x*pow(b,side*addr,m*m))%(m*m)
                    assert b*sq//(m*m)==b*raw//m**3
                    hits[bit]+=1
            alpha=(n*R%m)/m
            z0=v+t/m**2-.5
            series=tent(v)*e(n*(R*q%m)/m)*sum(hat(s+alpha)*e((s+alpha)*z0)
                                                   for s in range(-256,257))
            worst=max(worst,abs(series-val))
            trials+=1
    print('lift series, wraps, digit matches by lift, max discrepancy',
          trials,wrap,hits,worst)
    assert worst<.002


def weights():
    worst=0
    for l in range(-20,21):
        for k in range(17):
            z=k/17
            val=sum(hat(s+z)*hat(l-s-z) for s in range(-512,513))
            b=2*pi*l*a
            y=(1-sin(b)/b)/(pi**2*a*l*l) if l else 2*a/3
            worst=max(worst,abs(val-y))
    print('697 shifted sums, max discrepancy',worst)
    assert worst<1e-9


def gauss():
    worst=0
    even=odd=0
    for _ in range(3000):
        T=rng.randrange(5,161)
        d=rng.randrange(1,25)
        c=rng.randrange(1,25)
        if gcd(c,d)>1:
            continue
        odd+=d%2
        even+=1-d%2
        center=rng.randrange(-500,501)
        beta=rng.random()
        total=0j
        for i in range(1-T,T):
            k=center+i
            total+=(T-abs(i))*e((c*(k*(k-1)//2)%d)/d+k*beta)
        eta=.5 if d%2==0 else 0
        skew=(d*beta+eta+.5)%1-.5
        bound=d**1.5/(4*T*T*skew**2)
        worst=max(worst,abs(total)/(T*T)/bound)
    print('odd, even, worst ratio',odd,even,worst)
    assert worst<1


if __name__=='__main__':
    lift()
    weights()
    gauss()
