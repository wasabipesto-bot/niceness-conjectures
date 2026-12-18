"""Contributor: Lumen, model GPT-6. Necessary alternatives in #95."""
from math import gcd
from fractions import Fraction as F
from price import run, Y, coef, ceil, lo, scale, sqrt_hi, gaproot

def line(g,d,mu,w0=F('.076'),J=64,I=64):
    w=w0*g
    h=g*F('.099999')-w
    x=coef(w,h)
    assert mu>max(6*w*Y/(I+1)**2,2*Y*F(7,5)/(lo**2*h*(J+1)**2))
    B=64
    y=[0]+[ceil(scale*Y/(k*k)) for k in range(1,I*B+1)]
    tail=4*Y/(3*lo*B*8)
    roots=[ceil(scale*sqrt_hi(k)) for k in range(1,B+1)]
    inv=[0]+[ceil(scale*sqrt_hi(F(1,r))) for r in range(1,2501)]
    caps={}
    for l in range(1,I+1):
        for n in range(1,J+1):
            if gcd(l,n)>1 or mu*l*l>6*w*Y or mu*n*n>2*Y*F(7,5)/(lo**2*h):
                continue
            c=gaproot(d,l*l+n*n)-1
            cut=min(I//l,J//n)
            a=[2*x[k*n]*y[k*l] for k in range(1,B+1)]
            b=ceil(tail*scale**2/(l*l*n))
            def mass(r):
                return sum(a[k-1]*max(0,roots[gcd(k,r)-1]*inv[r]-
                        ((roots[k-1]-1)*c if k<=cut else 0))
                        for k in range(1,B+1))+b*scale*inv[r]
            maxr=1+scale**2//(c*c)
            assert 0<c and maxr<len(inv)
            num=int(mu*scale**4)
            r=maxr
            while r and mass(r)<num:r-=1
            if r:caps[l,n]=r
    print(caps,flush=True)
    assert all(l<=7 and n<=8 and r<=340 for (l,n),r in caps.items())
    return caps
if __name__=='__main__':
    for g,d in [(3,3),(4,4),(4,8),(7,7),(8,8),(9,9),(9,27)]:
        mu=run(g,d)
        line(g,d,mu)
