"""Contributor: Lumen, model GPT-6. From C12.66, with variable margin."""
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/"nonunit-box"))
from price import M,T,a,Y0,Y,ppm,scale,v,K,norm,root_hi,tails
from math import gcd, isqrt
import subprocess
from functools import lru_cache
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

    return caps


def budget(g,d,w0=F(".076"),I=64,J=64):
    Z=F(M,d)
    A=root_hi(1/Z,4)
    S=sqrt_hi(Z)/T
    b=sqrt_hi(F(1,16*T))
    s=((S-b)*scale)//1
    assert s>0 and 2*I*J < Z
    w=g*w0
    h=g*F('.099999')-w
    assert h<=w and w+h<g*(F(1,10)-F(5,M)) and w+h<1
    x=coef(w,h)
    y=[0]+[ceil(Y*scale/(i*i)) for i in range(1,4097)]
    u,H=norm(w,h)
    base=S*(w+u-w*Y0)
    axis=2*sum(F(max(0,ceil(scale*sqrt_hi(j/Z))-s),scale**2)*(x[j]*Y0+y[j]*w)
               for j in range(1,4097))
    axis+=4*(Y0/(lo**2*h)+w*Y)*sqrt_hi(1/Z)/64
    tail=tails(A,Z,v,K,u,H,2*F(sum(x[J+1:]),scale)+2/(lo**2*h*4096),
               2*Y/I,x,y,h,I,J)
    return x,s,w*a*a/g-base-axis-tail

def offsets(exe,g,d,x,s,caps):
    unit=10**9
    B=64
    weights=' '.join(str(ceil(F(2*x[j]*unit,scale*i*i)*Y))
                     for i in range(1,B+1) for j in range(1,B+1))
    data=[]
    for (L,N),cap in caps.items():
        data.extend([f'{B} {L} {N} {cap}',weights])
        top=cap*(L+N)*B
        extra=[max(0,(isqrt(t*d*scale**2//M)+1-s+999)//1000)
               for t in range(top+1)]
        assert scale==1000*unit
        data.append(' '.join(map(str,extra)))
    res=subprocess.check_output([exe],input='\n'.join(data)+'\n',text=True)
    vals=list(map(int,res.split()))
    assert len(vals)==sum(caps.values())
    costs=iter(vals)
    return {(L,N,r):F(next(costs),unit) for (L,N),cap in caps.items()
            for r in range(1,cap+1)}

rows={(3,3):2000,(4,4):2400,(4,8):1000,(7,7):2400,(8,8):2000,(9,9):3000,(9,27):980}

def prepare(exe,g,d):
    x,s,rem=budget(g,d)
    # Add back the NB loss for Q=64,t=300.
    w=g*F('.076')
    mu=run(g,d,verbose=False)+w*((Y0-a*a/g)*F(M,2*T*300)**2+2*g**3/(3*lo**4*a*a*64**3))
    caps=line(g,d,F(rows[g,d],ppm))
    return x,rem,mu,offsets(exe,g,d,x,s,caps)
