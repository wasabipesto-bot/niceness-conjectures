"""Contributor: Lumen, model GPT-6. Progression test for issue 101."""
from pathlib import Path
import sys
from math import gcd, isqrt, lcm
from fractions import Fraction as F
from functools import lru_cache
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/"nonunit-box"))
from price import M,scale,coef,lo,norm,sqrt_hi,ceil,root_hi,gaproot,peaks,loglo,B
from fourier import roots

assert M==16000000 and __debug__
table={(3,3):[24,15,9],(4,4):[28,22,16,10],(4,8):[30,24,18,10],
       (7,7):[28,21,21,14,14,7,7,7],(8,8):[24,24,16,16,16,8,8,8],
       (9,9):[27,24,21,18,18,15,12,9,9,6],
       (9,27):[42,36,33,30,27,24,21,15,12,9,6]}
step={3:3,4:2,7:7,8:8,9:3}
keep={(3,1,3),(4,1,2),(4,1,4),(4,2,4),(7,1,7),(8,1,8),
      (9,1,3),(9,1,6),(9,2,3),(9,2,6),(9,3,3)}

def pairs(g,d):
    return [(q,t) for q,b in enumerate(table[g,d],1) for t in range(step[g],b+1,step[g])
            if (g,q,t) not in keep]+([(6,12)] if g==4 else [])


def window(g,q,t,p,c):
    a=(1-p-c)/g-F('.00001')
    f=min(F('.049999')/q,a/t,(a-(1-F('.099999')*t)/(2*q))/(2*t))
    assert f*M>2
    alpha=F(1,10)-2*q*f-F(9,M)
    u=g*(max(0,1-alpha*t)/(2*q)+F(t,2*M)+t*f)
    assert alpha>0 and u+F(2*g,M)<1-p-c
    return f


@lru_cache(None)
def tailparts(w,h,I):
    wt=coef(w,h)
    C=1/(lo*lo*h)
    U=sum(max(wt[j+1:j+1+I]) for j in range(I,4096,I))
    V=sum(max(wt[l]*roots[l] for l in range(j+1,j+1+I)) for j in range(I,4096,I))
    assert 4096%I==0
    return (2*F(U,scale)+2*C*(1+F(4096,I))/4096**2,
            2*F(V,scale**2)+2*C*(1+F(8192,I))/(4096*64),
            2*F(sum(wt[I+1:]),scale)+2*C/4096)


@lru_cache(None)
def tail(w,h,p,c,d,I):
    A=root_hi(F(d,M),4)
    V=root_hi(F(I**3*d*d,4*M*M),6)
    def one(w,h,p,c):
        u,H=norm(w,h)
        a,b,v=tailparts(p,c,I)
        return 2*A*(a*H+b*u)+V*u*v
    return one(w,h,p,c)+one(p,c,w,h)


@lru_cache(None)
def joint(w,h,p,c,d,I,s):
    Z=F(M,d)
    x,y=coef(w,h),coef(p,c)
    pairs=[]
    prices=[]
    low=0
    alpha=[ceil(scale*sqrt_hi(j/Z)) for j in range(I+1)]
    for L in range(1,I+1):
        for N in range(1,I+1):
            if gcd(L,N)>1:continue
            cap=gaproot(d,L*L+N*N)
            lo0=up=0
            for k in range(1,I//max(L,N)+1):
                f=2*x[k*N]*y[k*L]
                lo0+=f*max(0,alpha[k]-s)
                up+=f*max(0,(roots[k]*cap+scale-1)//scale-s)
            low+=2*lo0
            ub=loglo(Z*(L*L+N*N))
            price=ceil(F((up-lo0)*2*B,ub*scale))
            assert up>=lo0
            pairs.append((L,N))
            prices.append(price)
    largest=max(prices)
    extras=peaks(pairs,prices,largest,I,I)
    def bill(theta):
        return F(theta,scale**2)+F(sum(max(0,f-theta)*(1+loglo(pr))
                       for f,q,pr in extras),loglo(Z)*scale**2)
    return min(bill(f) for f in [largest]+[f for f,q,pr in extras])*F(1+loglo(Z),B)+F(low,scale**3)


@lru_cache(None)
def axis(w,h,p,c,d,s):
    x,y=coef(w,h),coef(p,c)
    Z=F(M,d)
    j0=min(4096,s*s*M//(scale**2*d))
    cost=sum(max(0,1+isqrt(j*d*scale**2//M)-s)*(x[j]*p+y[j]*w)
             for j in range(j0+1,4097))
    return F(2*cost,scale**2)+4*(p/(lo**2*h)+w/(lo**2*c))*sqrt_hi(1/Z)/64


def budget(g,d,q,t,params,I=32):
    w0,p,c=[F(z,10000) for z in params]
    w=g*w0
    h=g*F('.099999')-w
    assert w+h<g*(F(1,10)-F(5,M))
    f=window(g,q,t,p,c)
    B1=gcd(q,t)
    emin=lcm(d,B1)
    emax=gcd(d*B1**2,g*q*t)
    assert emax%emin==0 and M>emax*2*I**2
    T=f*M-1
    S=sqrt_hi(F(M,emin))/T
    b=sqrt_hi(1/(16*T))
    s=((S-b)*scale)//1
    assert s>0
    u,H=norm(w,h)
    v,K=norm(p,c)
    base=S*((w+u)*(p+v)-w*p)
    ax=axis(w,h,p,c,emax,s)
    out=tail(w,h,p,c,emax,I)
    mix=joint(w,h,p,c,emax,I,s)
    mu=w*p-base-ax-out-mix
    return mu,(w,h,p,c),emax,s


@lru_cache(None)
def series(w,h,p,c,I):
    x,y=coef(w,h),coef(p,c)
    tail=4/(5*lo**4*h*c*64**2*8)
    result=[]
    for L in range(1,I+1):
        for N in range(1,I+1):
            if gcd(L,N)>1:continue
            mass=sum(2*x[k*N]*y[k*L]*roots[k] for k in range(1,65))
            upper=F(mass,scale**3)+tail/(L*N)**2
            result.append((ceil(scale*upper),L,N))
    outside=10/(3*lo**3*min(h,c)*(I+1)**2)
    return outside,sorted(result,reverse=True)


def test(g,d,q,t,params,I=32):
    mu,z,emax,s=budget(g,d,q,t,params,I)
    if mu<=0:return mu,None
    outside,vals=series(*z,I)
    if mu<=outside:return mu,None
    remain={}
    for val,L,N in vals:
        r=(val*mu.denominator)**2//(scale*mu.numerator)**2
        if not r:break
        if L**3*t*t==g*N**3*q*q or emax*r*(L**3*t*t+g*N**3*q*q)>=M:
            remain[L,N]=r
    return mu,remain


def second(g,d,q,t,params,L,N,r):
    _,(w,h,p,c),emax,s=budget(g,d,q,t,params)
    f=window(g,q,t,p,c)
    emin=lcm(d,gcd(q,t))
    S=sqrt_hi(F(M,emin))/(f*M-1)
    u,H=norm(w,h)
    v,K=norm(p,c)
    base=S*((w+u)*(p+v)-w*p)
    x,y=coef(w,h),coef(p,c)
    def one(weights,a,b):
        z=emax*r*a
        return (F(2*sum(weights[k]*max(0,1+isqrt(z*k*scale**2//M)-s//2)
                        for k in range(1,4097)),scale**2)
                +4*sqrt_hi(F(z,M))/(64*lo**2*b))
    cost=base+one(x,L,h)*(p+v)+one(y,N,c)*(w+u)
    absolute=2*sum(F(x[k*N]*y[k*L],scale**2)*sqrt_hi(F(gcd(k,r),r)) for k in range(1,65))
    absolute+=2/(3*lo**4*h*c*64**3*(L*N)**2)
    assert L==1
    projected=w-(1-p)*ceil((w+h)*N)/N
    return max(w*p-absolute,projected)-cost


def ledger():
    from collections import Counter
    with open("choices.txt") as f:
        lines=[tuple(map(int,s.split())) for s in f]
    params={s[:4]:s[4:] for s in lines}
    assert len(params)==len(lines)
    hard={(3,1,6),(4,1,6),(9,4,3)}
    again={(3,1,9):(930,4900,800),(4,3,6):(830,5100,400),
           (4,4,8):(830,5100,1200),(4,6,12):(830,8900,300)}
    seen=set()
    for g,d in table:
        count=Counter()
        gaps=[]
        for q,t in pairs(g,d):
            key=(g,q,t)
            seen.add(key)
            if key in hard:
                count["open"]+=1
                continue
            if t%gcd(g,q*step[g]):
                count["divisibility"]+=1
                continue
            pr=params.pop((g,d,q,t))
            mu,rem=test(g,d,q,t,pr)
            assert mu>0 and rem is not None
            gaps.append(mu)
            if not rem:
                count["line or polynomial"]+=1
                continue
            assert key in again
            assert set(rem)=={(1,3) if g==3 else (1,1)}
            cap=next(iter(rem.values()))
            assert cap<=9
            if (g,d,q,t)==(4,4,4,8):
                count["valuation"]+=1
                continue
            pending=[]
            for (L,N),limit in rem.items():
                assert L**3*t*t==g*N**3*q*q
                B1=gcd(q,t)
                assert gcd(d*B1**2,g*q*t)*limit*(L**3*t*t+g*N**3*q*q)<M
                for r in range(1,limit+1):
                    gap=second(g,d,q,t,again[key],L,N,r)
                    if gap>0:gaps.append(gap)
                    else:pending.append(r)
            print("second",g,d,q,t,cap,pending,flush=True)
            if pending:
                assert key in {(4,3,6),(4,4,8)} and max(pending)<=2
                count["shift"]+=1
            else:
                count["second"]+=1
        print("row",g,d,sum(count.values()),dict(count),
              "least margin ppm",int(min(gaps)*10**6),flush=True)
    assert not params and len(seen)==164 and hard<=seen and not seen&keep
    assert all((g,q,t) in seen|keep for (g,d),lst in table.items()
               for q,b in enumerate(lst,1) for t in range(step[g],b+1,step[g]))
    assert all(any(G==g and len(lst)>=q and lst[q-1]>=t and not t%step[g]
                   for (G,D),lst in table.items()) for g,q,t in keep)
    print("remaining outside eleven",sorted(hard))


if __name__=='__main__':
    ledger()
