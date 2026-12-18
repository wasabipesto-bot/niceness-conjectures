"""Contributor: Lumen, model GPT-6. Proof ledger for #85."""
from collections import Counter
from fractions import Fraction as F
from functools import lru_cache
from math import gcd, isqrt
from coefficients import M, hi, lo, coef, parts, roots, scale, sqrt_hi, ceil

assert __debug__ and M == 40_000_000_000
UP = {1:1, 3:3, 4:8, 7:7, 8:8, 9:27}
STEP = {1:1, 3:3, 4:2, 7:7, 8:8, 9:3}
KEEP = {(3,1,3), (4,1,2), (4,1,4), (4,2,4), (7,1,7), (8,1,8),
        (9,1,3), (9,1,6), (9,2,3), (9,2,6), (9,3,3)}
QMAX, TMAX = 40, 150
K = 64
indices = range(1,K+1)
PPM = 10**6


@lru_cache(None)
def line(w,h,p,c):
    # Absolute primitive coordinates L,N. Sum the first K multiples
    # using the same one-sided coefficients as the rank estimate.
    x,y = coef(w,h),coef(p,c)
    C = 4/(5*lo**4*h*c*K*K*isqrt(K))
    values = []
    for L in indices:
        for N in indices:
            if gcd(L,N) != 1:
                continue
            total = 2*sum(roots[j]*x[j*N]*y[j*L] for j in indices)
            upper = F(total, scale**3)+C/(L*N)**2
            values.append((ceil(scale*upper),L,N))
    # For larger directions use one inverse-square and one
    # inverse-linear coefficient bound and zeta(5/2) <= 5/3.
    return 10/(3*lo**3*min(h,c)*(K+1)**2),sorted(values,reverse=True)


def price(g,B,z,f):
    assert f*M>2
    w,h,p,c=z
    assert w+h < g*(F(1,10)-F(5,M))
    axes,mass,rank,slope = parts(UP[g],B,*z)
    common = axes + sqrt_hi(F(M,max(g,B)))*mass/(M*f-1)
    return common,rank,slope


def mixed(rank,slope,cap):
    if cap is None:
        return rank
    return min(rank,slope*sqrt_hi(max(r*max(L,N) for (L,N),r in cap.items())))


def force(g,B,z,f,lam=F(1),cap=None):
    # None = no restriction known. {} = contradiction.
    w,h,p,c=z
    base = w*(1-p)*lam
    common,rank,slope = price(g,B,z,f)
    for _ in range(6):
        mu = base-common-mixed(rank,slope,cap)
        if mu<=0:
            break
        tail,vals = line(*z)
        if mu<=tail:
            break
        # r <= (upper/mu)^2. Integer division is exact.
        den = scale*mu.numerator
        new = {}
        for val,L,N in vals:
            r = (val*mu.denominator)**2//(den*den)
            if not r:
                break
            if cap is not None:
                r = min(r,cap.get((L,N),0))
            if r:
                new[L,N]=r
        if not new or new==cap:
            return new
        cap = new
    return cap


def projection(g,B,z,f,cap,lam=F(1)):
    w,h,p,c=z
    common,rank,slope=price(g,B,z,f)
    margin=(w-p)*lam
    cost=common+mixed(rank,slope,cap)
    return margin,cost


def extract(g):
    # The two uses of Lemma F both assume no resonance in the box.
    def mean(z):
        p,c=z[2:]
        a=(p-c)/g-F(1,PPM)
        assert 0<a<=F(1,2) and p-c>g*(a+F(2,M))
        e=F(M,(M//20-3)*TMAX)
        y=a*(1-hi**2*e**2/6)-(1+hi**2*e**2/4)/(3*a*QMAX**2)
        assert y>0
        return y
    f = F(1,20)-F(2,M)
    W,H = {1:(84990,15000),3:(254990,45000),4:(339990,60000),
           7:(550000,140000),8:(600000,190000),9:(666000,230000)}[g]
    z=F(W,PPM),F(H,PPM),F(1,2),F('.04')
    a,b,s=price(g,1,z,f)
    mu = z[0]*(1-z[2])*mean(z)-a-b
    cap = force(g,1,z,f,mean(z))
    assert cap
    d2=max(r*max(L,N) for (L,N),r in cap.items())
    z=tuple(g*F(x) for x in ('.084999','.015','.05','.01'))
    v,c=projection(g,1,z,f,cap,mean(z))
    old=projection(g,1,z,f,None,mean(z))[1]
    print('extract',g,int(mu*PPM),d2,int(v*PPM),ceil(c*PPM),ceil(old*PPM))
    assert v>c


def window(g,q,t,z):
    # rho=q*f, nu=t*f. Enforce both inequalities in the positive part.
    w,h,p,c=z
    a=(p-c)/g-F(1,PPM)
    f=min(F('.049999')/q, a/t, (a-(1-F('.099999')*t)/(2*q))/(2*t))
    if f*M<=2:
        return None
    alpha=F(1,10)-2*q*f-F(9,M)
    D=g*(max(0,1-alpha*t)/(2*q)+F(t,2*M)+t*f)
    assert alpha>0 and D+F(2*g,M)<p-c and p+c<1
    return f


def tests(g):
    for h in [F('.02'),F('.03'),F('.015')]:
        for P,C in [('.25','.12'),('.5','.16'),('.5','.06'),('.68','.10'),
                    ('.80','.07'),('.90','.04'),('.17','.065'),('.35','.16'),
                    ('.5','.24'),('.125','.055')]:
            yield g*(F('.099999')-h),g*h,F(P),F(C)


def solve(g,q,t):
    if (g,q,t) in KEEP:
        return 'class'
    B=gcd(q,t)
    cap=None
    for z in tests(g):
        f=window(g,q,t,z)
        if f is None:
            continue
        cap=force(g,B,z,f,cap=cap)
        if cap is None:
            continue
        if not cap:
            return 'line'
        # Test signs together. If either sign allows zero, keep both.
        cap={(L,N):r for (L,N),r in cap.items()
             if L**3*t*t==N**3*g*q*q or
             UP[g]*B**2*g**2*r*(L**3*t*t+N**3*g*q*q)>=M}
        if not cap:
            return 'eliminate'
        if g==1 and t==q and set(cap)=={(1,1)}:
            r=cap[1,1]
            if 2*r*q*q<M and 2048*((r*q*q)**2+2)**2<=M:
                # Also require the positive sign to be impossible.
                if r*q*q*2*q*q<M:
                    print('diagonal q, r cap, h cap',q,r,r*q*q)
                    return 'unit'
    for p,c in [('.04','.01'),('.05','.01'),('.08','.005')]:
        z=tuple(g*F(x) for x in ('.084999','.015',p,c))
        f=window(g,q,t,z)
        if f is not None:
            v,u=projection(g,B,z,f,cap)
            if v>u:
                return 'project'
    return 'open'


if __name__=='__main__':
    for g in STEP:
        extract(g)
    seen=set()
    for g,k in STEP.items():
        counts=Counter()
        for q in range(1,QMAX+1):
            for t in range(k,TMAX+1,k):
                out=solve(g,q,t)
                assert out!="open",(g,q,t)
                counts[out]+=1
                if out=='class':
                    seen.add((g,q,t))
        print('grid',g,sum(counts.values()),dict(counts),flush=True)
        assert counts['open']==0
    assert seen==KEEP
    print('All rows covered')
