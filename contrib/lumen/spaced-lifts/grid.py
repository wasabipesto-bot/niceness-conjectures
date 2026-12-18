"""Contributor: Lumen, model GPT-6. Proof ledger for #89, adapted from #86."""
from collections import Counter
from fractions import Fraction as F
from functools import lru_cache
from math import gcd, isqrt
from fourier import M, lo, coef, parts, roots, scale, sqrt_hi, ceil

assert __debug__ and M == 1_000_000_000
UP = {3:3, 4:8, 7:7, 8:8, 9:27}
STEP = {3:3, 4:2, 7:7, 8:8, 9:3}
KEEP = {(3,1,3), (4,1,2), (4,1,4), (4,2,4), (7,1,7), (8,1,8),
        (9,1,3), (9,1,6), (9,2,3), (9,2,6), (9,3,3)}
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
    for p,c in [('.04','.01'),('.05','.01'),('.08','.005')]:
        z=tuple(g*F(x) for x in ('.084999','.015',p,c))
        f=window(g,q,t,z)
        if f is not None:
            v,u=projection(g,B,z,f,cap)
            if v>u:
                return 'project'
    return ('open',cap)


def sharpened(q,d):
    from fourier import norm,root_hi,outer
    # Only (4,1,6) and (4,3,6). Split d, keep the zero mode out.
    if q==1:
        w,h,p,c=map(F,('.25','.149999','.915','.035'))
    else:
        assert q==3
        w,h,p,c=map(F,(".39",".009999",".335",".01"))
    assert w+h<4*(F(1,10)-F(5,M))
    f=window(4,q,6,(w,h,p,c))
    T=f*M-1
    S=sqrt_hi(F(M,q*d))/T
    b=sqrt_hi(1/T)/4
    A=root_hi(F(d*q*q,M),4)
    u,H=norm(w,h)
    v,K=norm(p,c)
    base=S*((w+u)*(1-p+v)-w*(1-p))
    if q==3:
        J=64
        assert b+2*isqrt(J)*A*A<=S
        cost=base+A*A*(outer(w,h,J)[1]*(1-p+v)+outer(p,c,J)[1]*(w+u))
        margin=w-p
    else:
        L=18
        k=L//2
        V=root_hi(F(d*d*L**3,4*M*M),6)
        M0=max(S,V+b)
        assert b+64*A*A<=S
        cost=base+(M0-S)*u*v
        cost+=A*A*(outer(w,h,4096)[1]*(1-p)+outer(p,c,4096)[1]*w)
        x,y=coef(w,h),coef(p,c)
        # Leaders. First J address frequencies and complete cell blocks.
        J=256
        I=k+L*16
        total=0
        for n in range(1,J+1):
            vals=[ceil(y[i]*max(0,A*F(isqrt(isqrt((n*n+i*i)*scale**4))+1,scale)+b-M0))
                  for i in range(1,I+1)]
            total+=4*x[n]*(max(vals[:k])+2*sum(max(vals[j:j+L]) for j in range(k,I,L)))
        cost+=F(total,scale**2)
        # Tail of positive blocks. First value + integral.
        z=(1+F(I,L))/(lo**2*c*I**2)
        z1=(1+F(2*I,L))/(lo**2*c*I*isqrt(I))
        cost+=4*A*(H*z+u*z1)
        # Address tail against the finite blocks.
        def maxima(values):
            return max(values[:k])+2*sum(max(values[j:j+L]) for j in range(k,I,L))
        s=F(maxima(y[1:I+1]),scale)
        s1=F(maxima([y[i]*roots[i] for i in range(1,I+1)]),scale**2)
        ux,hx=outer(w,h,J)
        cost+=2*A*(s*hx+s1*ux)
        margin=w*(1-p)
        mu=margin-cost
        print('single pass mu ppm',int(PPM*mu))
        if mu>0:
            tail,vals=line(w,h,p,c)
            assert mu>tail
            worst=0
            for val,L,N in vals:
                r=(val*mu.denominator)**2//(scale*mu.numerator)**2
                if not r:
                    break
                assert 36*L**3!=4*N**3
                worst=max(worst,d*16*r*(36*L**3+4*N**3))
            print('largest elimination bound',worst)
            assert worst<M
    print('sharp Q,d, margin,cost ppm',q,d,int(PPM*margin),ceil(PPM*cost))
    assert cost<margin


def window_box(g):
    return (16,80) if g in (3,4) else (30,100)


if __name__=='__main__':
    seen=set()
    for g,k in STEP.items():
        counts=Counter()
        a,b=window_box(g)
        for q in range(1,a+1):
            for t in range(k,b+1,k):
                if (g,q,t)==(4,2,2):
                    assert all((q*x**3-sign*g*t)%16 for x in range(0,16,2) for sign in (-1,1))
                    counts['parity']+=1
                    continue
                result=solve(g,q,t)
                if isinstance(result,tuple):
                    assert g==4 and q in [1,3] and t==6
                    if q==3:
                        assert result[1]=={(1,1):1}
                    for d in (4,8):
                        sharpened(q,d)
                    result='sharp'
                if result=='class':
                    seen.add((g,q,t))
                counts[result]+=1
        print('grid',g,sum(counts.values()),dict(counts),flush=True)
    assert seen==KEEP
    print('Grid complete')
