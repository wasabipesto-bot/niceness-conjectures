"""Contributor: Lumen, model GPT-6. Unit two-lift proof ledger."""
from math import gcd, lcm, isqrt
from fractions import Fraction as F
from functools import lru_cache
from fourier import M, lo, hi, coef, norm, ceil, root_hi, sqrt_hi, scale, sine

assert __debug__ and M==10**9
a=F(1,2)-F(1,M)
Y0=2*a/3
Y=1/(2*lo**2*a**2)
v=1-Y0
K=2*Y*(sum(1/(j*(sqrt_hi(j)-F(1,scale))) for j in range(1,65))+F(2,8))
T=F(M,20)-3
ppm=10**6


def common(w,h):
    u,H=norm(w,h)
    b=sqrt_hi(F(1,M))
    return b*(K*w+Y0*H)+sqrt_hi(M)*(w+u)/T, b*(K*u+H*v)


def rank(w,h):
    # Rank in the address variable. Two leaders per block,
    # then use the product for three divisors.
    u,H=norm(w,h)
    x=coef(w,h)
    L=32
    s=L//2
    t=s+((len(x)-1-s)//L)*L
    z=[ceil(x[j]*sqrt_hi(j)) for j in range(t+1)]
    def maxima(X):
        return F(max(X[1:s+1])+2*sum(max(X[j+1:j+1+L]) for j in range(s,t,L)),scale)
    b=maxima(x)+2*(1+F(t,L))/(lo**2*h*t**2)
    c=maxima(z)+2*(1+F(2*t,L))/(lo**2*h*t*isqrt(t))
    return 2*root_hi(F(1,M),4)*(b*K+c*v)+root_hi(F(L**3,4*M*M),6)*u*v


def directions():
    # A cap on r for each pair of absolute primitive coordinates.
    w,h=F('.07'),F('.029999')
    x=coef(w,h)
    C,D=common(w,h)
    err=rank(w,h)
    print('origin, common, rank (ppm)',int(ppm*w*(2*a*a-Y0)),ceil(ppm*C),ceil(ppm*err))
    B=128
    J=32
    # sqrt(k) times the 1/k and 1/k² bounds. Sum k^(-5/2).
    tail=4*Y/(3*lo*B*isqrt(B))
    cap=None
    for it in range(7):
        mu=w*(2*a*a-Y0)-C-err
        if cap is None:
            # L>32 or N>32. Use x <= w or x <= 1/(h*(pi*k*N)^2).
            assert mu>max(2*w*Y*3/(J+1)**2,2*Y*F(7,5)/(lo**2*h*(J+1)**2))
            pairs=[(L,N) for L in range(1,J+1) for N in range(1,J+1)
                   if gcd(L,N)==1]
        else:
            pairs=cap
        nxt={}
        assert mu>0
        for L,N in pairs:
            f=[0]+[ceil(2*Y*x[k*N]/(L*k)**2) for k in range(1,B+1)]
            def mass(r):
                # gcd(k,0) = k for the initial bound
                return F(sum(f[k]*root[gcd(k,r)] for k in range(1,B+1)),scale**2)+tail/(L*L*N)
            r=(mass(0)/mu)**2//1
            if cap is not None:
                r=min(r,cap[L,N])
            while r and mass(r)**2<r*mu**2:
                r-=1
            if r:
                nxt[L,N]=r
        d2=max(r*max(L,N) for (L,N),r in nxt.items())
        err=min(err,D*sqrt_hi(d2))
        print('round, mu (ppm), D^2, directions',it+1,int(ppm*mu),d2,len(nxt))
        if cap==nxt:
            break
        cap=nxt
    return cap


root=[ceil(scale*sqrt_hi(k)) for k in range(129)]

@lru_cache(None)
def hat(P,d):
    # Transform of the width-one tent at frequency P/d.
    if P==0:
        return scale//2
    return ceil(2*F(sine(P,2*d)**2*d*d,scale)/(lo*lo*P*P))


@lru_cache(None)
def suppression(P,d,r,L,N):
    # y = (2 if d even else 1)*P. y X mod m must be large
    # unless an exceptional digit applies.
    e=2-d%2
    y=e*P
    H=lcm(r,abs(y))
    exceptional=(L,N)==(1,1) and H>24 or (L,N)==(1,4) and H>8 or (L,N)==(1,9)
    delta=F(M-r*y*y*N**3,r*L**3)
    q=F(1)
    if P and not exceptional and delta>0:
        q=min(q,(F(M,2)/T)**2*e**2*d**2/delta)
    return ceil(scale*q/(sqrt_hi(d)-F(1,scale)))


def phases(cap):
    w,h=F('.08499'),F('.015009')
    x=coef(w,h)
    C,D=common(w,h)
    J,A=32,64
    results={}
    for (L,N),b in cap.items():
        assert L==1 and 1<=N<=9 or (L,N)==(2,1)
        # Use A >= J*L + 32 so both omitted factors decay.
        R=max(A,J*L+32)
        # For k>J sum y_{kL} x_{kN} by k^-3. For the inner
        # lattice outside the box both distances exceed R-JL.
        tail=Y/(lo*N*L*L*J*J)+(w+norm(w,h)[0])*2/(3*lo**4*a**2*(R-J*L-1)**3)
        worst=[]
        for r in range(1,b+1):
            common_cost=C+D*sqrt_hi(r*max(L,N))+tail
            for u in range(r):
                if gcd(u,r)>1:
                    continue
                total=0
                for k in range(0,J+1):
                    d=r//gcd(k,r)
                    v0=(k*u%r)//gcd(k,r)
                    weight=2*x[k*N] if k else int(w*scale)
                    assert k or weight==w*scale
                    correction=ceil(scale*scale*(1+F(53,100)*k*L)/M)
                    inner=0
                    for j in range(-R,R+1):
                        if k==j==0:
                            continue
                        P=j*d+v0
                        f=hat(P,d)*hat(k*L*d-P,d)+correction
                        inner+=f*suppression(P,d,r,L,N)
                    total+=weight*inner
                cost=common_cost+F(total,scale**4)
                worst.append((cost/(w*a*a),r,u))
        ratio,r0,u0=max(worst)
        results[L,N]=len(worst)
        print('L,N,cases,worst r,u,ratio ppm',L,N,len(worst),r0,u0,ceil(ppm*ratio))
        assert ratio<1
    print('phase cases',sum(results.values()))


def twice():
    # x near ±2, denominator H<=8. Use a short support in
    # projection on the known line (1,-4).
    for Q in range(1,9):
        if Q==1:
            h,c,rho,p=map(F,('.01','.03','.007','.24201'))
            B=sqrt_hi(8)
        else:
            h,c,rho,p=map(F,('.015','.04','.016','.16801'))
            B=8
        w=F('.099999')-h
        t=8*Q
        nu=8*rho
        f=rho/Q
        alpha=F(1,10)-2*rho-F(9,M)
        assert f*M>2 and alpha>0 and w+h<F(1,10)-F(5,M)
        assert p-c>max(0,1-t*alpha)/(2*Q)+F(t,2*M)+nu+F(2,M)
        u,H=norm(w,h)
        z,G=norm(p,c)
        bound=B*sqrt_hi(F(1,M))*(H*(1-p+z)+2*(w+u)*G)
        bound+=sqrt_hi(F(M,Q))*(w+u)*(1-p+z)/(f*M-1)
        print('twice Q, margin, cost (ppm)',Q,int(ppm*(w-p/4)),ceil(ppm*bound))
        assert w-p/4>bound


if __name__=='__main__':
    cap=directions()
    print(cap)
    phases(cap)
    assert 2048*(24**2+2)**2<=M
    twice()
