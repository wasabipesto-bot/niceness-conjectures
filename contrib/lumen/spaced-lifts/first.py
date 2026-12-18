"""Contributor: Lumen, model GPT-6. Non-unit extraction, issue #89."""
from math import gcd,isqrt
from fractions import Fraction as F
from fourier import M,lo,hi,scale,coef,ceil,root_hi,sqrt_hi,norm,roots,outer
from grid import STEP, UP, PPM, window_box

T=M//20-3
a=F(1,2)-F(1,M)
Y0=2*a/3
Y=1/(2*lo**2*a**2)
v=1-Y0
K=2*Y*(sum(1/(i*(sqrt_hi(i)-F(1,scale))) for i in range(1,65))+F(2,8))
assert __debug__ and M==10**9


def rank(g,w,h,L):
    # Rank in the address coordinate, directly weight the central block.
    d=UP[g]
    u,H=norm(w,h)
    x=coef(w,h)
    k=L//2
    assert 2*k==L
    t=k+((4096-k)//L)*L
    z=[ceil(x[j]*sqrt_hi(j)) for j in range(t+1)]
    def outer(X):
        return F(sum(max(X[j+1:j+1+L]) for j in range(k,t,L)),scale)
    b=outer(x)+(1+F(t,L))/(lo**2*h*t**2)
    c=outer(z)+(1+F(2*t,L))/(lo**2*h*t*isqrt(t))
    E=1024
    total=0
    for i in range(1,E+1):
        mx=max(x[j]*(1+isqrt(isqrt((i*i+j*j)*scale**4))) for j in range(1,k+1))
        total+=ceil(Y*mx/(scale*i*i))
    peak=F(max(x[1:k+1]),scale)
    cen=2*F(total,scale)+4*Y*peak*(1+F(k*k,E*E))/isqrt(E)
    A=F(d,M)
    V=root_hi(A**2*L**3/4,6)
    U=min(V,root_hi(A**3*L**6/27,8))
    return 2*root_hi(A,4)*(cen+2*(b*K+c*v))+U*u*v+(V-U)*v*(peak+2*b)


def directions(g,verbose=True):
    q,t=window_box(g)
    w,h=g*F('.08'),g*F('.019999')
    assert w+h<g*(F('.1')-F(5,M))
    x=coef(w,h)
    u,H=norm(w,h)
    # Spacing g. The new constant coefficient is w*a^2/g.
    main=w*a*a/g
    loss=w*((Y0-a*a/g)*F(M,2*T*t)**2+2*g**3/(3*lo**4*a*a*q**3))
    C=sqrt_hi(F(UP[g],M))*(K*w+Y0*H)+sqrt_hi(F(M,g))*(w+u)/T
    slope=sqrt_hi(F(UP[g],M))*(K*u+H*v)
    err=rank(g,w,h,{3:22,4:16,7:12,8:10,9:10}[g])
    if verbose:
        print('g,main,loss,common,rank (ppm)',g,int(PPM*main),
              ceil(PPM*loss),ceil(PPM*C),ceil(PPM*err))
    cap=None
    J=32
    B=128
    tail=4*Y/(3*lo*B*isqrt(B))
    for it in range(8):
        mu=main-loss-C-err
        if cap is None:
            assert mu>max(2*w*Y*3/(J+1)**2,2*Y*F(7,5)/(lo**2*h*(J+1)**2))
            pairs=[(L,N) for L in range(1,J+1) for N in range(1,J+1) if gcd(L,N)==1]
        else:
            pairs=cap
        nxt={}
        for L,N in pairs:
            f=[0]+[ceil(2*Y*x[k*N]/(L*k)**2) for k in range(1,B+1)]
            def mass(r):
                return F(sum(f[k]*roots[gcd(k,r)] for k in range(1,B+1)),scale**2)+tail/(L*L*N)
            r=(mass(0)/mu)**2//1
            if cap is not None:
                r=min(r,cap[L,N])
            while r and mass(r)**2<r*mu**2:
                r-=1
            if r:
                nxt[L,N]=r
        d2=max(r*max(L,N) for (L,N),r in nxt.items())
        err=min(err,slope*sqrt_hi(d2))
        if cap==nxt:
            break
        cap=nxt
    if verbose:
        print('rounds, final mu (ppm), D², caps',it+1,int(PPM*mu),d2,cap)
    return cap


def diagonal(w,h,p,c,cap):
    # Maximize separately along each translate of the diagonal.
    R=64
    x,y=coef(w,h),coef(p,c)
    edge=range(-R,R+1)
    rows=[]
    for t in range(1,2*R+1):
        row=[(i,y[abs(i)]*x[abs(i+t)]) for i in edge
             if abs(i+t)<=R and i and i+t]
        rows.append((roots[t],row))
    U,H=norm(w,h)
    V,G=norm(p,c)
    u,h1=outer(w,h,R)
    z,c1=outer(p,c,R)
    tail=u*G+h1*V+z*H+c1*U
    best=[]
    for r in range(1,cap+1):
        # GCD weights are periodic in i, combine like residues.
        weights=[[roots[gcd(r,i-k)] for i in range(r)] for k in range(r)]
        val=0
        for s,row in rows:
            a=[0]*r
            for i,b in row:
                a[i%r]+=b
            val+=2*s*max(sum(x*y for x,y in zip(a,b)) for b in weights)
        best.append((F(val,scale**4)+tail*sqrt_hi(r),r))
    return max(best)


def project(g,cap):
    w,h,p,c=(g*F(x) for x in ('.084999','.015','.052','.012'))
    A=(p-c)/g-F(1,PPM)
    assert w+h<g*(F('.1')-F(5,M)) and p-c>g*(A+F(2,M))
    assert p+c<1 and 0<A<=F(1,2)
    q,t=(40,150) if g<7 else window_box(g)
    e=F(M,t*T)
    lam=A*(1-hi**2*e**2/6)-(1+hi**2*e**2/4)/(3*A*q*q)
    U,H=norm(w,h)
    V,G=norm(p,c)
    a=sqrt_hi(F(UP[g],M))
    common=a*(H*(1-p)+G*w)+sqrt_hi(F(M,g))*(w+U)*(1-p+V)/T
    outcomes=[]
    for (L,N),r in cap.items():
        mult=F(1)
        if L==1:
            mult=F(ceil(N*(w+h)),N)
        mixed=sqrt_hi(r*max(L,N))*(H*V+G*U)
        if g in (3,4) and L==N==1:
            mixed,bad=diagonal(w,h,p,c,r)
            print('diagonal g, worst r',g,bad)
        margin=lam*(w-p*mult)
        cost=common+a*mixed
        assert margin>0
        outcomes.append((cost/margin,L,N,int(margin*PPM),ceil(cost*PPM)))
    worst=max(outcomes)
    print('projection g,L,N,margin,cost (ppm)',g,*worst[1:])
    assert worst[0]<1
    return A,lam


def bridge(g,cap,A,lam):
    # No small-box resonance, but we just obtained a larger one.
    q0,t0=window_box(g)
    count=0
    survivors=[]
    for q in range(1,41):
        for t in range(STEP[g],151,STEP[g]):
            if q<=q0 and t<=t0:
                continue
            for (L,N),r in cap.items():
                count+=1
                assert UP[g]*g**2*r*(L**3*t*t+N**3*g*q*q)<M
                if L**3*t*t!=N**3*g*q*q:
                    continue
                # Mean at an exact resonance, including both tails.
                mu=A-min(F(1),F(M,2*T*t)**2)/(3*A*q*q)-F(1,100000)
                survivors.append((mu,q,t))
    if survivors:
        mu,q,t=min(survivors)
        print('bridge g, tested, equalities, worst Q,t,mean,need (ppm)',
              g,count,len(survivors),q,t,int(mu*PPM),ceil(lam*PPM))
        assert mu>=lam


if __name__=='__main__':
    for g in STEP:
        cap=directions(g)
        A,lam=project(g,cap)
        if g in (3,4):
            bridge(g,cap,A,lam)
