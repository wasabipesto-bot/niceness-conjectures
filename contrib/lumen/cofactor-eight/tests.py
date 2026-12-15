"""Independent digit extraction and finite diagnostics for issue #35."""
import cmath
from math import gcd, isqrt, pi, sin

def prime(p):
    assert all(p%d for d in range(2,isqrt(p)+1))

def centred(a,m):
    return (a+m//2)%m-m//2

def cube(P,x,k):
    m = 8*P
    return (m+1)*((x**3*pow(m+1,k,m**3))%m**3)//m**3

def square(P,x,p,low):
    m = 8*P
    a = -x*x if low else x*x
    return (m+1)*((a*pow(m+1,-p-1 if low else p-1,m*m))%(m*m))//(m*m)

def ends(P):
    m = 8*P
    b = m+1
    n=0
    for x in range(1,m):
        for power in (2,3):
            den = m**power
            a,c = x**power, (-x**3 if power==3 else x*x)
            inv = pow(den,-1,b)
            for j in range(24):
                hi,a = divmod(b*a,den)
                lo = c*inv%b
                c = (c-den*lo)//b
                if power==3:
                    assert hi==cube(P,x,j) and lo==cube(P,x,-j-1)
                elif j>=2:
                    assert hi==square(P,x,j+1,False) and lo==square(P,x,j,True)
                else:
                    continue
                n+=2
    return n

def root(y,P):
    return pow(y,pow(3,-1,P-1),P)

def char(a,m):
    return cmath.exp(2j*pi*(a%m)/m)

def tri(a,m,T):
    a=centred(a,m)
    return 1. if not a else (sin(pi*T*a/m)/(T*sin(pi*a/m)))**2

def gauss(P):
    m=8*P
    n=0
    for x in range(1,m,2):
        if x%P==0:
            continue
        for j in tuple(j for j in range(1,16) if j!=8):
            h,X=j*P,x**3
            r=8//gcd(8,j)
            for k0 in (-13,14):
                T=13
                D=m**3
                direct = sum((T-abs(i))*char(h*X*pow(m+1,k0+i,D),D)
                             for i in range(1-T,T))/T**2
                rec=0j
                for a in range(r):
                    c=sum(char(j*X*(k*(k-1)//2),8)*char(-(2*a+1)*k,2*r)
                          for k in range(r))/r
                    assert abs(abs(c)**2-1/r)<1e-12
                    slope=j*X+(2*a+1)*(8*m//(2*r))
                    rec+=c*char(slope*k0,8*m)*tri(slope,8*m,T)
                rec*=char(h*X,D)
                assert abs(rec-direct)<1e-10
                n+=1
    return n

def odd(P):
    m=8*P
    cases=set()
    for q in range(1,16,2):
        for tau in range(-239,240,2):
            x0=root(tau*pow(q,-1,P),P)
            for x in range(x0,m,P):
                if x%2==0:
                    continue
                if (q*x**3-tau)%(8*P)==4*P:
                    for j in tuple(j for j in range(1,16) if j!=8):
                        assert min(abs(centred((i-j*P)*x*x,m)) for i in range(-8,9))>70
                    cases.add((q,tau,x))
                if q==1 and abs(tau)<11 and (x**3-tau)%m==0 and x not in (1,m-1):
                    assert min(abs(centred(i*x*x,m)) for i in range(1,9))>70
    assert {q for q,t,x in cases}==set(range(1,16,2))
    assert cube(P,1,-3)==square(P,1,5,True)==6
    assert cube(P,1,2)==square(P,1,2,False)==1
    assert cube(P,m-1,3)==cube(P,m-1,4)==3
    j=1
    while 20*((j+1)*(j+2)//2+3*j+6)<19*m:
        j+=1
    y=cube(P,m-1,-j-1)
    assert y==square(P,m-1,y-3,True)
    print('Odd half-shift cases:',len(cases),'and exceptional digit checks at P =',P)

def walls(P):
    num=0
    signs=set()
    for q in (1,3,5,7):
        for eps in (-1,1):
            u=root(eps*pow(q,-1,P),P)
            for w in (u,u+P):
                x=4*w
                a=(q*w**3-eps)//P
                assert q*w**3==P*a+eps and gcd(q,a)==1
                s0=(1-a*pow(4*eps,-1,P))%P
                for l in range(-5,6):
                    S=s0+l*P
                    e=1 if S%2 else 2
                    pairs=[]
                    left=[]
                    for d in (e,e+16):
                        k=(S-q*d)//2
                        assert 2*k+q*d==S
                        def raw(i):
                            return (8*P+1)*(64*w**3*(i*(i-1)//2)*P**2+8*w**3*i*P+w**3)
                        M=8*P**3
                        assert (raw(k+q*d)-raw(k)-(8*P+1)*8*P*eps*d)%((8*P+1)*M)==0
                        left.append(raw(k))
                        for i in (k,k+q*d):
                            assert raw(i)//M%(8*P+1)==cube(P,x,i)
                        pairs.append(cube(P,x,k)==cube(P,x,k+q*d))
                    assert any(pairs)
                    gap=8*eps*(4*P*q*(e+8)-8*P-1)*8*P
                    assert (left[0]-left[1]+gap)%M==0
                    signs.add((eps,S>0,S%2))
                    num+=1
    assert len(signs)==8
    print('Reflection tests:',num)

def families(P):
    # All lifted even classes surviving the size and parity tests at this
    # prime, before restricting their trigonometric weights any further.
    assert P%3==2
    for Q in range(1,16):
        for t in range(-15,16):
            if not t:
                continue
            h=root(t*pow(Q,-1,P),P)
            for y in range(h,4*P,P):
                Y=y**3
                A,rem=divmod(Q*Y-t,8*P)
                if rem or gcd(Q,A)>1:
                    continue
                if y%2==0:
                    assert abs(t)==8
                    if Q>7 or Q%2:
                        continue
                    yield y,8,Q,A,t
                else:
                    d=gcd(Q,2)
                    assert t%d==0
                    if centred(Y,4*P) in (-3,-1,1,3):
                        continue
                    yield y,4,Q//d,2*A//d,t//d

def ceildiv(x,y):
    return -((-x)//y)

def arc(P,y,g,q,a,v,low,stride):
    x,Y=2*y,y**3
    lam=8//g
    N=lam*P
    E=ceildiv(5999*P,10000)
    H=P//160
    B,s=divmod(x*x,8*P)
    sp=x*x//g
    assert g==gcd(x*x,8*P)
    assert q*Y==g*P*a+v and gcd(q,a)==1
    c,rho=divmod(s-B-1 if low else B-s,g)
    sigma=s//g if low else N-s//g
    special=y in (2*P-1,2*P+1)
    scale=8*P*P
    base=Y-(rho+1)*scale+g*sigma*P
    def offset(k):
        return centred(base+8*Y*k*P,g*scale)
    if special:
        eps=y-2*P
        assert (q,v,g)==(2,2*eps,4)
        k0=min(((-1 if low else 1)*i for i in (3,4)),
               key=lambda k:abs(offset(k)-eps*scale//2))
        assert abs(offset(k0)-eps*scale//2)<=48*P
    else:
        J,V=(200,80) if g==8 else (60,60)
        assert min(abs(centred(i*sp,P)) for i in range(1,J+1))>V
        klo,khi=(-E,-1) if low else (2,E-5)
        klo+=lam*q*H
        khi-=lam*q*H
        def choices():
            for i in range(q):
                k=klo+i
                right=(khi-k)//q
                d=offset(k)
                for shift in range(-5,6):
                    n0=-(d+shift*g*scale)//(8*v*P)
                    for n in (0,right,n0,n0+1):
                        if 0<=n<=right:
                            yield k+q*n
        k0=min(choices(),key=lambda k:abs(offset(k)))
    d0=offset(k0)
    C,rem=divmod(base+8*Y*k0*P-d0,g*scale)
    assert rem==0
    delta=C%lam
    pstar=(delta-c)%lam
    assert (c+pstar*sp)%lam==delta
    lc=(c+pstar*sp-delta)//lam
    if special:
        pmin,pmax=(56,58) if low==(eps==1) else (10,14)
        a0,a1=ceildiv(pmin*P,100),pmax*P//100
        lmin,lmax=ceildiv(a0-pstar,lam),(a1-pstar)//lam
        l0=(lmin+lmax)//2
        eta=-1 if low else 1
        previous=None
    else:
        dl=min(0,160*d0-lam*abs(v)*scale)
        du=max(0,160*d0+lam*abs(v)*scale)
        assert (du-dl)*1000 < (903 if g==8 else 760)*160*scale
        left=sigma+4+ceildiv(-dl,160*g*P)
        right=sigma+N-4-ceildiv(du,160*g*P)
        R=(48 if g==8 else 115)*P//1000
        a0,a1=ceildiv(left-delta,lam),(right-delta)//lam
        z0=(a0+a1)//2
        assert a0<=z0-R+1<=z0+R-1<=a1
        S=(299 if g==8 else 149)*P//1000
        l0=ceildiv(2-pstar,lam)+S-1
    inv=pow(sp,-1,P)
    hits=0
    indices=(eta*i for i in range(isqrt(P)+1)) if special else range(1-H,H,stride)
    for n in indices:
        k=k0+lam*q*n
        assert (-E<=k<=-1) if low else (2<=k<=E-5)
        Q=lam*Y*(k*(k-1)//2)+lam*a*n+C
        if special:
            r=k*(k-1)+6*eps*n+eps*C
            assert (r-eps*Q)%N==0
            if previous is not None:
                assert 0<1000*(r-previous)<3*P
            previous=r
        Z=(Q-delta)//lam
        z=Q%N
        assert z==delta+lam*(Z%P)
        if not 2<=z<=N-3 or (not special and abs(centred(Z-z0,P))>=R):
            continue
        l=l0+centred((Z-lc)*inv-l0,P)
        if (special and not lmin<=l<=lmax) or (not special and abs(l-l0)>=S):
            continue
        p=pstar+lam*l
        assert 2<=p<=E-3 and (c+p*sp)%N==z
        lift=z+N if z<sigma else z
        d=d0+8*P*lam*v*n
        assert 4*g*P <= (lift-sigma)*g*P + d <= scale-4*g*P
        assert cube(P,x,k)==g*z+rho+int(z>=sigma)==square(P,x,p,low)
        hits+=1
    return hits,pstar,k0%2,special

def rectangles(P,stride):
    classes=list(families(P))
    counts=[0,0,0]
    fewest=P
    covered=set()
    parities=set()
    for y,g,q,a,v in classes:
        for low in (False,True):
            n,p,k,special=arc(P,y,g,q,a,v,low,stride)
            assert n>0,(P,y,g,q,a,v,low)
            counts[2 if special else int(g==4)]+=n
            fewest=min(fewest,n)
            covered.add((g,special,low,v>0))
            if g==4:
                parities.add((p,k))
    assert len(covered)==12 and len(parities)==4,(covered,parities)
    print('P =',P,'stride',stride,'digit-ends',2*len(classes),
          'hits (g=8, g=4 ordinary, special)',counts,'minimum',fewest)

def margins():
    checks=0
    for P in (43,73):
        for g in (4,8):
            N=8*P//g
            for rho in range(g):
                for sigma in (1,2,3,N//2,N-3,N-2,N-1):
                    for z in range(2,N-2):
                        for a in (4*g*P,4*g*P+1,8*P**2-4*g*P-1,8*P**2-4*g*P):
                            d=a-((z-sigma)%N)*g*P
                            if abs(d)>=8*P**2:
                                continue
                            num=8*P**2*(g*z+rho+1)-g*P*sigma+d
                            assert (8*P+1)*(num%(64*P**3))//(64*P**3)==g*z+rho+int(z>=sigma)
                            checks+=1
    print('Rounding margins:',checks)

if __name__=='__main__':
    P=200000033
    prime(P)
    print('Digits against division:',sum(ends(p) for p in (11,17,31,43)))
    print('Half-shift Gauss expansions:',sum(gauss(p) for p in (17,31,43)))
    odd(P)
    walls(P)
    margins()
    rectangles(P,613)
