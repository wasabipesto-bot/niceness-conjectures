"""Independent digit extraction and finite diagnostics for issue #33."""
import cmath
from math import gcd, isqrt, pi, sin

def prime(p):
    assert all(p%d for d in range(2,isqrt(p)+1))

def centred(a,m):
    return (a+m//2)%m-m//2

def cube(P,x,k):
    m = 4*P
    return (m+1)*((x**3*pow(m+1,k,m**3))%m**3)//m**3

def square(P,x,p,low):
    m = 4*P
    a = -x*x if low else x*x
    return (m+1)*((a*pow(m+1,-p-1 if low else p-1,m*m))%(m*m))//(m*m)

def ends(P):
    m = 4*P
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

def walls(P):
    num=0
    signs=set()
    for q in (1,3,5,7):
        for t in range(-12,13):
            if not t:
                continue
            h = root(t*pow(q,-1,P),P)
            if (h-t)%2:
                h+=P
            Y=h**3
            a,rem=divmod(q*Y-t,2*P)
            assert rem==0
            if gcd(a,q)>1:
                continue
            s0 = (1-a*pow(t,-1,P))%P
            for l in range(-5,6):
                S = s0+l*P
                e = 1 if S%2 else 2
                pairs=[]
                left=[]
                for d in (e,e+16):
                    k=(S-q*d)//2
                    assert 2*k+q*d==S
                    def raw(i):
                        return (4*P+1)*(8*Y*i*(i-1)*P**2+4*Y*i*P+Y)
                    M=8*P**3
                    assert (raw(k+q*d)-raw(k)-(4*P+1)*4*P*t*d)%((4*P+1)*M)==0
                    left.append(raw(k))
                    for i in (k,k+q*d):
                        assert raw(i)//M%(4*P+1)==cube(P,2*h,i)
                    pairs.append(cube(P,2*h,k)==cube(P,2*h,k+q*d))
                g=32*P*t*(2*P*q*(e+8)-(4*P+1))
                assert (left[0]-left[1]+g)%M==0
                assert any(pairs)
                signs.add((t>0,S>0,S%2))
                num+=1
    assert len(signs)==8
    print('Wall tests:',num,'at P =',P)

def char(a,m):
    return cmath.exp(2j*pi*(a%m)/m)

def tri(a,m,T):
    a=centred(a,m)
    return 1. if not a else (sin(pi*T*a/m)/(T*sin(pi*a/m)))**2

def gauss(P):
    m=4*P
    n=0
    for x in range(1,m,2):
        if x%P==0:
            continue
        for j in (1,2,3,5,6,7):
            h,X=j*P,x**3
            r=4//gcd(4,j)
            for k0 in (-13,14):
                T=13
                D=m**3
                direct = sum((T-abs(i))*char(h*X*pow(m+1,k0+i,D),D)
                             for i in range(1-T,T))/T**2
                rec=0j
                for a in range(r):
                    c=sum(char(j*X*(k*(k-1)//2),4)*char(-(2*a+1)*k,2*r)
                          for k in range(r))/r
                    assert abs(abs(c)**2-1/r)<1e-12
                    slope=j*X+(2*a+1)*(4*m//(2*r))
                    rec+=c*char(slope*k0,4*m)*tri(slope,4*m,T)
                rec*=char(h*X,D)
                assert abs(rec-direct)<1e-10
                n+=1
    return n

def odd(P):
    m=4*P
    cases=set()
    for q in (1,3,5,7):
        for tau in range(-109,110,2):
            x0=root(tau*pow(q,-1,P),P)
            for x in range(x0,m,P):
                if x%2==0:
                    continue
                if (q*x**3-tau)%(4*P)==2*P:
                    for j in (1,2,3,5,6,7):
                        assert min(abs(centred((i-j*P)*x*x,m)) for i in range(-8,9))>70
                    cases.add((q,tau,x))
                if q==1 and abs(tau)<11 and (x**3-tau)%m==0 and x not in (1,m-1):
                    assert min(abs(centred(i*x*x,m)) for i in range(1,9))>70
    assert {q for q,t,x in cases}=={1,3,5,7}
    assert cube(P,1,-3)==square(P,1,5,True)==6
    assert cube(P,1,2)==square(P,1,2,False)==1
    assert cube(P,m-1,3)==cube(P,m-1,4)==3
    j=1
    while 20*((j+1)*(j+2)//2+3*j+6)<19*m:
        j+=1
    y=cube(P,m-1,-j-1)
    assert y==square(P,m-1,y-3,True)
    print('Odd half-shift cases:',len(cases),'and exceptional digit checks at P =',P)

def arcs(P,stride):
    m=4*P
    g=2
    while pow(g,(P-1)//3,P)==1:
        g+=1
    omega=pow(g,(P-1)//3,P)
    assert omega!=1 and pow(omega,3,P)==1
    H=25*P//1000
    found=[0,0]
    min_hits=2*H
    visited=set()
    for eps in (1,-1):
        for w in (1,omega,omega**2%P):
            h=eps*w%P
            if h%2:
                h+=P
            x=2*h
            sp=h*h
            Y=h**3
            a,rem=divmod(Y-eps,P)
            assert a%2 and not rem
            special = sp%P==1
            if special:
                assert h==P+eps
            else:
                assert min(abs(centred(i*sp,P)) for i in range(1,41))>60
            B,s=divmod(x*x,m)
            for low in (True,False):
                c,rho=divmod(s-B-1 if low else B-s,4)
                sigma=s//4 if low else P-s//4
                scale=2*P*P
                base=Y-scale*(rho+1)+2*sigma*P
                def choices():
                    for v in range((P+19)//20+4,45*P//100-3):
                        k=-v if low else v
                        d=centred(base+4*Y*k*P,4*scale)
                        yield abs(d),k,d
                # First feasible centre, avoiding an exhaustive centre search.
                lim=11 if special else 61
                dist,k0,d0=next(c for c in choices() if 100*c[0]<=lim*scale)
                C,rem=divmod(base+4*Y*k0*P-d0,4*scale)
                assert rem==0
                dl=min(0,10*d0-scale)
                du=max(0,10*d0+scale)
                left=sigma+4+(-dl+20*P-1)//(20*P)
                right=sigma+P-4-(du+20*P-1)//(20*P)
                if special:
                    # Locate runs of p with c+p in this lifted interval.
                    runs=[(max(2,left-c+i*P),min(1+P//2,right-c+i*P))
                          for i in range(-4,5)]
                    first,last=max(runs,key=lambda pair: pair[1]-pair[0])
                    S=P//20
                    pc=(first+last)//2
                    assert first<=pc-S+1<=pc+S-1<=last
                else:
                    S=249*P//1000
                    pc=S+1
                    R=14*P//100
                    z0=(left+right)//2
                    assert right-left>=2*R
                inv=pow(sp,-1,P)
                hits=0
                for n in range(1-H,H,stride):
                    k=k0+2*n
                    assert 2<=abs(k)<=P//2
                    z=(2*Y*(k*(k-1)//2)+a*n+C)%P
                    p=pc+centred((z-c)*inv-pc,P)
                    if not 2<=z<=P-3 or abs(p-pc)>=S:
                        continue
                    if not special and abs(centred(z-z0,P))>=R:
                        continue
                    assert left<=(z if z>=sigma else z+P)<=right
                    expected=4*z+rho+int(z>=sigma)
                    assert square(P,x,p,low)==expected==cube(P,x,k)
                    visited.add((eps,low,special))
                    hits+=1
                assert hits
                found[int(special)]+=hits
                min_hits=min(min_hits,hits)
    assert len(visited)==8
    print('P =',P,'stride',stride,'ordinary and special hits:',found,'minimum:',min_hits)

def margins():
    n=0
    for P in (43,73):
        for rho in range(4):
            for sigma in (1,2,3,P//2,P-3,P-2,P-1):
                for z in range(2,P-2):
                    for v in (8*P,8*P+1,2*P*P-8*P-1,2*P*P-8*P):
                        d=v-2*((z-sigma)%P)*P
                        if abs(d)>=2*P*P:
                            continue
                        num=2*(4*z+rho+1)*P*P-2*sigma*P+d
                        assert (4*P+1)*(num%(8*P**3))//(8*P**3)==4*z+rho+int(z>=sigma)
                        n+=1
    print('Exact rounding margin tests:',n)

if __name__=='__main__':
    for P in (10009,36000007,36000059):
        prime(P)
    print('Digits against division:',sum(ends(P) for P in (11,17,31,43)))
    print('Even-rank Gauss expansions:',sum(gauss(P) for P in (17,31,43)))
    walls(36000059)
    odd(36000059)
    margins()
    arcs(10009,1)
    arcs(36000007,53)
