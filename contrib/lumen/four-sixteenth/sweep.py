"""Contributor: Lumen, model GPT-6. O2 interval certificates and modular tests."""
from fractions import Fraction as F
from math import gcd, isqrt
from pathlib import Path


def shapes(R):
    for h in range(1,2*R,2):
        if gcd(h,R)!=1:
            continue
        for e in (-1,1):
            for P in range(1,8*R**3+1):
                y=h*P+e
                if (y*y+y*e+1)%R==0:
                    yield R,P,h,e


def cert(R,P,h,e,side,extend=False):
    y=h*P+e
    A=(y**3-e)//(R*P)
    assert A%2 and gcd(y,R*P)==1
    B,w=divmod(h*(h*P+2*e),R)
    s=4*(1+w*P)
    off=side*(B-s)-(side<0)
    cut=F(w,R) if side<0 else 1-F(w,R)
    a=F(h,2*R)
    for shift in (0,side*F(1,16)):
        frac=F(h*h*(h*P+3*e),2*R*R)+8*e*shift
        for k in range(2*R):
            z=8*e*(k*(k-1)//2)+2*A*k+frac
            for sq in range(2):
                for cb in range(2):
                    t=z//1+cb-off-sq
                    if t%4:
                        continue
                    p=(t//4*pow(s//4,-1,R))%R
                    start=(F(w,R)*(p-side)+side*a*a)%1
                    for move in range(2):
                        l=max(F(0),cut if sq else 0,1-z%1 if cb else 0,start-move)
                        r=min(F(1),1 if sq else cut,1 if cb else 1-z%1,
                              start-move+F(1,4)+F(int(extend),100))
                        if r-l>=F(1,100):
                            return shift,k,sq,cb,l,r,p
    return None


def sweep(R,P,h,e,side,data):
    # Extra check. Actually locate the position by monotone bisection.
    m=4*R*P
    b=m+1
    E=m//16+100*isqrt(m)
    y=h*P+e
    x=2*y
    X=x**3
    A=(y**3-e)//(R*P)
    assert 2*X==4*m*A+16*e and A%2 and gcd(m,x*x)==4
    H=2*R*R
    if data:
        shift,k0,sq,cb,l,r,p=data
        target=l+F(200,isqrt(m)) if R==1 else (l+r)/2
    else:
        T=9 if R==3 else R
        gap=m//(2*T)
        k0=(-(2*e*(side*gap-1)+A)*pow(4*e,-1,T))%T
        shift=F(0)
        target=(F(1,2)-F(h*h*(h*P+3*e),2*R*R))%1
    j=shift*m
    k=int(j+side*(2*H+(side*(k0-j))%H))
    assert 2*H<=side*(k-j)<3*H and (k-k0)%H==0
    raw=8*e*(k*(k-1)//2)+2*A*k+(F(h*h*(h*P+3*e),2*R*R)+8*e*shift)//1
    def lift(i):
        t=side*i*H
        v=raw+8*e*t*(k-j)+4*e*t*(t-1)+12*h*side*i*R
        assert v%1==0
        return int(v)
    goal=target*m
    goal+=m*((raw-goal)//m+(e>0))
    lo,hi=0,isqrt(m)//H
    assert e*(lift(hi)-goal)>0
    while hi-lo>1:
        mid=(lo+hi)//2
        if e*(lift(mid)-goal)>=0:
            hi=mid
        else:
            lo=mid
    k1=k+side*hi*H
    def label(t):
        assert (-E<=t<=-1 if side<0 else 2<=t<=E-5)
        return b*(X*pow(b,t,m**3)%m**3)//m**3
    digit=label(k1)
    if data:
        B,s=divmod(x*x,m)
        assert digit==lift(hi)%m+cb
        d=digit-sq-side*(B-s)+(side<0)
        assert d%4==0
        v=(d//4*pow(s//4,-1,m//4))%(m//4)
        assert 2<=v<=E-3 and v%R==p
        assert digit==b*((side*x*x*pow(b,side*v-1,m*m))%(m*m))//(m*m)
    else:
        assert gap>0 and digit==label(k1+side*gap)


def finite():
    for R in (1,7):
        count=extra=0
        for _,P,h,e in shapes(R):
            for side in (-1,1):
                data=cert(R,P,h,e,side)
                if not data:
                    assert R==1
                    data=cert(R,P,h,e,side,True)
                    extra+=1
                assert data
                count+=1
                # A lift near the lower bound in the same residue class.
                period=8*R**3
                M=P+period*(10**16//(4*R*period)+1)
                sweep(R,M,h,e,side,data)
        print('R, cases, using extension',R,count,extra)
        assert (count,extra)==((32,8) if R==1 else (18816,0))


def pairs():
    count=0
    for R in range(3,362,2):
        if R==7:
            continue
        for e in (-1,1):
            for h in (1,2*R-1):
                M=10**16//(4*R)+1
                for P in range(M,M+R):
                    y=h*P+e
                    if (y*y+y*e+1)%R==0:
                        for side in (-1,1):
                            sweep(R,P,h,e,side,None)
                            count+=1
    print('Extra cube-pair tests',count)


def controls():
    seen=[]
    path=Path(__file__).resolve().parents[3]/'PUSH24/XII11/data/elines_1001_1e6.txt'
    for line in path.read_text().splitlines():
        _,b,x,side,length=line.split()
        b,x,length=map(int,(b,x,length))
        m=b-1
        if gcd(x*x,m)!=4:
            continue
        if not any((x**3-s*8)%(4*m)==2*m for s in (-1,1)):
            continue
        low=side=='J'
        sign=-1 if low else 1
        sq={b*((sign*x*x*pow(b,sign*p-1,m*m))%(m*m))//(m*m)
            for p in range(2,length-2)}
        K=range(-length,0) if low else range(2,length-4)
        cb={b*((x**3*pow(b,k,m**3))%m**3)//m**3 for k in K}
        assert len(sq|cb)==length-4+len(K)
        seen.append((m,x,side,length))
    print('Control',seen)
    assert seen==[(1096,546,'K',110)]


if __name__=='__main__':
    assert __debug__
    controls()
    pairs()
    finite()
