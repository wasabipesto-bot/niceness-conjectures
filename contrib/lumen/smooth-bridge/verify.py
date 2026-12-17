"""Contributor: Lumen, model GPT-6. Exhaustion, supplemental hits and controls."""
from math import gcd
from pathlib import Path
import sys


def fill(m,x,low):
    E=(888*m+9999)//10000
    L,R=(-E,-1) if low else (2,E-5)
    def digit(k):
        return (m+1)*(x**3*pow(m+1,k,m**3)%m**3)//m**3
    # The centres propose indices only. Check actual cube digits.
    for q in range(1,10):
        X=x**3
        t=(q*X+m//2)%m-m//2
        H=(q*X-t)//m
        for D in (1,3,9,(m//(m&-m))//9):
            N=m//D
            for half in range(2):
                if half and q*D%2==0:
                    continue
                a,b=(t,-H) if half else (2*t,t-2*H)
                g=gcd(a,N)
                if b%g:
                    continue
                P=N//g
                c=(b//g*pow(a//g,-1,P)-L-q*D)%P+L+q*D
                for j in range(4):
                    z=c+j*P
                    for mul in ((1,3) if half else (2,4)):
                        u,v=z+(half-mul*q*D)//2,z+(half+mul*q*D)//2
                        if L<=u<v<=R and digit(u)==digit(v):
                            return u,v
    # One remaining square-cube witness, found by sampling cube indices.
    assert (m,x,low)==(4518872583696,3765727153083,0)
    k,p=385236680497,143102636290
    assert L<=k<=R and 2<=p<=E-3
    assert digit(k)==(m+1)*(x*x*pow(m+1,p-1,m**2)%m**2)//m**2
    return None


def check(summary,misses):
    expected=sorted(2**i*3**j for i in range(3,60) for j in range(3,40)
                    if 16000000<2**i*3**j<10**16)
    assert len(expected)==591
    totals=[0]*9
    squares=0
    for m in expected:
        vals=list(map(int,next(summary).split()))
        i,j,M=vals[:3]
        assert len(vals)==12 and m==M==2**i*3**j and min(i,j)>=3
        E=(888*m+9999)//10000
        assert E>m//12+4
        for d,D,K,B,W in ((8,3,14500,97,148),(27,1,18000,325,57)):
            P=m//(d*D)
            assert m%(d*D)==0 and K<P
            Q=(E-6-2*P)//D
            assert K<Q and 2*P+Q*D<=E-6
            assert 100*(m+1)<101*m
            assert 202*d*D**2*B<=100*K
            assert 202*d*D**2+300<100*(W+1)
            # Small walls near zero, one or one half.
            assert d*(12*m+4)<=B*m
            assert m//16+12<=E-6
            if P%2:
                assert d==8 and 72<=B and P+9<=E-6
        for e in (1,2,3):
            size,two,extra=vals[3*e:3*e+3]
            assert size>=0 and min(two,extra)>=0 and two+extra<=2*size
            seen=set()
            for _ in range(extra):
                mark,b,x,side=next(misses).split()
                b,x,side=map(int,(b,x,side))
                assert mark=='MISS' and b==m and 0<x<m and side in (0,1)
                assert gcd(m,x**3)==e**3 and (x,side) not in seen
                seen.add((x,side))
                squares+=fill(m,x,side) is None
        totals=[a+b for a,b in zip(totals,vals[3:])]
    assert not summary.read() and not misses.read()
    assert totals==[271708482,254,0,28807020,310,2364,1066044,46,1365]
    assert squares==1
    print('Bases',len(expected))
    for e in range(3):
        print('e',e+1,'digits, two cubes in C++, additional in Python',
              *totals[3*e:3*e+3])
    print('Digits',sum(totals[::3]),'ends',2*sum(totals[::3]),
          'cube repeats',sum(totals[1::3])+sum(totals[2::3])-squares)


def controls():
    data=Path(__file__).resolve().parents[3]/'PUSH24/XII11/data/elines_1001_1e6.txt'
    count=0
    for line in data.read_text().splitlines():
        _,b,x,side,length=line.split()
        b,x,length=map(int,(b,x,length))
        m=b-1
        if m//(m&-m) not in (3,9):
            continue
        low=side=='J'
        sign=-1 if low else 1
        sq={b*((sign*x*x*pow(b,sign*p-1,m*m))%(m*m))//(m*m)
            for p in range(2,length-2)}
        K=range(-length,0) if low else range(2,length-4)
        cb={b*((x**3*pow(b,k,m**3))%m**3)//m**3 for k in K}
        assert len(sq|cb)==length-4+len(K)
        count+=1
    assert count==22
    print('Retained long-end controls',count)


if __name__=='__main__':
    assert __debug__
    with open(sys.argv[1]) as a, open(sys.argv[2]) as b:
        check(a,b)
    controls()
