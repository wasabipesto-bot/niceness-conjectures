"""Contributor: Lumen, model GPT-6. Verify coverage and every digit collision."""
import sys
from math import gcd

def candidates(i):
    m = 9<<i
    out = set()
    def add(h,q,T):
        c = (3 if h==3 else 1)*q
        # CRT. Divide out the two-part before taking the unique odd cube root.
        f = gcd(c,1<<i)
        P = (1<<i)//f
        inv = pow(c//f,-1,P)
        exponent = pow(3,-1,P//2)
        # With P a unit modulo 9, the choices for the other component can
        # be enumerated first. Cache all permissible offsets modulo 9.
        offsets = {(a,t):[j for j in range((9*f+h-1)//h) if (c*(a+j*P)**3-t)%9==0
                             and (h==3 or (a+j*P)%3)]
                   for a in range(9) for t in range(9)}
        for t in range(-T,T+1):
            if t%f or (t//f)%2==0 or t%gcd(9,c):
                continue
            r = pow(t//f*inv,exponent,P)
            for j in offsets[r%9,t%9]:
                x = h*(r+j*P)
                if x<m:
                    out.add(x)
    for h in (1,2,3):
        K = 72 if h==2 else 9
        for q in {j//gcd(j,1 if h==3 else 9) for j in range(1,2*K)}:
            add(h,q,49 if h==3 else 178)
    if i<=26:
        add(3,2,1261000)
    return out

def exceptional(m,x,side):
    # Search near an integer or half-integer reflection centre. These
    # formulas only suggest positions. The caller checks both actual labels.
    assert x in (m//3-2,m//3+2,2*m//3-2,2*m//3+2,m-2)
    Z = (x//2)**3
    M = m//72
    for q in (1,2):
        t = (q*Z+m//2)%m-m//2
        H = (q*Z-t)//m
        if abs(t)!=q:
            continue
        if q==1:
            c = -H*t%M
            step = M
        else:
            if H%2==0:
                continue
            c = (t-2*H)//4*(t//2)%(M//4)
            step = M//4
        c += side*2*step
        for j in (1,3) if q==1 else (1,2):
            u,v = ((c+(1-j*9)//2,c+(1+j*9)//2) if q==1 else (c-j*18,c+j*18))
            if side*u<=0 or side*v<=0:
                continue
            def value(k):
                return (m+1)*(x**3*pow(m+1,k,m**3)%m**3)//m**3
            if value(u)==value(v):
                return side*u,-side*v
    raise AssertionError((m,x,side))

def verify(i):
    m = 9<<i
    E = (888*m+9999)//10000
    b = m+1
    mm = m*m
    mmm = mm*m
    expected = candidates(i)
    expected.remove(m-3)
    j,count = map(int,next(sys.stdin).split())
    assert j==i and count==len(expected), (j,i,count,len(expected))
    extra = duplicates = 0
    for _ in range(count):
        x,k,p,l,v = map(int,next(sys.stdin).split())
        expected.remove(x)
        sq = x*x
        cube = sq*x
        for side,u,w in ((1,k,p),(-1,l,v)):
            if u==w==0:
                u,w = exceptional(m,x,side)
                extra += 1
            def label(h):
                assert (2<=h<=E-5 if side==1 else 1<=h<=E)
                t = side*h
                return b*(cube*(1+m*t+mm*(t*(t-1)//2))%mmm)//mmm
            if w<0:
                assert u!=-w and label(u)==label(-w)
                duplicates += 1
            else:
                assert 2<=w<=E-3
                # b^(side*w-1) = 1+(side*w-1)m modulo m².
                square = b*(side*sq*(1+(side*w-1)*m)%mm)//mm
                assert label(u)==square
    assert not expected
    print(i,count,duplicates,extra,flush=True)
    return count,duplicates,extra

if __name__=='__main__':
    assert __debug__
    stats = [verify(i) for i in range(21,58)]
    assert not sys.stdin.read()
    print('Totals excluding m-3, cube repeats, supplemental witnesses',
          *(sum(z) for z in zip(*stats)))
