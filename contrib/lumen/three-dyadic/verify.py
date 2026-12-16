"""Contributor: Lumen, model GPT-6. Verify coverage and every digit collision."""
import sys
from math import gcd

def candidates(i):
    m = 3<<i
    out = set()
    def add(h,q,T):
        c = (9 if h==3 else 1)*q
        # CRT. Divide out the two-part before taking the unique odd cube root.
        f = gcd(c,1<<i)
        P = (1<<i)//f
        inv = pow(c//f,-1,P)
        exponent = pow(3,-1,P//2)
        # With P a unit modulo 3, the choices for the other component can
        # be enumerated first. Cache all permissible offsets modulo 3.
        offsets = {(a,t):[j for j in range((3*f+h-1)//h) if (c*(a+j*P)**3-t)%3==0
                             and (h==3 or (a+j*P)%3)]
                   for a in range(3) for t in range(3)}
        for t in range(-T,T+1):
            if t%f or (t//f)%2==0 or t%gcd(3,c):
                continue
            r = pow(t//f*inv,exponent,P)
            for j in offsets[r%3,t%3]:
                x = h*(r+j*P)
                if x<m:
                    out.add(x)
    for h in (1,2,3):
        K = 24 if h==2 else 3
        for q in {j//gcd(j,1 if h==3 else 3) for j in range(1,2*K)}:
            add(h,q,31 if h==3 else 83)
    if i<=24:
        add(3,2,444000)
    return out

def alternate(m,x,side,E):
    # Reflection at m-2. Else seek a collision in a longer window.
    if x==m-2:
        H = (2*(x//2)**3+2)//m
        c = ((1+H)//2)%(m//96)+side*2*(m//96)
        for j in (6,12):
            def value(k):
                return (m+1)*(x**3*pow(m+1,k,m**3)%m**3)//m**3
            if value(c+j)==value(c-j):
                return side*(c+j),-side*(c-j)
    else:
        B,s = divmod(x*x,m)
        assert gcd(s,m)==3
        iv = pow(s//3,-1,m//3)
        seed = x
        for _ in range(20000):
            seed = (seed*6364136223846793005+1442695040888963407)%2**64
            k = (seed%(E-7)+2)*side
            z = (m+1)*(x**3*(1+k*m+k*(k-1)//2*m*m)%m**3)//m**3
            cut = s if side==-1 else m-s
            v = (z-(z>cut)-(B-s if side==1 else s-B-1))%m
            p = v//3*iv%(m//3)
            if v%3==0 and z!=cut and 2<=p<=E-3:
                return k*side,p
    raise AssertionError((m,x,side))

def verify(i):
    m = 3<<i
    b = m+1
    mm = m*m
    mmm = mm*m
    expected = candidates(i)
    j,count = map(int,next(sys.stdin).split())
    assert j==i and count==len(expected), (j,i,count,len(expected))
    survivors = {1:set(),-1:set()}
    duplicates = 0
    for _ in range(count):
        x,k,p,l,v = map(int,next(sys.stdin).split())
        expected.remove(x)
        sq = x*x
        cube = sq*x
        for side,u,w in ((1,k,p),(-1,l,v)):
            E = (84*m+999)//1000
            if u==w==0:
                if x!=m-2:
                    survivors[side].add(x)
                    E = (116*m+999)//1000
                u,w = alternate(m,x,side,E)
            def label(h):
                assert (2<=h<=E-5 if side==1 else 1<=h<=E)
                t = side*h
                return b*(cube*(1+m*t+mm*(t*(t-1)//2))%mmm)//mmm
            if w<0:
                assert u!=-w and label(u)==label(-w)
                duplicates += 1
            else:
                assert 2<=w<=E-3
                square = b*(side*sq*(1+(side*w-1)*m)%mm)//mm
                assert label(u)==square
    assert not expected
    assert all(a==c for a in survivors[1] for c in survivors[-1])
    print(i,count,duplicates,sorted(survivors[1]),sorted(survivors[-1]),flush=True)
    return count,duplicates,sum(map(len,survivors.values()))

if __name__=='__main__':
    assert __debug__
    stats = [verify(i) for i in range(23,58)]
    assert not sys.stdin.read()
    assert [sum(z) for z in zip(*stats)]==[326663,71,20]
    print('Totals digits, repeated cubes, longer windows',*(sum(z) for z in zip(*stats)))
