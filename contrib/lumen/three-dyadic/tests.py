"""Contributor: Lumen, model GPT-6. Positive controls and centre tests."""
from pathlib import Path
from random import Random
from math import isqrt

def positive():
    seen = set()
    for line in (Path(__file__).resolve().parents[3]/'PUSH24/XII11/data/elines_1001_1e6.txt').read_text().splitlines():
        _,b,x,side,length = line.split()
        b,x,length = map(int,(b,x,length))
        m = b-1
        if m//(m&-m)!=3:
            continue
        assert x%6==3 and x**3//3%m==3
        labels = set()
        sign = 1 if side=='K' else -1
        for p in range(2,length-4):
            a = b*((sign*x*x*pow(b,sign*p-1,m*m))%(m*m))//(m*m)
            c = b*((x**3*pow(b,sign*p,m**3))%m**3)//m**3
            assert a!=c and a not in labels and c not in labels
            labels.update((a,c))
        seen.add((m,side))
    assert seen=={(3<<9,'K'),(3<<17,'J')}
    print('Long-end subwindows retained',len(seen))

def centres():
    rand = Random(57)
    checked = forced = 0
    for i in (23,24,25,57,58):
        m = 3<<i
        for d in (1,8,3):
            D = {1:12,8:3,3:2}[d]
            P = m//(4*d*D)
            for sign in (-1,1):
                for j in range(300):
                    u = sign*(6*rand.randrange(490)+1)
                    p = 6*rand.randrange(240 if d==1 else 1900)+1
                    if d==3:
                        u = 3*(2*rand.randrange(190)+1)*sign
                        if j%2==0:
                            p = 1
                    Z = pow(p,-1,m)*u%m+m//2
                    H,t,q = (2*p*Z-2*u)//m,2*u,2*p
                    assert H%2 and t%4==2 and q*Z==m*H+t
                    c = ((t-2*H)//4*pow(u,-1,P))%P+P*rand.randrange(-40,40)
                    def phase(k):
                        return (m+1)*d*Z*(m*k*(k-1)//2+k)
                    offset = -phase(c-q*D)-(m+1)*d*D*t
                    def label(k):
                        return (phase(k)+offset)//(m*m)%(m+1)
                    def miss(z):
                        assert (t*(2*z-1)+2*H)%(4*P)==0
                        return label(z-q*D)!=label(z+q*D)
                    assert miss(c)
                    if d!=3:
                        assert not (miss(c+P) and miss(c+2*P))
                    elif miss(c+P):
                        t1 = (2*Z+m//2)%m-m//2
                        assert (2*Z-t1)//m%2 and t1%4==2
                        assert abs(t1)*m<192*(m+1)*abs(t)
                        forced += 1
                    checked += 1
    assert forced>0
    print('Forced first misses, translated residues',checked,forced)

def exceptional():
    count = 0
    for i in (58,59,60,61,127,128,333,1000):
        m = 3<<i
        E = (84*m+999)//1000
        for side in (1,-1):
            def check(x,k,p,W):
                assert 2<=side*k<=E-5 and 2<=p<=E-3
                b = m+1
                assert b*(x**3*pow(b,k,m**3)%m**3)//m**3==W
                assert b*(side*x**2*pow(b,side*p-1,m*m)%(m*m))//(m*m)==W
            check(3,side*2,4 if side==1 else 8,27 if side==1 else 81)
            h, = [z for z in (1,2) if (z*m+side*15)%9==0]
            def val(j):
                k = side*j
                return h*m-9+27*k-27*k*(k-1)//2
            lo,hi = 4,isqrt(4*m)
            while hi-lo>1:
                mid = (lo+hi)//2
                if val(mid)*2>m:
                    lo = mid
                else:
                    hi = mid
            W = val(hi)
            assert m<=4*W<=2*m
            check(m-3,side*hi,(W+side*15)//9,W)
            count += 2
    print('Direct matches at 3 and m-3',count)

if __name__=='__main__':
    positive()
    centres()
    exceptional()
