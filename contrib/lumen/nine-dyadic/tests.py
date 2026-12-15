"""Contributor: Lumen, model GPT-6. Controls for issue 53."""
from pathlib import Path
from math import gcd
from random import Random

rng = Random(53)

def long_ends():
    path = Path(__file__).resolve().parents[3]/'PUSH24/XII11/data/elines_1001_1e6.txt'
    seen = set()
    for line in path.read_text().splitlines():
        _,b,x,side,length = line.split()
        m,x,length = int(b)-1,int(x),int(length)
        if m//(m&-m)!=9:
            continue
        assert x==m-3 and x**3//9%m==m-3
        labels = set()
        # Compare a forced subwindow via powers in the two moduli.
        for j in range(2,length-4):
            k = j if side=='K' else -j
            p = j-1 if side=='K' else -j-1
            s = 1 if side=='K' else -1
            sq = (m+1)*((s*x*x*pow(m+1,p,m*m))%(m*m))//(m*m)
            cu = (m+1)*((x**3*pow(m+1,k,m**3))%m**3)//m**3
            assert sq!=cu and sq not in labels and cu not in labels
            labels.update((sq,cu))
        seen.add((m,side))
    assert seen=={(9*2**i,side) for i in range(7,17) for side in ('J','K')}
    print('Long ends retained',len(seen))

def reflections():
    count = branches = 0
    for i in (58,59,100):
        m = 9*2**i
        for d,half in ((1,False),(8,False),(9,False),(8,True)):
            D = 2 if d==9 else 9
            M = m//(d*D)
            for sign in (-1,1):
                for eta in ((1,-1) if d==9 else (1,)):
                    branches += 1
                    for _ in range(300):
                        q0 = rng.choice((1,5))+6*rng.randrange(24 if half else 250000)
                        t0 = sign*(1+6*rng.randrange(117 if half else 720000))
                        q = q0 if half else 2*q0
                        t = t0 if half else 2*t0
                        Z = pow(q0,-1,m)*t0%m + m*rng.randrange(-m,m)
                        if not half:
                            Z += m//2
                        H = (q*Z-t)//m
                        W = rng.randrange(-m*m,m*m) if eta<0 else 0
                        if half:
                            c = (-H*pow(t,-1,M))%M + rng.randrange(-50,50)*M
                            assert (t*c+H)%M==0
                            def ends(j):
                                return c+(1-j*q*D)//2,c+(1+j*q*D)//2
                        else:
                            c = ((t-2*(eta*H+q*W))//4*pow(t//2,-1,M//4))%(M//4)
                            c += rng.randrange(-50,50)*(M//4)
                            assert (t*(2*c-1)+2*(eta*H+q*W))%M==0
                            def ends(j):
                                return c-j*q*D,c+j*q*D
                        def raw(k):
                            return (m+1)*(d*Z*(m*m*k*(k-1)+2*m*eta*k)+2*m*m*d*W*k)
                        left,right = ends(1)
                        base = -raw(left)-(1 if half else 2)*(m+1)*D*d*t*m*eta
                        def label(k):
                            return (raw(k)+base)//(2*m**3)%(m+1)
                        assert label(left)!=label(right)
                        left,right = ends(3 if half else 2)
                        assert label(left)==label(right)
                        count += 1
    print('Reflections with first failure forced',count,'branches',branches)

def strides():
    total = 0
    for d,qs in ((1,(1,4)),(8,(4,8,16,20,28,32)),(9,(5,7))):
        g = 4 if d==8 else d
        step = 1 if d==9 else 9
        stride = step*d//g
        for q in qs:
            for _ in range(12):
                H = rng.choice((1,-1,1+2*q))
                k = rng.randrange(-10000,10000)
                Z = 2*rng.randrange(10000)+1
                def Q(j):
                    v = k+q*step*j
                    return (d//g)*(Z*(v*(v-1)//2)+H*step*j)
                def reduced(j):
                    value,r = divmod(Q(j)-Q(0),stride)
                    assert not r
                    return value
                U,V = reduced(2)-2*reduced(1),reduced(1)
                assert U==Z*q*q*step
                if q%2:
                    assert (reduced(4096)-reduced(0))%4096==2048
                else:
                    assert V%2 and len({reduced(j)%4096 for j in range(4096)})==4096
                for j in range(-12,13):
                    assert reduced(j)==U*(j*(j-1)//2)+V*j
                total += 1
    print('Reduced quadratics',total)

if __name__=='__main__':
    long_ends()
    reflections()
    strides()
