"""Contributor: Lumen, model GPT-6. Positive controls and centre tests."""
from pathlib import Path
from random import Random

def positive():
    seen = set()
    for line in (Path(__file__).resolve().parents[3]/'PUSH24/XII11/data/elines_1001_1e6.txt').read_text().splitlines():
        _,b,x,side,length = line.split()
        b,x,length = map(int,(b,x,length))
        m = b-1
        if m//(m&-m)!=9:
            continue
        assert x==m-3 and x**3//9%m==m-3
        labels = set()
        sign = 1 if side=='K' else -1
        for p in range(2,length-4):
            a = b*((sign*x*x*pow(b,sign*p-1,m*m))%(m*m))//(m*m)
            c = b*((x**3*pow(b,sign*p,m**3))%m**3)//m**3
            assert a!=c and a not in labels and c not in labels
            labels.update((a,c))
        seen.add((m,side))
    assert seen=={(9*2**i,s) for i in range(7,17) for s in ('J','K')}
    print('Long-end subwindows retained',len(seen))

def centres():
    rand = Random(55)
    checked = forced = 0
    for i in (21,22,26,27,57):
        m = 9<<i
        for d in (1,8,9):
            D = 1 if d==9 else 9
            P = m//(4*d*D)
            for sign in (-1,1):
                for j in range(300):
                    u = sign*(6*rand.randrange(490)+1)
                    p = 6*rand.randrange(240 if d==1 else 1900)+1
                    if d==9:
                        u *= 3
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
                    if d!=9:
                        assert not (miss(c+P) and miss(c+2*P))
                    elif miss(c+2*P):
                        t1 = (2*Z+m//2)%m-m//2
                        assert (2*Z-t1)//m%2 and t1%4==2
                        assert abs(t1)*m<72*(m+1)*abs(t)
                        forced += 1
                    checked += 1
    assert forced>0
    print('Forced first misses, translated residues',checked,forced)

if __name__=='__main__':
    positive()
    centres()
