"""Diagnostics for issue 45, independent of the exhaustive check."""
from math import gcd, isqrt
from pathlib import Path
from random import Random
from itertools import product
from cmath import exp, pi

rng = Random(45)

def cube(m,x,k):
    return (m+1)*(x**3*pow(m+1,k,m**3)%m**3)//m**3

def square(m,x,p,low):
    return (m+1)*((-1 if low else 1)*x*x*pow(m+1,-p-1 if low else p-1,m*m)%(m*m))//(m*m)

def centre(v,m):
    return (v+m//2)%m-m//2

def cube_root(v,m):
    return pow(v,pow(3,-1,m//2),m)

def ceilings(x,y):
    return -((-x)//y)

def lines():
    path = Path(__file__).resolve().parents[3]/'PUSH24/XII11/data/elines_1001_1e6.txt'
    checked = 0
    slopes = set()
    for line in path.read_text().splitlines():
        _,b,x,side,L = line.split()
        m,x,L = int(b)-1,int(x),int(L)
        r = m
        for p in (2,3):
            while r%p==0:
                r //= p
        if r!=1:
            continue
        assert m%3==0 and 10*L>=m
        slopes.add(centre(x**3,m))
        low = side=='J'
        for j in (2,3,L//2,L-5):
            B,s = divmod(x*x,m)
            z = ((j+1)*s-B-1 if low else B+(j-1)*s)%m
            y = z+(z>=(s if low else m-s))
            assert y==square(m,x,j,low)
            k = -j if low else j
            v = x**3*(1+m*k+m*m*(k*(k-1)//2))%m**3
            assert (m+1)*v//m**3==cube(m,x,k)!=y
        checked += 1
    assert checked==46 and slopes=={-27,9,27}
    print('Mixed or 3-power E-line controls',checked,sorted(slopes))

def inverse_tests():
    checked = 0
    for e,low in product(range(24,30),(False,True)):
        m = 2**e
        E = ceilings(m,10)
        for _ in range(300):
            x = 4*rng.randrange(m//4)+rng.choice((1,2,3))
            B,s = divmod(x*x,m)
            g = gcd(s,m)
            inv = pow(s//g,-1,m//g)
            threshold,offset = (s,s-B-1) if low else (m-s,B-s)
            r = x**3*(1-m+m*m if low else (1+m)**2)%m**3
            diff = r*(m*m-m if low else m)%m**3
            for n in range(40):
                k = -n-1 if low else n+2
                digit = (m+1)*r//m**3
                assert digit==cube(m,x,k)
                v = (digit-(digit>threshold)-offset)%m
                p = (v//g)*inv%(m//g)
                if 2<=p<=E-3:
                    assert (digit==square(m,x,p,low))==(digit!=threshold and v%g==0)
                r,diff = (r+diff)%m**3,(diff+x**3*m*m)%m**3
                checked += 1
    print('Recurrence comparisons',checked)

def walls():
    checked = 0
    covered = set()
    for e,d,p,u in product((30,31,40,80),(1,8),(1,3,5,7,127,511),
                            (-4199,-7,-1,1,7,4199)):
        m = 2**e
        P = m//d
        y = cube_root((m//2+u)*pow(p,-1,m),m)
        if d==8 and y>=m//2:
            continue
        x = y if d==1 else 2*y
        A,rem = divmod(p*y**3-u,m//2)
        assert not rem and A%2
        q,D = (2*p,4) if d==1 else (p,1 if p>=4 else 4)
        step = m//(4*D) if d==1 else m//(16*D)
        c0 = ((u-A)//2*pow(u,-1,step))%step
        for low in (False,True):
            E = ceilings(m,10)
            left,right = (-E,-1) if low else (2,E-5)
            c = left+2*q*D+(c0-left-2*q*D)%step
            assert c+2*q*D<=right
            assert any(cube(m,x,c-i*q*D)==cube(m,x,c+i*q*D) for i in (1,2))
            covered.add((d,low,u>0,D))
            checked += 1
    assert len(covered)==12
    print('Reflection tests',checked)

def sums():
    checks = 0
    for P in (16,32,64,128):
        for _ in range(30):
            A,B = 2*rng.randrange(P)+1,2*rng.randrange(P)+1
            H = rng.randrange(2,P)
            for a in range(1,P):
                r = P//gcd(P,a)
                def f(n):
                    return exp((2j*pi/P)*((a*((A*n*n+B*n)//2))%P))
                assert abs(f(0)+f(r))<1e-10
                total = sum((H-abs(n))*f(n) for n in range(1-H,H))
                assert abs(total)**2 <= P*H**2+1e-6
                checks += 1
    print('Quadratic sum tests',checks)


def arc(P,y,q,t,low,special):
    N = 2*P
    m = 8*P
    E = ceilings(m,10)
    left,right = (-E,-1) if low else (2,E-5)
    Y = y**3
    x = 2*y
    B,s = divmod(x*x,m)
    c,rho = divmod(s-B-1 if low else B-s,4)
    sig = s//4 if low else N-s//4
    scale = 8*P**2
    base = Y-scale*(rho+1)+4*sig*P
    def offset(k):
        return centre(base+8*Y*k*P,4*scale)
    if special:
        h = (Y-t)//(2*P)
        eta = -1 if low else 1
        k0 = min((eta*3,eta*4),key=lambda k:abs(offset(k)+t*scale//2))
        assert abs(offset(k0)+t*scale//2)<=48*P
        a,b = (54,59) if low==(t==-1) else (10,14)
        ns = (eta*i for i in range(isqrt(P)+1))
    else:
        assert 0<y<4*P and q%2 and t%2
        assert min(abs(centre(i*y*y,P)) for i in range(1,86))>85
        h,r = divmod(q*Y-t,m)
        assert not r
        H,S,R = 9*P//1000,19*P//100,65*P//1000
        def candidates():
            for j in range(q):
                k = left+q*H+j
                lim = (right-q*H-k)//q
                for shift in range(-5,6):
                    n0 = -(offset(k)+shift*4*scale)//(8*P*t)
                    for n in (0,lim,n0,n0+1):
                        if 0<=n<=lim:
                            yield k+q*n
        k0 = min(candidates(),key=lambda k:abs(offset(k)))
        ns = range(1-H,H,max(1,H//2500))
    d0 = offset(k0)
    C,r = divmod(base+8*Y*k0*P-d0,4*scale)
    assert r==0
    if not special:
        delta = C%2
        start = (delta-c)%2
        dl,du = min(0,d0-8*P*abs(t)*H),max(0,d0+8*P*abs(t)*H)
        assert 1000*(du-dl)<856*scale
        lo = sig+4-dl//(4*P)
        hi = sig+N-4-ceilings(du,4*P)
        assert hi-lo>=4*R
        z0 = (lo+hi-2*delta)//4
        inv = pow(y*y,-1,P)
        c0 = (c+start*y*y-delta)//2
    hits = 0
    for n in ns:
        k = k0+(4 if special else q)*n
        assert left<=k<=right
        Q = Y*k*(k-1)+2*h*n+C
        z = Q%N
        if special:
            p = (z-c)%N
            if not a*P<=100*p<=b*P:
                continue
            d = d0+8*P*4*t*n
        else:
            Z = (Q-delta)//2
            if abs(centre(Z-z0,P))>=R:
                continue
            l = (Z-c0)*inv%P
            if abs(l-S-1)>=S:
                continue
            p = start+2*l
            d = d0+8*P*t*n
        assert 2<=p<=E-3 and (c+p*y*y)%N==z
        assert 16*P<=4*P*((z-sig)%N)+d<=scale-16*P
        assert square(m,x,p,low)==cube(m,x,k)==4*z+rho+(z>=sig)
        hits += 1
    assert hits>0
    return hits

def rectangles():
    runs = []
    sweep = 0
    for e in (30,31):
        m = 2**e
        P = m//8
        for sign,low in product((-1,1),(False,True)):
            sweep += arc(P,2*P+sign,1,sign,low,True)
        for q,t0 in product(range(1,10,2),range(1,12,2)):
            if gcd(q,t0)>1 or q==t0==1:
                continue
            y = cube_root(t0*pow(q,-1,m),m)
            t = t0 if y<m//2 else -t0
            y = min(y,m-y)
            for low in (False,True):
                runs.append(arc(P,y,q,t,low,False))
        assert cube(m,2,-2)==square(m,2,5,True)==24
        assert cube(m,2,2)==square(m,2,3,False)==8
        assert cube(m,1,-3)==square(m,1,5,True)
        assert cube(m,1,2)==square(m,1,2,False)
        assert cube(m,m-1,3)==cube(m,m-1,4)
        j = 1
        while 20*((j+1)*(j+2)//2+3*j+6)<19*m:
            j += 1
        y = cube(m,m-1,-j-1)
        assert y==square(m,m-1,y-3,True)
    print('Sweep matches',sweep,'sampled arcs',len(runs),'hits',sum(runs),'minimum',min(runs))

if __name__=='__main__':
    lines()
    inverse_tests()
    walls()
    sums()
    rectangles()
