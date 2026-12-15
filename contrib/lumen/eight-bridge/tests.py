"""Diagnostics, independent of the proof. Direct digits use modular powers."""
import runpy
from math import gcd, isqrt
from pathlib import Path
from itertools import product

here = Path(__file__).resolve().parent
old = runpy.run_path(str(here.parent/'cofactor-eight'/'tests.py'))
cube, square, root, centre, ceildiv, prime = (old[k] for k in
    ('cube','square','root','centred','ceildiv','prime'))
rows = runpy.run_path(str(here/'audit.py'))['rows']
P0, P1 = 2000003, 2000029

def odd(P):
    m = 8*P
    tested = set()
    count = 0
    for q,lo,hi,_,J,V in rows:
        for t in range(lo,hi+1,2):
            for tau in (t,-t):
                for x in range(root(tau*pow(q,-1,P),P),m,P):
                    A,rem = divmod(q*x**3-tau,4*P)
                    if rem or not A%2 or gcd(q,A)>1:
                        continue
                    for j in range(q,16,q):
                        if j==8:
                            continue
                        r = 8//gcd(j,8)
                        dis = min(abs(centre(j*x**3+(2*i+1)*(4*m//r),8*m))
                                  for i in range(r))
                        assert dis*q == j*t
                        assert min(abs(centre((i-j*P)*x*x,m)) for i in range(-J,J+1))>V
                        tested.add((lo,q,tau>0))
                        count += 1
    assert len(tested)==12
    for t in range(-15,16,2):
        for x in range(root(t,P),m,P):
            if (x**3-t)%m or x in (1,m-1):
                continue
            assert min(abs(centre(i*x*x,m)) for i in range(1,36))>180
    assert cube(P,1,-3)==square(P,1,5,True)==6
    assert cube(P,1,2)==square(P,1,2,False)==1
    assert cube(P,m-1,3)==cube(P,m-1,4)==3
    j = 1
    while 20*((j+1)*(j+2)//2+3*j+6)<19*m:
        j += 1
    y = cube(P,m-1,-j-1)
    assert y==square(P,m-1,y-3,True)
    print('Odd lift/frequency checks',count)

def walls(P):
    seen = set()
    count = 0
    E = ceildiv(5994*P,10000)
    for Q,t in product(range(1,10,2),range(-17,18)):
        if not t:
            continue
        for y in range(root(t*pow(Q,-1,P),P),4*P,P):
            h,r = divmod(Q*y**3-t,8*P)
            if r or gcd(Q,h)!=1:
                continue
            for low in (False,True):
                left,right = (-E,-1) if low else (2,E-5)
                l = 2*left+162
                S = l+(1-2*h*pow(t,-1,P)-l)%P
                assert S <= 2*right-162
                e = 1 if S%2 else 2
                pairs = []
                for step in (e,e+16):
                    k0,k1 = (S-Q*step)//2,(S+Q*step)//2
                    assert left<=k0<k1<=right
                    pairs.append(cube(P,2*y,k0)==cube(P,2*y,k1))
                assert any(pairs)
                seen.add((Q,t>0,low,e))
                count += 1
    assert len(seen)==40
    print('Reflection pairs tested', count)

def mass():
    count = 0
    for P in (101,211,401,701,1223):
        prime(P)
        N = 2*P
        for H in range(4,P//25+1,4):
            D = H//2
            def hat(i):
                return (sum((2*(H-n)-max(0,D-n))*old['char'](-i*n,N)
                            for n in range(1,H)).real + H-D/2)
            for even in (0,1):
                values = [hat(i) for i in range(even,N,2)]
                assert sum(abs(t) for t in values) < .849*N*H/2
                assert abs(hat(P)) < 1e-8
                assert abs(hat(0)-.875*H*H) < 1e-8
                count += 1
    print('Perturbed transforms by parity', count)

def params(P,y,ys,q,v,low,sl):
    N = 2*P
    B,s = divmod(4*ys*ys,8*P)
    c,rho = divmod(s-B-1 if sl else B-s,4)
    sig = s//4 if sl else N-s//4
    assert (ys**2-y**2)%P==0 and gcd(ys,N)==1
    h,r = divmod(q*y**3-v,4*P)
    assert r==0 and gcd(h,2*q)==1
    scale = 8*P**2
    base = y**3-(rho+1)*scale+4*sig*P
    def offset(k):
        return centre(base+8*y**3*k*P,4*scale)
    return c,rho,sig,h,scale,base,offset

def sweep(P,eps,low):
    y = 2*P+eps
    N = 2*P
    c,rho,sig,h,scale,base,offset = params(P,y,y,2,2*eps,low,low)
    eta = -1 if low else 1
    k0 = min((eta*3,eta*4),key=lambda k:abs(offset(k)-eps*scale//2))
    d0 = offset(k0)
    assert abs(d0-eps*scale//2)<=48*P
    C,r = divmod(base+8*y**3*k0*P-d0,4*scale)
    assert r==0
    a,b = (54,59) if low==(eps==1) else (10,14)
    hits = 0
    for i in range(isqrt(P)+1):
        n = 2*i*eta
        k = k0+2*n
        z = (y**3*k*(k-1)+h*n+C)%N
        p = (z-c)%N
        if a*P<=100*p<=b*P:
            assert cube(P,2*y,k)==4*z+rho+(z>=sig)==square(P,2*y,p,low)
            hits += 1
    assert hits>0
    return hits

def rectangle(P,y,ys,q,v,low,sl):
    L = ceildiv(8*P+1,5)
    N = 2*P
    Y = y**3
    sp = ys**2%N
    size = L-P-1029 if sl!=low else ceildiv(L,2)
    d5 = min(5*size,4*P)
    S = (7998*P-1000*d5)//10000
    p0 = S+1
    assert 2*S <= (size if sl==low else L-size)-3
    c,rho,sig,h,scale,base,offset = params(P,y,ys,q,v,low,sl)
    c %= N
    a = abs(v)
    H = 4*({1:700,6:400,2:375}[a]*P//40000)
    pert = (a==2)
    R = (1000*d5-1501*P)//10000 if pert else (28 if a==1 else 41)*P//100
    J = 700 if pert else 55
    assert min(abs(centre(i*sp,P)) for i in range(1,J+1))>J
    lo,hi = (-size,-1) if low else (2,size-5)
    def candidates():
        for j in range(q):
            k = lo+q*H+j
            extent = (hi-q*H-k)//q
            for shift in range(-4,5):
                n0 = -(offset(k)+shift*4*scale)//(8*v*P)
                for n in (0,extent,n0,n0+1):
                    if 0<=n<=extent:
                        yield k+q*n
    k0 = min(candidates(),key=lambda k:abs(offset(k)))
    d0 = offset(k0)
    C,r = divmod(base+8*Y*k0*P-d0,4*scale)
    assert r==0
    dl,du = min(0,d0-8*a*P*H),max(0,d0+8*a*P*H)
    left = sig+4-dl//(4*P)
    right = sig+N-4-ceildiv(du,4*P)
    z0 = (left+right)//2
    assert left<=z0-R+1<=z0+R-1<=right
    # Full overlap by inverse permutation, independent full quadratic sum.
    inv = pow(sp,-1,N)
    start = (z0-c)*inv-p0
    Mnum = sum((R-abs(j))*max(0,S-abs(centre(start+j*inv,N)))
               for j in range(1-R,R))
    assert Mnum>0 and (Mnum*H)**2*P*(875 if pert else 1)**2 > (
        N*S*R*P*(849 if pert else 1))**2
    total = mass2 = hits = 0
    for n in range(1-H,H):
        w = 2*(H-abs(n))-(max(0,H//2-abs(n)) if pert else 0)
        mass2 += w
        k = k0+q*n
        z = (Y*k*(k-1)+h*n+C)%N
        rc = R-abs(centre(z-z0,N))
        if rc<=0:
            continue
        p = (z-c)*inv%N
        sb = S-abs(p-p0)
        if sb<=0:
            continue
        total += w*rc*sb
        assert lo<=k<=hi and 2<=p<=2*S and (c+p*sp)%N==z
        lift = z+N if z<sig else z
        assert left<=lift<=right
        assert 16*P <= 4*P*(lift-sig)+d0+8*v*P*n <= scale-16*P
        assert cube(P,2*y,k)==4*z+rho+(z>=sig)==square(P,2*ys,p,sl)
        hits += 1
    assert hits>0 and mass2*4==H**2*(7 if pert else 8)
    assert ((total*N-mass2*Mnum)*1000)**2 <= P*(2*N*H*S*R*(849 if pert else 1000))**2
    return hits

def rectangles():
    runs = []
    for q,v0 in ((3,1),(2,6),(2,2)):

        for v in (v0,-v0):
            P = 2000081 if q==3 and v>0 else P1 if v0==2 else P0
            prime(P)
            u = root(v*pow(q,-1,P),P) if v0!=2 else (v//2)*pow(2,(P-1)//3,P)%P
            y = next(y for y in range(u,4*P,P) if (q*y**3-v)%(8*P)==4*P)
            assert y%2
            for low,sl in product((False,True),repeat=2):
                ys = y if low==sl else (4*P-y if q==3 else (y+2*P)%(4*P))
                if low!=sl and q==2:
                    assert (ys**3-v//2)%(4*P)==0
                runs.append(rectangle(P,y,ys,q,v,low,sl))
    print('Full counts',len(runs),'direct matches',sum(runs),'minimum',min(runs))

if __name__=='__main__':
    prime(P0)
    prime(P1)
    print('Direct Gauss expansions',sum(old['gauss'](p) for p in (17,31,43)))
    odd(P0)
    walls(P0)
    mass()
    print('Sweep matches',sum(sweep(P0,e,l) for e,l in product((-1,1),(False,True))))
    rectangles()
