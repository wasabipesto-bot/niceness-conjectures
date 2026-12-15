"""Exact triangle counts at 7P just above 16 million."""
from pathlib import Path
from math import gcd
import runpy

S7=runpy.run_path(str(Path(__file__).resolve().parents[1]/'cofactor-seven'/'tests.py'))
root,centred,end_digit=(S7[k] for k in ('root','centre','end_digit'))

def test_units(P):
    m,b=7*P,7*P+1
    T=S7['weights'](P)
    W=S7['kernel']
    assert sum(2*W(j*P/b) for j in range(1,14))<6.51
    assert sum(2*W(j*P/b) for j in range(2,14,2))<3.01
    total=0
    for q in (2,4):
        for t in range(-63,64,2):
            u=root(t*pow(q,-1,P),P)
            for x in range(u,m,P):
                if x%7==0 or (q*x**3-t)%m:
                    continue
                for r in range(1,6):
                    assert abs(centred(r*x*x,P))>=46
                for j in range(q,14,q):
                    for r in range(-5,6):
                        assert S7['tri']((j*P-r)*x*x,m,T)<.020
                total+=1
    print('Unit cases at P =',P,total)

def rectangle(P,q,t,low):
    m,b=7*P,7*P+1
    T=S7['weights'](P)
    H,S,R=16*P//1000,349*P//1000,124*P//1000
    pc,kc=T+1,(-T if low else T+1)
    x=7*root(t*pow(7*q,-1,P),P)
    Y=x**3//49
    a,rem=divmod(q*Y-t,P)
    assert rem==0 and gcd(a,q)==1
    B,s=divmod(x*x,m)
    sp=x*x//7
    assert min(abs(centred(r*sp,P)) for r in range(1,46))>22
    c,rho=divmod(s-B-1 if low else B-s,7)
    sigma=s//7 if low else P-s//7
    base=Y-(rho+1)*P**2+sigma*P
    # Choose a centre on or near the middle lift of each residue, in P^-2 units.
    def candidates():
        for i in range(q):
            k=kc+i
            left=-((T-1-q*H+i)//q)
            right=(T-1-q*H-i)//q
            d=centred(7*Y*k*P+base,7*P*P)
            for shift in (-1,0,1):
                v=d+shift*7*P*P
                n0=(-v*t)//(7*P)
                for n in (n0,n0+1,left,right):
                    if left<=n<=right:
                        z=v+7*t*n*P
                        yield abs(z),k+q*n,z
    dist,k0,d0=min(candidates())
    C,rem=divmod(7*Y*k0*P+base-d0,7*P**2)
    assert rem==0 and 1000*dist<=639*P**2
    dl=min(0,1000*d0-112*P**2)
    du=max(0,1000*d0+112*P**2)
    zmin=sigma+4-dl//(1000*P)
    zmax=sigma+P-4-(du+1000*P-1)//(1000*P)
    zc=(zmin+zmax)//2
    assert zmin<=zc-R+1<=zc+R-1<=zmax

    # Compute M exactly by traversing the arc, not the square positions.
    inv=pow(sp,-1,P)
    Mnum=0
    for r in range(1-R,R):
        off=centred((zc+r-c)*inv-pc,P)
        if abs(off)<S:
            Mnum+=(S-abs(off))*(R-abs(r))
    assert 1000*Mnum>120*S*S*R
    # Test H^2/P * Mnum > (sqrt(P)+8)*H*S*R with exact integers.
    gap=H*Mnum-8*P*S*R
    assert gap>0 and gap*gap>P**3*S*S*R*R
    hits=bad=cnt=0
    sides=set()
    for n in range(1-H,H):
        k=k0+q*n
        assert abs(k-kc)<T
        z=(7*Y*(k*(k-1)//2)+a*n+C)%P
        r=centred(z-zc,P)
        if abs(r)>=R:
            continue
        p=pc+centred((z-c)*inv-pc,P)
        if abs(p-pc)>=S:
            continue
        cnt+=(H-abs(n))*(R-abs(r))*(S-abs(p-pc))
        if not 2<=z<=P-3:
            bad+=1
            continue
        d=d0+7*t*n*P
        assert 4*P<=((z-sigma)%P)*P+d<=P*P-4*P
        assert end_digit(b,x,k,3)==7*z+rho+int(z>=sigma)==end_digit(b,x,-p if low else p,2)
        hits+=1
        sides.add(z>=sigma)
    assert (P*cnt-H*H*Mnum)**2<=P**3*(H*S*R)**2
    assert bad<=8 and hits>0
    return hits,bad,sides

def all_rectangles(P):
    cases=[]
    flags=set()
    for q in range(2,13,2):
        for t in (-1,1):
            for low in (False,True):
                n,bad,sides=rectangle(P,q,t,low)
                cases.append((n,bad))
                flags.update((t,low,u) for u in sides)
    assert len(flags)==8
    print('Rectangles',len(cases),'matches',sum(n for n,_ in cases),
          'minimum',min(n for n,_ in cases),'excluded',sum(k for _,k in cases))

if __name__=='__main__':
    P=2285741
    assert S7['odd_prime'](P) and P%3==2
    S7['sums']()
    S7['boundaries']()
    test_units(P)
    all_rectangles(P)
