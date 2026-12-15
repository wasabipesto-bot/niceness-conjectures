"""Independent finite checks, standard library only. Run with assertions."""
from cmath import exp
from math import pi, isqrt
from random import Random

def centre(x,n):
    return (x+n//2)%n-n//2

def e(a,n):
    return exp(2j*pi*(a%n)/n)

def parity():
    total=0
    for P in (5,7,11,13,17):
        N=2*P
        for H in range(2,P,2):
            ms=[abs(sum(e(-f*k,N) for k in range(H)))**2 for f in range(N)]
            assert all(abs(sum(ms[i::2])-N*H/2)<1e-9 for i in (0,1))
        for Y in (1,2,P-1):
            for a in (0,1,2,3):
                for h in range(1,N):
                    if h==P:
                        continue
                    for f in range(N):
                        gauss=sum(e(h*(Y*k*(k-1)+a*k)+f*k,N) for k in range(N))
                        target=0 if (h*a+f)%2 else 4*P
                        assert abs(abs(gauss)**2-target)<1e-9
                        total+=1
    print('Completed sums with both frequency parities:',total)

def check_count(P,H,S,R,pc,kc,zc,c,sp,Y,a,C):
    # Direct weighted count by exact integers and a map on the square side.
    N=2*P
    M0=M1=cnt=0
    labels={}
    for p in range(pc-S+1,pc+S):
        z=(c+p*sp)%N
        w=(S-abs(p-pc))*max(0,R-abs(centre(z-zc,N)))
        if w:
            M0+=w
            M1+=w*(-1 if z%2 else 1)
            labels[z]=w
    for k in range(kc-H+1,kc+H):
        z=(Y*k*(k-1)+a*k+C)%N
        cnt+=(H-abs(k-kc))*labels.get(z,0)
    excess=M1*(-1 if C%2 else 1) if a%2==0 else 0
    assert (cnt*N-H*H*(M0+excess))**2<=P*(N*H*S*R)**2
    return cnt,M0,M1,labels

def random_checks():
    # First exercise both parities on random supports.
    rng=Random(37)
    fail=0
    for i in range(1800):
        P=rng.choice((11,17,31,67,101))
        h=2*rng.randint(1,P//2)
        s=rng.randint(1,P)
        r=rng.randint(1,P)
        step=rng.randrange(1,2*P,2)
        if step==P:
            step=1
        a=rng.randrange(6)
        k,p,z,c,C=[rng.randrange(-2*P,2*P) for _ in range(5)]
        y=rng.randrange(1,P)
        count,w,_,_=check_count(P,h,s,r,p,k,z,c,step,y,a,C)
        if (count*(2*P)-h*h*w)**2>P*(2*P*h*s*r)**2:
            fail+=1
    print('Exact random counts:',1800,'failures if extra main term omitted:',fail)

def negative_control():
    P=10007
    assert all(P%d for d in range(2,isqrt(P)+1))
    H,S,R=P-1,P//6,P//2
    cnt,m0,m1,_=check_count(P,H,S,R,0,0,0,0,P+2,1,0,1)
    assert cnt==0 and m0==m1
    assert (H*m0)**2>P*(2*P*S*R)**2
    print('Omitting the parity term fails on the control:',P,H,S,R,m0,m1,cnt)

def floor4(n):
    return isqrt(isqrt(n))

def params(P,sharp):
    if sharp:
        U3=P**3
        ceil36=floor4(36**4*U3-1)+1
        E=(2*P+ceil36+2)//3
        H=2*(floor4(3**4*U3)//4)
        S=P//3
        R=floor4(8995**4*U3)//1000
        J=V=floor4(P)
    else:
        E=(26*P+24)//25
        H=2*(4665*P//200000)
        S=5199*P//10000
        R=2798*P//10000
        J=V=33
    return E,H,S,R,J,V

def real(P,y,eps,low,sharp):
    N,m,b=2*P,8*P,8*P+1
    x=2*y
    Y=y**3
    a,rem=divmod(Y-3*eps,4*P)
    assert not rem
    B,s=divmod(x*x,m)
    c,rho=divmod(s-B-1 if low else B-s,4)
    sigma=s//4 if low else N-s//4
    sp=y*y
    E,H,S,R,J,V=params(P,sharp)
    assert all(abs(centre(r*sp,P))>=V for r in range(1,J+1))
    lo,hi=(-E,-1) if low else (2,E-5)
    lo+=H-1
    hi-=H-1
    den=8*P*P
    base=Y-(rho+1)*den+4*sigma*P
    def candidates():
        # Lift to the copies nearest the interval.
        for shift in range(-4,5):
            C=base//(4*den)+shift
            k0=(4*C*den-base)//(24*eps*P)
            for k in (lo,hi,k0,k0+1):
                if lo<=k<=hi:
                    d=base+24*eps*k*P-4*C*den
                    yield abs(d),k,C,d
    _,kc,C,d=min(candidates())
    dl=min(0,d-24*H*P)
    du=max(0,d+24*H*P)
    left=sigma+4-dl//(4*P)
    right=sigma+N-4-(du+4*P-1)//(4*P)
    zc=(left+right)//2
    assert left<=zc-R+1<=zc+R-1<=right
    pc=S+1
    assert pc+S-1<=E-3
    cnt,m0,m1,labels=check_count(P,H,S,R,pc,kc,zc,c,sp,Y,a,C)
    assert cnt>0 and m0>abs(m1)
    assert (H*(m0-abs(m1)))**2>P*(N*S*R)**2
    # Independent exact digit comparison. Modular powers handle negative k.
    step_inv=pow(sp,-1,N)
    hits=0
    for k in range(kc-H+1,kc+H):
        z=(Y*k*(k-1)+a*k+C)%N
        if z not in labels:
            continue
        p=pc+centre((z-c)*step_inv-pc,N)
        assert abs(p-pc)<S and 2<=p<=E-3
        pred=4*z+rho+int(z>=sigma)
        digit=b*((x**3*pow(b,k,m**3))%m**3)//m**3
        sd=b*(((-1 if low else 1)*x*x*pow(b,-p-1 if low else p-1,m*m))%(m*m))//(m*m)
        assert digit==sd==pred
        hits+=1
    assert hits
    return hits,a%2

def boundaries():
    checks=0
    edge=0
    for P in (13,43,71):
        N=2*P
        for rho in range(4):
            for sigma in (1,2,3,P,N-3,N-2,N-1):
                for z in range(N):
                    for v in (16*P,16*P+1,8*P**2-16*P-1,8*P**2-16*P):
                        d=v-((z-sigma)%N)*4*P
                        if abs(d)>=8*P**2:
                            continue
                        num=8*P**2*(4*z+rho+1)-4*sigma*P+d
                        assert 0<=num<64*P**3
                        assert (8*P+1)*num//(64*P**3)==4*z+rho+int(z>=sigma)
                        checks+=1
                        edge+=int(z<2 or z>N-3)
    print('Margin checks:',checks,'of which edge cases:',edge)

def digits(P):
    assert all(P%d for d in range(2,isqrt(P)+1))
    roots=[y for y in range(1,4*P,2) if (y**3-3)%(4*P)==0]
    assert len(roots)==3
    seen=set()
    counts=[]
    for eps in (-1,1):
        for y0 in roots:
            y=y0 if eps==1 else 4*P-y0
            for low in (False,True):
                for sharp in (False,True):
                    n,par=real(P,y,eps,low,sharp)
                    seen.add((eps,low,sharp,par))
                    counts.append(n)
    assert len(seen)==16
    print('P =',P,'rectangles:',len(counts),'all matches:',sum(counts),'minimum:',min(counts))

if __name__=='__main__':
    parity()
    random_checks()
    negative_control()
    boundaries()
    digits(400051)
