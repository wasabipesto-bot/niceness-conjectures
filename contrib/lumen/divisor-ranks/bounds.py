"""Contributor: Lumen, model GPT-6. Certified upper bounds for the divisor ranks."""
from fractions import Fraction as F
from math import gcd, isqrt, factorial
from functools import lru_cache
M = 9*10**12


# Partial trapezoid sums with upward rounding. No floating point decisions.
scale = 10**12
N = 4096
def ceil(x):
    return -((-x)//1)
def sqrt_hi(x):
    return F(1+isqrt((x*scale**2)//1),scale)
def ataninv(n,k):
    return sum(F((-1)**i,n**(2*i+1)*(2*i+1)) for i in range(k+1))
lo,hi = F('3.14159265358'),F('3.14159265360')
assert 16*ataninv(5,9)-4*ataninv(239,2)>lo
assert 16*ataninv(5,10)-4*ataninv(239,3)<hi

# Tabulate a rigorous upper bound for |sin(pi*x)| at 1/10000 mesh.
# Else round x (reduced to [0,1/2]) upwards to that mesh point.
def sin_hi(j):
    if j==5000:
        return scale
    x = hi*j/10000
    assert x<lo/2
    return min(scale,ceil(scale*sum((-1)**k*x**(2*k+1)/factorial(2*k+1) for k in range(9))))
sins = [sin_hi(j) for j in range(5001)]
def sine(num,den):
    r = num%den
    return sins[(min(r,den-r)*10000+den-1)//den]
roots = [1+isqrt(j*scale*scale) for j in range(N+1)]
@lru_cache(None)
def norm(a,b):
    assert 0<b<=a and a+b<1
    u,v = a.as_integer_ratio()
    w,z = b.as_integer_ratio()
    A,B = (1/(lo**2*b*scale)).as_integer_ratio()
    s0 = sh = 0
    for j in range(1,N+1):
        val = 2*sine(j*u,v)*sine(j*w,z)*A
        den = B*j*j
        val = (val+den-1)//den
        s0 += val
        sh += val*roots[j]
    return (F(s0,scale)+2/(lo**2*b*N),
            F(sh,scale**2)+4/(lo**2*b*isqrt(N)))

def root_hi(x, k):
    a,b = 0,scale
    assert 0 <= x <= 1
    while a+1<b:
        j=(a+b)//2
        if j**k*x.denominator>=x.numerator*scale**k:
            b=j
        else:
            a=j
    return F(b,scale)

@lru_cache(None)
def coef(a,h):
    s,t = a.as_integer_ratio()
    u,v = h.as_integer_ratio()
    A,B = (1/(lo**2*h*scale)).as_integer_ratio()
    return [0]+[ceil(F(sine(j*s,t)*sine(j*u,v)*A,B*j*j)) for j in range(1,N+1)]

def rad(i,j):
    return isqrt(isqrt((i*i+j*j)*scale**4))+1

radtab = [None]+[[0]+[rad(i,j) for i in range(1,26)] for j in range(1,N+1)]

@lru_cache(None)
def center(p,c):
    y=coef(p,c)
    # For |l| >= 25, (l^2+n^2)^(1/4)/(pi*|l|) decreases.
    yy=y[:25]+[ceil(scale/(25*lo))]
    return [0]+[max(r*b for r,b in zip(radtab[j],yy)) for j in range(1,N+1)]

def cost(d,Q,w,h,p,c,f,dmin=1,L=80,three_only=False):
    assert f*M>2 and M>Q**2*max(d,9**4) and dmin<=d
    assert L%2==0 and L>=50 and M==isqrt(M)**2
    u,H=norm(w,h)
    v,K=norm(p,c)
    x,y=coef(w,h),coef(p,c)
    B0=(w+u)*(1-p+v)
    a=F(d*Q*Q,M)
    A=root_hi(a,4)
    V=root_hi(a**2*L**3/4,6)
    U=min(V,root_hi(a**3*L**6/27,8))
    if three_only:
        U=V
    ax=A*A*(H*(1-p)+K*w)
    size=sqrt_hi(F(M,dmin))*B0/(M*f-1)
    # Two leading ranks in the central block.
    k=L//2
    z=center(p,c)
    cent=F(2*sum(x[j]*z[j] for j in range(1,N+1)),scale**3)
    cent+=4/(lo**2*h*isqrt(N))*min(p,1-p)*(1+F(k*k,N*N))
    # One copy of each positive block after the central block.
    J=(N-k)//L
    outer=weighted=0
    for i in range(k,k+J*L,L):
        outer+=max(y[i+1:i+L+1])
        weighted+=max(y[l]*roots[l] for l in range(i+1,i+L+1))
    t=k+J*L
    # First term plus integral at spacing L.
    outer=F(outer,scale)+(1+F(t,L))/(lo**2*c*t**2)
    weighted=F(weighted,scale**2)+(1+F(2*t,L))/(lo**2*c*t*isqrt(t))
    lead=2*A*(cent+2*(outer*H+weighted*u))
    # Rank three costs at most V per mode. All later ranks cost U.
    rest=U*u*v+(V-U)*u*(F(max(y[1:k+1]),scale)+2*outer)
    return ax+size+lead+rest

def show(name,l,r):
    print(name,l*10**6//1,ceil(r*10**6), 'FAIL' if l<=r else '')
    assert l>r

def extract(g,d):
    a0=F('.035')
    eps=F(M,(M//20-3)*300)
    lam=a0-hi**2*a0*eps**2/6-(1+hi**2*eps**2/4)/(3*a0*60**2)
    w,h,p,c=[g*F(x) for x in ('.084999','.015','.044001','.009')]
    assert w+h<g*(F('.1')-F(5,M)) and p-c>g*(a0+F(2,M))
    if g == 1:
        # Failed versions. Retain rank three for the entire tail, or
        # use the parameters and norm bound of joint-cutoff unchanged.
        r3=cost(1,1,w,h,p,c,F(1,20)-F(2,M),three_only=True)
        wo,ho,po,co=map(F,('.083999','.016','.047001','.012'))
        u,H=norm(wo,ho)
        v,K=norm(po,co)
        A=root_hi(F(1,M),4)
        a=2*po+4*6/(lo**2*co*100**2)
        z=2*sqrt_hi(po/lo)+4*F('5.66')/(lo**2*co*1000)
        r0=min(A*(H*(1-po+v)+(wo+u)*K),
               A*A*(H*(1-po)+K*wo)+10*root_hi(F(1,M),3)*u*v+A*(a*H+z*u))
        r0+=isqrt(M)*(wo+u)*(1-po+v)/(M//20-3)
        print("Old comparison, then three ranks only, lower and upper in ppm",
              (wo-po)*lam*10**6//1, ceil(r0*10**6),
              (w-p)*lam*10**6//1, ceil(r3*10**6))
        assert r0>(wo-po)*lam and r3>(w-p)*lam
    show('L1 g='+str(g),(w-p)*lam,cost(d,1,w,h,p,c,F(1,20)-F(2,M)))

G={1:1,3:3,4:8,7:7,8:8,9:27}
for g,d in G.items():
    extract(g,d)

def row(label,qa,qb,u,U,w,b,p,c,rho,nu,kind='projection',g=1,d=1,alpha=F('.1')):
    w,b,p,c,rho,nu = map(F,(w,b,p,c,rho,nu))
    t = g*(max(F(0),1-(alpha-2*rho-F(9,M))*u)/(2*qa)+F(U,2*M)+nu)
    assert w+b < g*(alpha-F(5,M))
    assert p-c >= t+F(2*g,M), (label,float(t),float(p-c))
    f=min(rho/qb,nu/U)
    err=cost(d,qb,w,b,p,c,f)
    if kind=='projection':
        show(label,w-p,err)
    elif kind=='slope':
        show(label,w-p*(w+b+F(1,4)),err)
    else:
        show(label,w*(1-p),err)
        return w*(1-p)-err


row('large Q',24,60,1,13,'.078','.021','.044','.015','.012','.006')
row('medium Q',13,23,1,13,'.081','.018','.057','.014','.006','.006')
row('small Q',8,12,1,13,'.088','.011','.071','.009','.006','.004')
row('large U',1,60,14,300,'.080','.019','.035','.020','.008','.014')
row('diagonal 4',4,4,4,4,'.095999','.004','.082801','.003','.0024','.0024')
row('diagonal 5..7',5,7,5,7,'.089','.010','.069','.011','.003','.004')
mu=row('line',1,7,1,13,'.088','.011','.5','.04','.002','.007','line')
assert F('.5294') < 18*mu
assert 18**3*7**3*13*(13**2+7**2)<M
row('slope four',1,1,8,8,'.0899','.01','.117','.01','.0005','.002','slope')

# Diagonal cases. Use (L3) twice, first to bound r, then with gcd.
def term(a,h,j):
    s,t = a.as_integer_ratio()
    u,v = h.as_integer_ratio()
    return F(sine(j*s,t)*sine(j*u,v),scale**2)/(lo**2*h*j*j)

for q,P,C in [(1,'.493','.04'),(2,'.213','.01'),(3,'.13','.01')]:
    W,H = '.093999','.006'
    mu = row('line '+str(q),q,q,q,q,W,H,P,C,'.0014','.0015','line')
    w,h,p,c = map(F,(W,H,P,C))
    vals = [0]+[ceil(scale*2*term(w,h,j)*term(p,c,j)) for j in range(1,N+1)]
    top = F(sum(roots[j]*vals[j] for j in range(1,N+1)),scale**2)
    top += 4/(lo**2*isqrt(N))
    cap = (top/mu)**2//1
    assert 1<=cap<100
    survivors = []
    excluded = []
    for R in range(1,cap+1):
        weighted = F(sum(roots[gcd(j,R)]*vals[j] for j in range(1,N+1)),scale**2)
        rhs = weighted/(sqrt_hi(F(R))-F(1,scale)) + 2/(lo**2*N)
        u,H1 = norm(w,h)
        v,K1 = norm(p,c)
        T = M*F(".0014")/q-1
        e = (q*sqrt_hi(R)*(H1*(1-p+v)+(w+u)*K1)/(3*10**6) +
             (3*10**6)*(w+u)*(1-p+v)/T)
        if rhs+e >= w*(1-p):
            survivors.append(R)
        else:
            excluded.append((w*(1-p)/(rhs+e),R))
    ratio,rmin=min(excluded)
    print("weakest exclusion, r, ratio (ppm) >=",rmin,ratio*10**6//1)
    print('q,cap,survivors',q,cap,survivors)
    assert survivors=={1:[1,2,3,4],2:[1,2],3:[1]}[q]

# Nonunits after Proposition V.
def rescale(label,g,qa,qb,u,U,w,b,p,c,rho,nu):
    return row(label+' g='+str(g),qa,qb,u,U,*(g*F(a) for a in (w,b,p,c)),rho,nu,
               g=g,d=G[g])

def cube(v):
    return any(t**3==v for t in range(1,10))

for g,step in [(3,3),(4,2),(7,7),(8,8),(9,3)]:
    rescale('Q8+',g,8,60,1,13,'.086','.013','.073','.010','.012','.004')
    rescale('U14+',g,1,60,14,300,'.080','.019','.035','.020','.006','.014')
    todo=[]
    for q in range(1,8):
        for u in range(step,14,step):
            if (g,q,u) in {(3,1,3),(4,1,2),(4,1,4),(4,2,4),(7,1,7),(8,1,8),
                             (9,1,3),(9,1,6),(9,2,3),(9,2,6),(9,3,3)}:
                continue
            if (g==3 and u>=9) or (g==4 and u>=6 and q>=3) or (g==9 and u>=9 and q>=3):
                continue
            a=F(u*u,g*q*q)
            assert not (cube(a.numerator) and cube(a.denominator))
            todo.append((q,u))
    if g==3:
        row('g3 projection',1,7,9,13,'.26','.039','.215','.03','.001','.002',g=g,d=G[g])
    if g==4:
        row('g4 projection',3,7,6,13,'.35','.049','.32','.03','.001','.002',g=g,d=G[g])
    if g==9:
        row('g9 projection',3,7,9,13,'.70','.10','.4','.10','.001','.002',g=g,d=G[g])
    for q,u in todo:
        limit = g*(max(F(0),1-(F('.099')-F(9,M))*u)/(2*q)+F(u,2*M)+F('.001'))
        assert limit < F('.85'),(g,q,u,limit)
    if todo:
        w=F('.085')*g
        h=F('.014')*g
        p,c=F('.89'),F('.035')
        f=min(F('.0005')/7,F('.001')/13)
        err=cost(G[g],7,w,h,p,c,f)
        show('noncube '+str(g),w*(1-p),err)
        mu=w*(1-p)-err
        assert w+h<g*(F('.1')-F(5,M)) and p-c>F('.85')+F(2*g,M)
        J=ceil(F('.5294')/mu)
        assert J**3*7**3*13*g*((13*g)**2+7**2*g**3)<M
        print('noncube count, bound',len(todo),J)

# g=4 at the original .1 bar. Use (L3) to bound the sweep parameter.
den=row('four',2,2,4,4,'.35','.049','.655','.03','.002','.002','line',4,8)
print('R cap',int((F('.5294')/den)**2))

assert F('.5294')<5*den and (F('.5294')/den)**2<23
assert 5**3*2**3*16*(16**2+2**2*4**3)<M
N0=isqrt(M)
assert 2*22**2*380 < N0 and 9*2*22**2 < F('.024')*N0
assert 9*2*7**2 < F('.0003')*N0 and 400 < F('.01')*N0
assert 9*7000*10560**2<M
assert M>9*44184955

# Transfer #68. T is the fraction before flooring, varied by row.
alpha,beta = F('.115'),F('.085')
assert alpha+beta==F('.2') and F(1,16)+F(4,M)<beta
assert F(1,16)+F(100,isqrt(M))<F('.1')
assert M>7*2**40
L=F('.0424')
assert 2*L+F(7,M)<beta
T=F('.00001')
assert T*M>2 and 80*T+F(81,M)<F('.001') and 80**2*7<M

def test(label,g,length,q,limit,w,h,p,r,first=False):
    w,h,p,r = map(F,(w,h,p,r))
    assert w+h < g*(length-F(5,M))
    assert p-r >= limit + F(2*g,M)
    price = cost(7,q,w,h,p,r,L if first else T,dmin=7)
    show('seven '+label,(w-p)*(lam if first else 1),price)
eps = 1/(400*L)
a0 = F('.026')
lam = a0*(1-10*eps**2/6)-(1+10*eps**2/4)/(3*a0*80**2)
test('extraction',7,beta,1,7*a0,'.45','.14','.25','.065',True)

def limit(length,q,u,U,trim=F('.001')):
    assert q*T+F(q+1,M)<trim
    return 7*(max(0,1-(length-2*trim-F(9,M))*u)/(2*q)+F(U,2*M)+T*U)
T=F(".00004")
test('long',7,alpha,1,limit(alpha,1,7,7,F('.0001')),'.78','.024','.736','.024')
test('short Q=3',7,beta,3,limit(beta,3,7,7),'.56','.03','.52','.026')
T=F(".00001")
test('short Q>=4',7,beta,80,limit(beta,4,7,7),'.50','.09','.43','.05')
test('short U>=14',7,beta,80,limit(beta,1,14,400),'.50','.09','.43','.05')
assert 49*(F('.1')-F('.002')-F(23,M)) > 4
T=F(".00002")
assert 8*T+F(9,M)<F(".001")
for g in (1,4):
    test('cross g='+str(g),g,beta,8,392*(T+F(1,M)),'.06','.024','.03','.02')
assert 245*(beta-F('.002')-F(7,M))>7
test('interior',7,beta,1,245*(T+F(1,M)),'.50','.09','.43','.05')
