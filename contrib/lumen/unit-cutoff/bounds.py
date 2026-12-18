"""Contributor: Lumen, model GPT-6. Certified upper bounds for the unit cutoff."""
from fractions import Fraction as F
from math import gcd, isqrt, factorial
from functools import lru_cache
M = 10**16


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

def error(Q,w,b,p,c,T,block=False,d=1):
    assert T >= 1 and Q<=80
    u,h = norm(w,b)
    v,k = norm(p,c)
    B0 = (w+u)*(1-p+v)
    B1 = h*(1-p+v)+(w+u)*k
    if block:
        assert Q==d==1
        # l = 0 axis, regular l != 0, two large divisors per block.
        L = 256
        a = p + 2/(lo*lo*c*L**2)
        z = sqrt_hi(p/lo) + 3/(lo*lo*c*L*isqrt(L))
        assert M>=215443**3
        return ((1-p)*h/10**8 + (w+u)*v*isqrt(L)/215443 +
                4*(h*a+(w+u)*z)/10**4 + 10**8*B0/T)
    return sqrt_hi(Q)*sqrt_hi(sqrt_hi(F(d,M)))*B1+10**8*B0/T

def show(name,l,r):
    print(name,'margin >=',l*10**6//1,'cost <=',ceil(r*10**6))
    assert l>r

a0 = F('.035')
eps = F(M,(M//20-3)*300)
lam = a0-hi**2*a0*eps**2/6-(1+hi**2*eps**2/4)/(3*a0*60**2)
w,h,p,c = map(F,('.083999','.016','.047001','.012'))
assert w+h<F('.1')-F(5,M) and p-c>a0+F(2,M)
show('unit L1',(w-p)*lam,error(1,w,h,p,c,F(M//20-3),True))

def row(label,qa,qb,u,U,w,b,p,c,rho,nu,kind='projection'):
    w,b,p,c,rho,nu = map(F,(w,b,p,c,rho,nu))
    t = max(F(0),1-(F('.1')-2*rho-F(9,M))*u)/(2*qa)+F(U,2*M)+nu
    assert w+b < F('.1')-F(5,M)
    assert p-c >= t+F(2,M), (label,float(t),float(p-c))
    T = M*min(rho/qb,nu/U)-1
    err = error(qb,w,b,p,c,T)
    if kind=='projection':
        show(label,w-p,err)
    elif kind=='slope':
        show(label,w-p*(w+b+F(1,4)),err)
    else:
        show(label,w*(1-p),err)
        return w*(1-p)-err

row('large Q',16,60,1,300,'.075','.024','.052','.019','.003','.004')
row('medium Q',8,15,1,300,'.090','.0099','.070','.009','.001','.003')
row('large U',1,7,10,300,'.079','.020','.048','.020','.001','.003')
row('diagonal 4',4,4,4,4,'.094','.0059','.082','.0054','.0005','.0008')
row('diagonal 5..7',5,7,5,7,'.089','.010','.066','.011','.001','.002')
mu=row('line',1,7,1,9,'.088','.011','.5','.04','.0005','.002','line')
assert mu>F('.03') and F('.5294')<18*mu
assert 18**3*7**3*9*(9**2+7**2)<M
row('slope four',1,1,8,8,'.0899','.01','.117','.01','.0005','.002','slope')

# Diagonal cases. Use (L3) twice, first to bound r, then with gcd.
def coef(a,h,j):
    s,t = a.as_integer_ratio()
    u,v = h.as_integer_ratio()
    return F(sine(j*s,t)*sine(j*u,v),scale**2)/(lo**2*h*j*j)

for q,P,C in [(1,'.493','.04'),(2,'.213','.01'),(3,'.13','.01')]:
    W,H = '.093999','.006'
    mu = row('line '+str(q),q,q,q,q,W,H,P,C,'.0005','.002','line')
    w,h,p,c = map(F,(W,H,P,C))
    vals = [0]+[ceil(scale*2*coef(w,h,j)*coef(p,c,j)) for j in range(1,N+1)]
    top = F(sum(roots[j]*vals[j] for j in range(1,N+1)),scale**2)
    top += 4/(lo**2*isqrt(N))
    cap = (top/mu)**2//1
    assert 1<=cap<100
    survivors = []
    for R in range(1,cap+1):
        weighted = F(sum(roots[gcd(j,R)]*vals[j] for j in range(1,N+1)),scale**2)
        rhs = weighted/(sqrt_hi(F(R))-F(1,scale)) + 2/(lo**2*N)
        u,H1 = norm(w,h)
        v,K1 = norm(p,c)
        T = M*F(".0005")/q-1
        e = (q*sqrt_hi(R)*(H1*(1-p+v)+(w+u)*K1)/10**8 +
             10**8*(w+u)*(1-p+v)/T)
        if rhs+e >= w*(1-p):
            survivors.append(R)
    print('q,cap,survivors',q,cap,survivors)
    assert survivors == {1:[1,2,3,4],2:[1,2],3:[1]}[q]

# Transfer #68. Same parameters, new threshold and norm bounds.
alpha,beta = F('.115'),F('.085')
assert alpha+beta==F('.2') and F(1,16)+F(4,M)<beta
assert F(1,16)+F(100,isqrt(M))<F('.1')
assert 10**16>7*2**50
L=F('.0424')
assert 2*L+F(7,M)<beta
T=F('.00001')
assert T*M>2 and 80*T+F(81,M)<F('.001') and 80**2*7<M

def test(label,g,length,q,limit,w,h,p,r,first=False):
    w,h,p,r = map(F,(w,h,p,r))
    assert w+h < g*(length-F(5,M))
    assert p-r >= limit + F(2*g,M)
    cost = error(q,w,h,p,r,M*L if first else M*T-1,d=7)
    show('seven '+label,(w-p)*(lam if first else 1),cost)
eps = 1/(400*L)
a0 = F('.026')
lam = a0*(1-10*eps**2/6)-(1+10*eps**2/4)/(3*a0*80**2)
test('extraction',7,beta,1,7*a0,'.45','.14','.25','.065',True)

def limit(length,q,u,U,trim=F('.001')):
    assert q*T+F(q+1,M)<trim
    return 7*(max(0,1-(length-2*trim-F(9,M))*u)/(2*q)+F(U,2*M)+T*U)
test('long',7,alpha,1,limit(alpha,1,7,7,F('.0001')),'.78','.024','.736','.024')
test('short Q=3',7,beta,3,limit(beta,3,7,7),'.56','.03','.52','.026')
test('short Q>=4',7,beta,80,limit(beta,4,7,7),'.50','.09','.43','.05')
test('short U>=14',7,beta,80,limit(beta,1,14,400),'.50','.09','.43','.05')
assert 49*(F('.1')-F('.002')-F(24,M)) > 4
for g in (1,4):
    test('cross g='+str(g),g,beta,8,392*(T+F(1,M)),'.06','.024','.03','.02')
assert 245*(beta-F('.002')-F(9,M))>7
test('interior',7,beta,1,245*(T+F(1,M)),'.50','.09','.43','.05')
