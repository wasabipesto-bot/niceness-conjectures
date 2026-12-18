"""Contributor: Lumen, model GPT-6. Certified upper bounds for the mixed rows."""
from fractions import Fraction as F
from math import gcd, isqrt, factorial
from functools import lru_cache

m = 10**16
alpha = F('.0888')
iota = F('.088799')
assert iota < alpha-F(5,m)
assert alpha+F(1,9)+F(4,m)<F(1,5)
assert F(1,12)+F(4,m)<alpha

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

def test(g,Q,w,p,b,c,margin,T):
    assert all(isinstance(x,F) for x in (w,p,b,c,margin,T))
    d = {1:1,4:8,8:8,9:27}[g]
    assert m>=Q*Q*max(d,F(g**4,d))
    assert T>=1
    u,h = norm(w,b)
    v,k = norm(p,c)
    B0 = (w+u)*(1-p+v)-w*(1-p)
    B1 = h*(1-p+v)+(w+u)*k
    error = sqrt_hi(Q)*sqrt_hi(sqrt_hi(F(d,m)))*B1+sqrt_hi(m)*B0/T
    print('g',g,'Qmax',Q,'margin >=',margin*10**6//1,'error <=',ceil(error*10**6))
    assert margin>error

# Unit subgroup.
s = F('.04439')
T = m*s
assert 2*s+F(6,m)<alpha
assert 2*F(m+1,m)/s<F('45.1')
gamma = F('.128')
for r,u in [(2**20,F('.001')),(62,gamma)]:
    assert r<T and (1+F(r**2,4*T*T))**2<r*u*u and m<T*T*u*u
assert 4*(1+2**20*3**12/T)*F(m+1,m)-F('.5')<F('3.51')
assert F('3.51')*gamma+F('.001')*F('45.1')+F(8,m**3)<F('.5')
assert 62**3<(T*F('.002'))**4*gamma**2
assert lo/1000-(hi/1000)**3/6>F('.00314')
assert 62**3<(s*F('3.14')*450)**4*gamma**2
print('Unit extraction passed')

Q1 = 80
kap = 400
a0,b,c = map(F,('.026','.012','.009'))
eps = 1/(s*kap)
lb = a0-hi**2*a0*eps**2/6-(1+hi**2*eps**2/4)/(3*a0*Q1**2)
for g in (4,8,9):
    w,p = (iota-b)*g,(a0+c+F(2,m))*g
    test(g,1,w,p,b*g,c*g,(w-p)*lb,T)

def pass2(g,qa,qb,ua,ub,rho,x,y,z):
    rho,x,y,z = map(F,(rho,x,y,z))
    a = alpha-2*rho-F(9,m)
    v = max(F(0),1-a*ua)/(2*qa)+F(ub,2*m)
    room = iota-v
    b,c,nu = x*room,y*room,z*room
    w,p = (iota-b)*g,(v+nu+c+F(2,m))*g
    test(g,qb,w,p,b*g,c*g,w-p,m*min(nu/ub,rho/qb)-1)

pass2(1,80,248,1,900,'.006','.25','.18','.06')
pass2(1,40,79,1,900,'.003','.22','.19','.08')
pass2(1,16,39,1,900,'.002','.20','.18','.10')
for g in (1,4,8,9):
    if g>1:
        pass2(g,16,80,1,400,'.0005','.23','.23','.09')
    for qa,ua in [(1,12),(12,1),(6,6) if g==1 else (6,3)]:
        pass2(g,qa,15,ua,900 if ua==12 and g==1 else 400 if ua==12 else 11,
              '.0005','.23','.23','.09')
for g in (4,9):
    pass2(g,3,5,6,11,'.0005','.23','.23','.09')

# The residual table in Local.lean.
rows = []
for g in (1,4,8,9):
    for q in range(1,16):
        for t in range(1,12):
            if q>=12 or (q>=6 and t>=(6 if g==1 else 3)):
                continue
            if g in (4,9) and 3<=q<=5 and t>=6:
                continue
            if g==1 and (q%3 and q%4 or gcd(q,216)!=gcd(t,216)):
                continue
            if g==4 and (q%3 and q%2 or gcd(2*q,216)!=gcd(t,216)):
                continue
            if g==8 and t%24:
                continue
            if g==9 and (gcd(3*q,216)!=gcd(t,216) or (3*q-t)%27 and (3*q+t)%27):
                continue
            rows.append((g,q,t))
assert rows==[(1,3,3),(1,4,4),(4,2,4),(9,1,3),(9,2,6)]
print('Residual table',rows)
assert 6*27*900*1280*27**2<m
assert F(1,12)+F(4*1280*27+6,m)<alpha
assert 32*8*12**2*1000 < isqrt(m)
assert F(1,16)+F(4,isqrt(m))<alpha
print('All bounds passed')
