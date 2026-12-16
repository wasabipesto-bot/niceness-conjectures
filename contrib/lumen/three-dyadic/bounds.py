"""Contributor: Lumen, model GPT-6. Exact short-list bounds for #57."""
from math import gcd, factorial
from fractions import Fraction as F

m = 3*2**23
B = F(m+1,m)
s = F('.04199')
T = s*m
pi = F('3.14')
assert F(1,12)+F(4,m)<F('.084')
assert 2*s+F(6,m)<F('.084')
assert 2*B/s-F('.5')<F('47.2')
# sin(pi*.001) > .00314 by 3.14159 < pi < 22/7 and Taylor.
assert F('3.14159')/1000-(F(22,7000)**3)/6>pi/1000

def cap(d,r,u):
    assert r<T and (1+F(r**2,4*T**2))**2<r*u**2
    assert m<d*T**2*u**2

def invert(r,level,t):
    assert r**3<(T*F('.002'))**4*level**2
    assert r**3<(s*pi*t)**4*level**2

def mass(d,g,k):
    K = (24 if d==8 else 3)*2**k
    assert m%K==0 and K%d==K%g==0
    return 2*(3 if g==1 else 1)*(g+K/T)*B-F('.5')

u = {k:F(v) for k,v in enumerate((
    '.0626','.0442','.031251','.0221','.015626','.011049',
    '.007813','.005526','.003911','.002773'),8)}
for d,g,k0,last,D,R,t in [(1,1,9,14,12,384,6300),(8,4,9,16,3,384,6300),
                           (3,3,8,16,2,128,2310)]:
    cap(d,2**k0,u[k0])
    total = F(8,m**3)
    for k in range(k0,last+1):
        cap(d,2**(k+1),u[k+1])
        assert u[k]>u[k+1]
        total+=(u[k]-u[k+1])*mass(d,g,k)
    total+=u[last+1]*F('47.2')
    print('d',d,'cost below',(total*1000//1+1),'/1000')
    assert total<F('.5')
    assert max(2**j*a for j in range(1,k0) for a in ([1] if d==3 else [1,3])
               if 2**j*a<2**k0)==R
    invert(1 if d==3 else 3,u[k0],31 if d==3 else 83)
    invert(R,u[k0],F(t,2))
    assert F(2 if d==3 else 3,4*d*D)+F(2*4*d*R*D+6,m)<F('.084')
    assert 4*d*D*t*B/m<F(1,3)
assert 16*3*4*2310*B<444000
assert F('7.1')*3*444000*2*2**2<3*2**25
assert F(1,24)+F(4*2*2+6,m)<F('.084')
assert 4*(F('1.5')+B/4)<F('7.1') and 6>5*B
print('Inversion, centre and translation bounds passed')

m = 3*2**58
P = 2**55
T = m*s
B = F(m+1,m)
rmax = 700000
gamma = F('.0012')
assert 2*B/s<F('47.7')
cap(1,rmax,gamma)
invert(rmax,gamma,5500000)
invert(3,F('.009'),200)
for d,D in [(1,12),(8,3),(3,2)]:
    q=4*d*rmax
    assert F('7.1')*d*11000000*q*D**2<m
    assert F(1,4*d*D)+F(4*q*D+6,m)<F('.084')
assert F(1,24)+F(3*47*9+6,m)<F('.084')
assert 9>4*B and 4*8*200*9*(47*9+B)<m
assert 47*F('.009')+F('47.7')*gamma+F(8,m**3)<F('.5')
assert 2*47*47*200<m and F(47*200,m)<F('.001')
assert 47*(F(27)/(T/47)**2+F(648)/T**2)+F(8,m**3)<F('.000001')
assert F('47.7')*gamma+F('.000001')<F('.06')
assert 1/(s*pi)<F('7.59')

def atan_inv(n,k):
    return sum(F((-1)**i,n**(2*i+1)*(2*i+1)) for i in range(k+1))
lo,hi = F('3.1415926'),F('3.1415927')
assert 16*atan_inv(5,7)-4*atan_inv(239,2)>lo
assert 16*atan_inv(5,8)-4*atan_inv(239,3)<hi
def sine(x,k):
    return sum((-1)**j*x**(2*j+1)/factorial(2*j+1) for j in range(k+1))
assert sine(lo/1000,1)>pi/1000
def weight(z):
    v = min(z%1,1-z%1)
    if z<=1:
        w = (1 if v==F(1,2) else sine(v*hi,6))/lo
    else:
        w = -sine(v*lo,7)/hi
    return min(1,(2-z+w)/2+F(2,m))

def table(d):
    K = 3 if d==3 else 3*d
    weights = [weight(F(j,K)) for j in range(2*K)]
    C = {1:F(1),3:F('.578')}
    assert all(r*c*c>=1 for r,c in C.items())
    result = []
    for q in range(1,2*K):
        if q%4==2 or (d==8 and q%2):
            continue
        active = []
        for j in range(1,2*K):
            e = gcd(K//d,j)
            r,N = K//d//e,j//e
            if N%q==0:
                active.append((weights[j]*C[r], F('7.59')*q*r/N))
        if not active:
            continue
        for t in range(1,201):
            if gcd(q,t)!=gcd(q,m) or (q&-q)!=(t&-t):
                continue
            if (d==3 and t%3) or (d!=3 and q%3 and not t%3):
                continue
            if sum(w*min(1,(z/t)**2) for w,z in active)<F('.44'):
                break
            result.append((q,t))
    return result

tables = {d:table(d) for d in (1,8,3)}
assert tables=={1:[(1,t) for t in (1,5,7,11,13,17,19,23,25,29)],
                8:[(4,4),(4,20),(4,28),(8,8),(16,16)],
                3:[(1,3),(1,9),(3,3)]}
print('Grid tables',tables)
h,S,R = map(F,('.0001','.04','.004'))
for d,rows in tables.items():
    g = {1:1,8:4,3:3}[d]
    for q,t in rows:
        ratio = F(t,q*(9 if d==3 else 1))
        if all(any(v**3==z for v in range(1,10)) for z in (ratio.numerator,ratio.denominator)):
            assert ratio==1
            continue
        assert ratio!=1
        span = F('.115' if d==3 else '.08')
        width = F('.116' if d==3 else '.084')
        lam = 1 if d==3 else 3
        ell = d*lam//g
        assert width-F(7,m)-2*q*lam*h/(g*ell)>span
        spacing = F(g*gcd(q,d//g),q)
        delta = max(0,(spacing-span*d*t/q)/2)+F(d*t,m)
        assert delta<F('.983' if d==3 else '.5')
        change = F('.00031' if d==3 else '.003')
        assert d*t*lam*h/(g*ell)<change
        assert delta+2*change<F('.9837')
assert 1-F('.9837')-F(8,P)>4*R
assert 2*S+F(6,P)<F('.084')
assert F('1.25')**2*256*h<1
assert (16**2*81+27*29**2)*3000**3<P
H0,S0,R0 = (x-1/F(P) for x in (h,S,R))
assert R0-1/(pi*3000*S0)**2-1/(pi**2*R0*S0*3000**2)>F('.003')
assert P*(H0*S0*F('.003'))**2>1
print('Count margins passed')
for n in (64,128):
    slopes = {sign*t*pow(q,-1,n)%n for q,t in tables[3] for sign in (1,-1)}
    assert slopes=={x%n for x in (1,-1,3,-3,9,-9)}
    roots = [a for a in range(n) if 9*a**3%n in slopes]
    pairs = [(a,c) for a in roots for c in roots if a!=c
             and 9*a*a*(3*c-2*a)%n in slopes and 9*c*c*(3*a-2*c)%n in slopes]
    print('Modulus, roots, unequal pairs',n,roots,pairs)
    assert (len(pairs)==4 if n==64 else not pairs)
