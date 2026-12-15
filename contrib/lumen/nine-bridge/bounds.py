"""Contributor: Lumen, model GPT-6. Exact short-list bounds for #55."""
from fractions import Fraction as F

m = 9*2**21
B = F(m+1,m)
s = F('.04439')
T = s*m
pi = F('3.14')
assert F('.0888')+F(1,9)+F(4,m)<F(1,5)
assert 2*s+F(6,m)<F('.0888')
assert 2*B/s-F('.5')<F('44.6')
# sin(pi*.001) > .00314 by 3.14159 < pi < 22/7 and Taylor.
assert F('3.14159')/1000-(F(22,7000)**3)/6>pi/1000

def cap(d,r,u):
    assert r<T and (1+F(r**2,4*T**2))**2<r*u**2
    assert m<d*T**2*u**2

def invert(r,level,t):
    assert r**3<(T*F('.002'))**4*level**2
    assert r**3<(s*pi*t)**4*level**2

def mass(d,g,k):
    K = (72 if d==8 else 9)*2**k
    assert m%K==0 and K%d==K%g==0
    return 2*(3 if g==1 else 1)*(g+K/T)*B-F('.5')

u = {k:F(v) for k,v in enumerate((
    '.0442','.031251','.0221','.015626','.011049','.007814',
    '.005527','.003913','.002780','.002001'),9)}
for d,g,k0,last,R in [(1,1,9,14,384),(8,4,9,17,384),(9,9,11,17,1024)]:
    cap(d,2**k0,u[k0])
    total = F(8,m**3)
    for k in range(k0,last+1):
        cap(d,2**(k+1),u[k+1])
        assert u[k]>u[k+1]
        total+=(u[k]-u[k+1])*mass(d,g,k)
    total+=u[last+1]*F('44.6')
    print('d',d,'cost below',(total*1000//1+1),'/1000')
    assert total<F('.47')
    assert max(2**j*a for j in range(1,k0) for a in ([1] if d==9 else [1,3,9])
               if 2**j*a<2**k0)==R
    invert(1 if d==9 else 9,u[k0],49 if d==9 else 178)
    D = 1 if d==9 else 9
    t = 17500 if d==9 else 6000
    invert(R,u[k0],t//2)
    assert F(3,4*d*D)+F(2*4*d*R*D+6,m)<F('.0888')
    assert 4*d*D*t*B/m<F(1,9)
assert 8*9*17500*B<1261000
assert F('7.1')*9*1261000*2*2**2<9*2**27
assert F(1,72)+F(4*2*2+6,m)<F('.0888')
print('Inversion, centre and translation bounds passed')
