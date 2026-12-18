"""Contributor: Lumen, model GPT-6. Exact short-list bounds for #81."""
from fractions import Fraction as F

m = 7*2**22
B = F(m+1,m)
s = F('.04499')
T = s*m
pi = F('3.14')
assert 2*s+F(6,m)<F('.09')
assert 2*B/s-F('.5')<F('44')
# sin(pi*.001) > .00314 by 3.14159 < pi < 22/7 and Taylor.
assert F('3.14159')/1000-(F(22,7000)**3)/6>pi/1000

def cap(d,r,u):
    assert r<T and (1+F(r**2,4*T**2))**2<r*u**2
    assert m<d*T**2*u**2

def invert(r,level,t):
    assert r**3<(T*F('.002'))**4*level**2
    assert r**3<(s*pi*t)**4*level**2

def mass(d,g,k):
    K = (56 if d==8 else 7)*2**k
    assert m%K==0 and K%d==K%g==0
    return 2*(3 if g==1 else 1)*(g+K/T)*B-F('.5')

u = {k:F(v) for k,v in enumerate((
    '.0442','.031251','.0221','.015626','.011049','.007814',
    '.005527','.003913','.002780','.002001'),9)}
for d,g,k0,last,R in [(1,1,9,14,448),(8,4,9,17,448),(7,7,10,17,512)]:
    cap(d,2**k0,u[k0])
    total = F(8,m**3)
    for k in range(k0,last+1):
        cap(d,2**(k+1),u[k+1])
        assert u[k]>u[k+1]
        total+=(u[k]-u[k+1])*mass(d,g,k)
    total+=u[last+1]*F('44')
    print('d',d,'cost below',(total*1000//1+1),'/1000')
    assert total<F('.49')
    seven = d==7
    assert max(2**j*a for j in range(1,k0) for a in ([1] if seven else [1,7])
               if 2**j*a<2**k0)==R
    invert(1 if seven else 7,u[k0],46 if seven else 164)
    D = {1:14,8:7,7:1}[d]
    t = 9700 if seven else 7400
    invert(R,u[k0],t//2)
    assert F(2 if seven else 3,4*d*D)+F(2*4*d*R*D+6,m)<F('.09')
    assert 4*d*D*t*B/m<F(1,7)
assert 16*7*9700*B<1086500
assert 7*1086500*(12+F(4,4*m))<=4*m
assert F(1,28)+F(12+6,m)<F('.09')
assert (7<<21)<=16000000<(7<<22)<(7<<43)<10**14<=(7<<44)
print('Inversion, centre and translation bounds passed')
