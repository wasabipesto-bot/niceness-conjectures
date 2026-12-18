"""Contributor: Lumen, model GPT-6. Rational checks for the 1/16 bound."""
from fractions import Fraction as F

m = 10**16
rho,nu = F('.0003'),F('.0006')
w,p,v = F('.209999'),F('.795'),F('.04')
bar = 1-4*(F(1,16)-2*rho-F(9,m))+F(8,m)+4*nu
assert w+v < F(1,4)-F(20,m)
assert p-v >= bar+F(8,m)
assert v<=min(w,p,1-p) and p+v<1 and 1-p+v<1
T = m*min(nu/4,rho/2)-1
assert T>=1 and m>4**4
# Both trapezoids (the second after complementation).
a,h = F('2.3'),F(12)
assert max(w,1-p)<a*a*v
assert F('3.6')**2<13 and F('3.61')**2>13
assert F('3.61')*a+4/(9*v*F('3.6'))<h
assert F('.00024')**4>F(4*8,m)
assert F('.000067')**2*T*T>m
mu=w*(1-p)-F('.00024')*2*a*h-F('.000067')*a*a
print('mu lower bound',mu)
assert mu>F('.029') and F('.5294')/mu<19
assert 19**3*8*16*(16**2+4*4**3)<m
# Further comparisons involving the largest stride.
N=10**8
H=2*361**2
assert N*N==m and H*380<N
assert 8*(N+4*H)+12<9*N
assert 4*(N-H)*(N-2*H)>N*N
assert 9*H*1000<24*N
assert 8*(N+3*H)+12+1<9*N
assert F(1,18)+F(2,N)<F(1,16)
assert F(24,1000)+F(9,N)+F(2,m)+F(4,9)*F(m+1,m)<F(1,2)
assert F(400,N)<F(1,100)
assert F(9*98,N)<F(1,10000)
assert F(1,16)+F(100,N)+F(1,m)<F(1,10)
print('All inequalities passed')
