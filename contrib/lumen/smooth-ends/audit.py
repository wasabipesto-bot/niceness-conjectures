"""Exact endpoint checks at e = 30. All decimal arithmetic is rational."""
from fractions import Fraction as F
from math import factorial, gcd

m = 2**30
P = m//8
B = F(m+1,m)
a = F('.04999')
T = a*m
pi = F('3.14')
eps = F(8,m**3)

def atan_inv(n,k):
    return sum(F((-1)**i,n**(2*i+1)*(2*i+1)) for i in range(k+1))

lo, hi = F('3.1415926'), F('3.1415927')
assert 16*atan_inv(5,7)-4*atan_inv(239,2)>lo
assert 16*atan_inv(5,8)-4*atan_inv(239,3)<hi
def sine(x,k):
    return sum((-1)**j*x**(2*j+1)/factorial(2*j+1) for j in range(k+1))

assert sine(lo/1000,1)>pi/1000
assert (F(m,10)-6)/2>=T
assert 2*B/a<F('40.1')
assert 6>5*B
assert 256**3 < (F('.002')*T)**4*F('.01')**2
assert 256**3 < (4200*a*pi)**4*F('.01')**2
assert 768*256*4200<m
assert 4*4096+F(m,16)<F(m,10)-6
for g,d,c in ((1,1,3),(4,8,1)):
    assert 2*c*(g+F(d*2**19,T))*B-F('.5')<F('7.66')
def coeff(r,k):
    assert r<T and (1+F(r*r,4*T*T))**2<r*k*k and F(m,T*T)<k*k
coeff(512,F('.0442'))
coeff(2**20,F('.001'))
assert F('7.66')*F('.0442')+F('40.1')*F('.001')+eps<F('.38')
assert F('.38')+15*F('.007')<F('.5')
assert (2*T/1000)**2*F('.007')>1 and (77*a*pi)**2*F('.007')>1
assert (F(1,8)-F(15*77,m))/15>F('.008')
assert 1/(T*2*F('.008'))**2<F(1,10**10)
assert F(15*77,m)<F('.001') and 1/(pi*a)<F('6.4')
assert sum(F(1,i*i) for i in range(1,16))<F('1.65')
assert F('.38')+F('1.65')*(F('6.4')/24)**2+F('.000001')<F('.5')
assert F(16*2**17*23,m)<F(1,16)
assert (2**17)**3 < (F('.002')*(T/120)**2)**2
coeff(2**18,F('.002'))
assert F('.002')*F('40.1')+eps<F('.081')
weights = [F(i,1000) for i in (0,999,988,960,910,835,738,624,501,377,263,166,91,41,13,2)]
for j in range(1,16):
    z = F(min(j%8,8-j%8),8)
    s = sine(z*hi,6)/lo if j<=8 else -sine(z*lo,7)/hi
    assert (2-F(j,8)+s)/2+F(2,m+1)<weights[j]
costs = [weights[8]*F('.8')**2,weights[12],
         sum(weights[4*i]*(F('1.6')/(3*i))**2 for i in (1,2,3)),
         weights[11],F('1.65')*(F('6.4')/13)**2]
assert F('.081')+max(costs)+F('.000001')<F('.5')
assert 180**3+35**3*7**2<m
assert F(2,32768)+F(5,m)<F('.01')
u = F('.9999')
assert B*u<1 and 2/(pi*(4*u**2-F(1,60**2)))<F('.16')
assert 2/(pi*(4-F(1,35**2)))<F('.16')
assert 4/lo+hi*121*F('60.5')/m+F('.32')*(F(1,60**2)+F(1,60))<F('1.282')
loss = F('1.282')*(F('6.4')/180)**2+F('.32')*(F(1,35**2)+F(1,35))
assert 2/hi-loss>F('.62') and 2/(3*lo)+loss+2*hi/m<F('.23')
assert 1/a<F('20.01')
assert F('.002')*F('1.282')*F('20.01')+weights[8]*F('.23')+eps<F('.31')
print('Two passes and sine estimates passed')

assert 11585**2<P
assert F(6,P)+F(4,11585)<F('.003')
assert F(32,11585)+F(59,P)<F('.04')
assert 16*F(99,100)**2>2 and F(4,11585)+F(9,P)<F('.8')
for low in (False,True):
    for sign in (-1,1):
        for r in ((54,59) if low==(sign==-1) else (10,14)):
            z = (F(3 if low else 1,4)+F(r,200))%1
            x,y = (19,400) if sign==-1 else (519,900)
            assert F(x,1000)+F(4,P)<z<F(y,1000)-F(4,P)
for q in range(1,10,2):
    for t in range(1,12,2):
        if gcd(q,t)!=1 or q==t==1:
            continue
        assert F('.8')*P-7-2*q*F('.009')*P>q
        D = F('.009')*t
        centre = max(0,(4-F('.8')*t)/(2*q)+D+F(7*t,2*q*P))+F(t,P)
        assert max(2*D,centre+D)<F('.856')
assert F('.144')*2*P-8>4*F('.065')*P
assert 4*F('.19')*P+1<F('.8')*P-3
assert (9**2+11**2)*85**3<P and F(85,P)<F('.001')
s,r = F('.18999'),F('.06499')
assert F(1,P)<F('.00001')
assert r-(1/(pi*85*s))**2-1/(pi**2*r*s*85**2)>F('.063')
assert F('.00899')*s*F('.063')*11585>1
print('Sweep, arc and count estimates passed')
