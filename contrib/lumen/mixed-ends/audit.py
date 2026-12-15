"""Exact scalar inequalities and local tests for m = 4*3^j."""
from fractions import Fraction as F
from math import gcd, factorial

m = 4*3**29
B = F(m+1,m)
a = F('.04439')
T = m*a
pi = F('3.14')
gamma = F('.0012')
maxq = 4*700000*27
maxt = 11000000
assert F('.0888')+F(1,9)+F(4,m)<F(1,5)
assert F('.0888')-F(6,m)>=2*a and 2*B/a<F('45.1')
assert F(1,36)+F(1,36)+F(2*36*maxq+6,m)<F('.07')
assert F(9,108)+F(2*4*maxq+6,m)<F('.0888')
assert F(1,27)+F(4*36*430+6,m)<F('.07')
assert 2*108*maxt*B<m
assert 4*(F('1.5')+B/4)<F('7.1') and 5*B<6
for d,D,q,K in ((1,36,1,2592),(4,9,1,648),(27,4,2,216)):
    assert F('7.1')*d*D**2*q*q*K*B*maxt < m

assert 700000<T and (1+F(700000**2,4*T*T))**2<700000*gamma**2
assert m<gamma**2*T*T
assert 700000**3 < (T*F('.002'))**4*gamma**2
assert 700000**3 < (maxt*a*pi/2)**4*gamma**2
assert 4**3 < (1200*a*pi/2)**4*gamma**2
assert 215*1500*4*430<m and F(215*1500,m)<F('.001')
assert F(215*8,1)/(T/(2*430))**2 < F('.000001')
assert 215*3*16/(F(".03499")*m)**2<F('.000001')
assert gamma*F('45.1')+F(8,m**3)+F('.000002')<F('.055')
assert 1/(a*pi)<F('7.18')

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
    s = sine(v*hi,6)/lo if z<=1 else -sine(v*lo,7)/hi
    return min(1,(2-z+s)/2+F(2,m))

w3,w6 = weight(F(3,4)),weight(F(6,4))
assert w3<F('.738') and w6<F('.091')
assert 2*F('.708')**2>1
assert w3/2+F('.708')*w6<F('.445')
assert w3*(F('7.18')/12)**2+w6<F('.445')
s = F('.03499')
l = F('.06499')
g = F('.0014')
assert 2*B/F('.04999')<F('40.1') and 2*B/l<F(31)
assert g*F('40.1')+F('.000002')<F('.057')
assert g*31+F('.000002')<F('.044')
assert F(6,m)<F('.00002') and s*m>520000
assert (1+F(520000**2,4*(s*m)**2))**2<520000*g**2
assert m<g**2*(s*m)**2
assert 520000**3 < (s*m*F('.002'))**4*g**2
assert 520000**3 < (maxt*s*pi/2)**4*g**2
assert 4**3 < (1500*s*pi/2)**4*g**2
assert w3/2+F('.708')*w6+F('.057')<F('.5')
assert w3/(s*pi*12)**2+w6/(s*pi*24)**2+F('.057')<F('.5')
assert sine(hi*F('.39'),6)<F('.945') and sine(hi*(1-l*12),6)<F('.65')
assert w3*(F('.945')/(l*pi*6))**2+w6*(F('.65')/(l*pi*12))**2+F('.044')<F('.5')
assert w3/(l*pi*12)**2+w6+F('.044')<F('.5')
assert 4*3**8*430 < m
print('Analytic margins passed')

# The decision uses the unreduced parity shift, even when j is even.
M = 3**8
w = {j:weight(F(j,108)) for j in range(1,216)}
c = {1:F(1),2:F('.708'),4:F('.5')}
survive = []
slopes = set()
for q in range(3,431,3):
    active = []
    for j in range(1,216):
        r = 4//gcd(j,4)
        if (j*r+2*q*(r>1))%(4*q)==0:
            active.append((j,w[j]*c[r]))
    if not active:
        continue
    g = gcd(q,3**6)
    for t in range(g,1201,g):
        if t//g%3==0 or gcd(q,t)!=gcd(q,m):
            continue
        cost = sum(wj*min(1,(F('7.18')*4*q/(j*t))**2) for j,wj in active)
        if cost<F('.445'):
            # Every later t at this q has a smaller envelope.
            break
        survive.append((q,t))
        slopes.update(sign*(t//g)*pow(q//g,-1,M)%M for sign in (1,-1))
print('Retained (q,|t|)',len(survive),'residues',len(slopes))
def middle(a,b):
    return (3*b-2*a)*a*a%M
roots = [a for a in range(M//3) if a**3%M in slopes]
pairs = [(a,b) for a in roots for b in roots if (a-b)%3==0 and (a-b)%9]
one = [(a,b) for a,b in pairs if middle(a,b) in slopes]
both = [(a,b) for a,b in one if middle(b,a) in slopes]
print('Roots',len(roots),'pairs before and after each cut',len(pairs),len(one),len(both))
assert not both

# Interface to the kernel-checked local obstruction.
from pathlib import Path
import re
lean = Path(__file__).with_name('Local.lean').read_text()
bits = re.findall(r'0x[0-9a-f]+',lean)
assert len(bits)==1 and int(bits[0],16)==sum(1<<i for i in slopes)
