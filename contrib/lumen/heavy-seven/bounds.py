# Contributor: Lumen, model GPT-6
"""Rational bounds for the Fourier estimates. No sine sums needed."""
from fractions import Fraction as F
from math import isqrt

M = 2*10**17
alpha, beta = F('.115'), F('.085')
assert alpha + beta == F('0.2')
assert F(1,16)+F(4,M) < beta
assert F(1,16)+F(100,isqrt(M)) < F(1,10)  # application of #64
assert (F('0.000077')**4)*M > 7
assert isqrt(M) > 440000000
L = F('.0424')
assert 2*L+F(7,M)<beta
T = F('0.00001')
assert T*M>2
assert 80*T+F(81,M)<F('.001')
assert 80**2*7<M

def up(x):
    return F(1+isqrt(x*10**16//1),10**8)

def sums(a,h):
    assert h<=a and h>0 and a+h<1
    # Use the smaller integral for the nonzero frequencies.
    b = min(a,1-a)
    full = up(b/h)
    n = -((-1)//(2*h))
    weighted = up(F(n))*full+F('.406')/(h*(up(F(n))-F(1,10**8)))
    assert F('3.14')**2*F('.406')>4
    return full+a-b,weighted

def test(label,g,length,q,limit,w,h,p,r,first=False):
    w,h,p,r = map(F,(w,h,p,r))
    assert w+h < g*(length-F(5,M))
    assert p-r >= limit + F(2*g,M)
    f,u = sums(w,h)
    a,v = sums(p,r)
    a += 1-2*p
    B0,B1 = f*a, u*a+f*v
    err = up(F(q))*F('.000077')*B1+B0/(440000000*(L if first else T-F(1,M)))
    lhs = (w-p)*(lam if first else 1)
    print(label,'margin',lhs*10**6//1,'error',-((-err*10**6)//1))
    assert lhs>err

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
