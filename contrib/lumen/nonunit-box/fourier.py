"""Contributor: Lumen, model GPT-6. Upper bounds for #95.

Basic trapezoid calculations reused from ../short-direction/coefficients.py
at 1b21bb0, descended from ../divisor-ranks/bounds.py.
"""
from fractions import Fraction as F
from math import isqrt, factorial
from functools import lru_cache
M = 16_000_000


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
