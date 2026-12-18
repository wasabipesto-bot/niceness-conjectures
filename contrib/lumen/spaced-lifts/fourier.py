"""Contributor: Lumen, model GPT-6. Upper bounds for #89.

Coefficient and rank calculations adapted via #86, from ../divisor-ranks/bounds.py
at 5745553. Split off the terms depending on the averaging window and
supply a second option for the mixed modes.
"""
from fractions import Fraction as F
from math import isqrt, factorial
from functools import lru_cache
M = 10**9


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

def rad(i,j):
    return isqrt(isqrt((i*i+j*j)*scale**4))+1

radtab = [None]+[[0]+[rad(i,j) for i in range(1,26)] for j in range(1,N+1)]

@lru_cache(None)
def center(p,c):
    y=coef(p,c)
    # For |l| >= 25, (l^2+n^2)^(1/4)/(pi*|l|) decreases.
    yy=y[:25]+[ceil(scale/(25*lo))]
    return [0]+[max(r*b for r,b in zip(radtab[j],yy)) for j in range(1,N+1)]

@lru_cache(None)
def parts(d,Q,w,h,p,c,L=80):
    assert 1<=Q<=40 and M>Q**2*max(d,9**4)
    assert L%2==0 and L>=50
    u,H=norm(w,h)
    v,K=norm(p,c)
    x,y=coef(w,h),coef(p,c)
    B0=(w+u)*(1-p+v)
    a=F(d*Q*Q,M)
    A=root_hi(a,4)
    V=root_hi(a**2*L**3/4,6)
    U=min(V,root_hi(a**3*L**6/27,8))
    ax=A*A*(H*(1-p)+K*w)
    # Two leading ranks in the central block.
    k=L//2
    z=center(p,c)
    cent=F(2*sum(x[j]*z[j] for j in range(1,N+1)),scale**3)
    cent+=4/(lo**2*h*isqrt(N))*min(p,1-p)*(1+F(k*k,N*N))
    # One copy of each positive block after the central block.
    J=(N-k)//L
    outer=weighted=0
    for i in range(k,k+J*L,L):
        outer+=max(y[i+1:i+L+1])
        weighted+=max(y[l]*roots[l] for l in range(i+1,i+L+1))
    t=k+J*L
    # First term plus integral at spacing L.
    outer=F(outer,scale)+(1+F(t,L))/(lo**2*c*t**2)
    weighted=F(weighted,scale**2)+(1+F(2*t,L))/(lo**2*c*t*isqrt(t))
    lead=2*A*(cent+2*(outer*H+weighted*u))
    # Rank three costs at most V per mode. All later ranks cost U.
    rest=U*u*v+(V-U)*u*(F(max(y[1:k+1]),scale)+2*outer)
    return ax, B0, lead+rest, A*A*(H*v+K*u)


def outer(w,h,R):
    x=coef(w,h)
    return (F(2*sum(x[R+1:]),scale)+2/(lo**2*h*4096),
            F(2*sum(x[j]*roots[j] for j in range(R+1,4097)),scale**2)
            +4/(lo**2*h*64))
