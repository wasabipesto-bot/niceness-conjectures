"""Contributor: Lumen, model GPT-6. Exact linear phase test for #91.
Adapted from ../two-lifts/check.py. All bounds are upper bounds.
"""
from math import gcd, lcm
from collections import defaultdict
from functools import lru_cache
from fractions import Fraction as F

from check import (run, M, T, Y, a, x, w, u, base, axes, determinant,
                   scale, lo, ceil, sqrt_hi, ppm)
from fourier import sine

J = 24
R = 80
H0 = 1500
assert H0**2*6 < M
cap = {(1,N): r for N,r in enumerate([0,36,26,20,14,10,7,5,3,2,1]) if N}
cap.update({(2,1):2,(2,3):1})


@lru_cache(None)
def hat(P,d):
    if P == 0:
        return scale//2
    return ceil(2*F(sine(P,2*d)**2*d*d,scale)/(lo*lo*P*P))


@lru_cache(None)
def charge(P,d,r,L,N):
    # Full rate, regular rate, possible exception at H=r*q for q | key.
    full = ceil(scale/(sqrt_hi(d)-F(1,scale)))
    if not P:
        return full,full,0
    y = (2-d%2)*P
    delta = F(M-r*y*y*N**3,r*L**3)
    factor = (F(M,2*T)*(2-d%2)*d)**2
    rate = min(1,factor/delta) if delta>0 else 1
    key = 0
    if (L,N) == (1,9):
        # A zero resultant forces |t| = 27|y|.
        rate = max(rate,min(1,factor/(27*y)**2))
    if L==1 and N in (1,4):
        z = lcm(r,y)
        if z > H0:
            rate = 1
        else:
            key = z//r
    return full,ceil(full*rate),key


@lru_cache(None)
def off(D):
    return base+axes()+determinant(D)


def check():
    count = 0
    for (L,N),bound in cap.items():
        if L==1 and N<=5:
            start = 2
        else:
            start = 1
        tail = Y/(lo*N*L*L*J*J)+(w+u)*2/(3*lo**4*a**2*(R-J*L-1)**3)
        cases = []
        for r in range(start,bound+1):
            D = next(k for k in (10,18,36,60) if k>=r*max(L,N))
            common = off(D)+tail
            for b in range(r):
                if gcd(b,r)>1:
                    continue
                cost = 0
                diff = defaultdict(int)
                for k in range(J+1):
                    d = r//gcd(k,r)
                    p = (k*b%r)//gcd(k,r)
                    weight = 2*x[k*N] if k else int(w*scale)
                    assert k or weight==w*scale
                    corr = ceil(scale**2*(1+F(53,100)*k*L)/M)
                    for j in range(-R,R+1):
                        if k==j==0:
                            continue
                        P = j*d+p
                        f = weight*(hat(P,d)*hat(k*L*d-P,d)+corr)
                        full,rate,key = charge(abs(P),d,r,L,N)
                        cost += f*rate
                        if key and full>rate:
                            diff[key] += f*(full-rate)
                if diff:
                    lim = 100 if N==1 else 64
                    assert L==1 and N in (1,4)
                    cost += max((sum(v for h,v in diff.items() if h%q==0)
                                 for q in range(lim//r+1,H0//r+1)),default=0)
                cases.append(((common+F(cost,scale**4))/(w*a*a),r,b))
        ratio,r,b = max(cases)
        print('L,N,count,worst r,b,ratio ppm',L,N,len(cases),r,b,ceil(ratio*ppm),flush=True)
        count += len(cases)
        assert ratio < 1
    print('phase cases',count)


if __name__ == '__main__':
    assert run()==cap
    check()
