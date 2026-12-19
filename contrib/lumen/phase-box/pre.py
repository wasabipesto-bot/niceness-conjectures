"""Contributor: Lumen, model GPT-6. Bounds for #97 from #96."""
from functools import lru_cache
from math import gcd
from fractions import Fraction as F
from fourier import M,scale,coef,lo,norm,sqrt_hi,ceil,root_hi
T=M//20-3
a=F(1,2)-F(1,M)
Y0=2*a/3
Y=1/(2*lo**2*a**2)
K=2*Y*(sum(1/(j*(sqrt_hi(j)-F(1,scale))) for j in range(1,65))+F(2,8))
v=1-Y0
ppm=10**6
assert __debug__ and M==16*10**6


def tails(A,Z,v,K,u,H,out_x,out_y,x,y,h,I,J):
    # Outside each edge rank the index beyond it. No subtraction for corners.
    def bound(n,w,Z,wt,root,mass,other,moment,C):
        U=0
        V=0
        for j in range(n,4096,w):
            U+=max(wt[j+1:j+1+w])
            V+=max(root[j+1:j+1+w])
        assert (4096-n)%w==0
        U=F(2*U,scale)+2*C*(1+F(4096,w))/4096**2
        V=F(2*V,scale)+2*C*(1+F(8192,w))/(4096*64)
        return 2*A*(U*moment+V*other)+root_hi(w**3/(4*Z**2),6)*mass*other
    total=0
    for n,wt,mass,other,moment,C in [(I,y,out_y,u,H,Y),(J,x,out_x,v,K,1/(lo*lo*h))]:
        root=[ceil(wt[j]*sqrt_hi(j)) for j in range(4097)]
        total+=min(bound(n,w,Z,wt,root,mass,other,moment,C)
                   for w in [32,64] if (4096-n)%w==0)
    return total


caps={
    (3, 3) : {(1, 1): 222, (1, 2): 96, (1, 3): 38, (1, 4): 3, (1, 5): 3, (1, 6): 6, (1, 7): 4, (2, 1): 24, (2, 3): 3, (3, 1): 4, (3, 2): 2, (4, 1): 1},
    (4, 4) : {(1, 1): 260, (1, 2): 90, (1, 3): 6, (1, 4): 10, (1, 5): 10, (1, 6): 1, (2, 1): 32, (3, 1): 6, (3, 2): 2, (4, 1): 2, (5, 1): 1},
    (4, 8) : {(1, 1): 340, (1, 2): 138, (1, 3): 12, (1, 4): 20, (1, 5): 19, (1, 6): 4, (1, 7): 1, (1, 8): 2, (2, 1): 60, (2, 5): 1, (3, 1): 14, (3, 2): 4, (4, 1): 5, (5, 1): 2, (6, 1): 1},
    (7, 7) : {(1, 1): 210, (1, 2): 5, (1, 3): 18, (1, 4): 1, (2, 1): 27, (2, 3): 1, (3, 1): 6, (4, 1): 2},
    (8, 8) : {(1, 1): 198, (1, 2): 30, (1, 3): 5, (1, 4): 2, (2, 1): 24, (3, 1): 6, (4, 1): 2},
    (9, 9) : {(1, 1): 142, (1, 2): 32, (2, 1): 16, (3, 1): 3, (4, 1): 1},
    (9, 27) : {(1, 1): 276, (1, 2): 100, (1, 3): 2, (1, 4): 3, (1, 7): 1, (1, 8): 1, (2, 1): 66, (3, 1): 20, (3, 2): 4, (4, 1): 8, (5, 1): 3, (6, 1): 1, (7, 1): 1},
}
def run(g,d,w0=F('.076'),I=64,J=64,Q=64,t=300):
    Z=F(M,d)
    A=root_hi(1/Z,4)
    S=sqrt_hi(Z)/T
    b=sqrt_hi(F(1,16*T))
    s=((S-b)*scale)//1
    assert s>0 and 2*I*J < Z
    w=g*w0
    h=g*F('.099999')-w
    assert h<=w and w+h<g*(F(1,10)-F(5,M)) and w+h<1
    x=coef(w,h)
    y=[0]+[ceil(Y*scale/(i*i)) for i in range(1,4097)]
    u,H=norm(w,h)
    base=S*(w+u-w*Y0)
    axis=2*sum(F(max(0,ceil(scale*sqrt_hi(j/Z))-s),scale**2)*(x[j]*Y0+y[j]*w)
               for j in range(1,4097))
    axis+=4*(Y0/(lo**2*h)+w*Y)*sqrt_hi(1/Z)/64
    tail=tails(A,Z,v,K,u,H,2*F(sum(x[J+1:]),scale)+2/(lo**2*h*4096),
               2*Y/I,x,y,h,I,J)
    main=w*a*a/g
    loss=w*((Y0-a*a/g)*F(M,2*T*t)**2+2*g**3/(3*lo**4*a*a*Q**3))
    return x,s,main-base-axis-tail-loss

from math import isqrt
import subprocess

def offsets(exe,g,d,x,s):
    unit=10**9
    B=64
    weights=' '.join(str(ceil(F(2*x[j]*unit,scale*i*i)*Y))
                     for i in range(1,B+1) for j in range(1,B+1))
    data=[]
    for (L,N),cap in caps[g,d].items():
        data.extend([f'{B} {L} {N} {cap}',weights])
        top=cap*(L+N)*B
        extra=[max(0,(isqrt(t*d*scale**2//M)+1-s+999)//1000)
               for t in range(top+1)]
        assert scale==1000*unit
        data.append(' '.join(map(str,extra)))
    res=subprocess.check_output([exe],input='\n'.join(data)+'\n',text=True)
    vals=list(map(int,res.split()))
    assert len(vals)==sum(caps[g,d].values())
    costs=iter(vals)
    return {(L,N,r):F(next(costs),unit) for (L,N),cap in caps[g,d].items()
            for r in range(1,cap+1)}
