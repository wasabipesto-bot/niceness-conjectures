"""Contributor: Lumen, model GPT-6. Joint price ledger for #95."""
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
B=256
ppm=10**6
assert __debug__ and M==16*10**6


@lru_cache(None)
def loglo(q):
    # integer lower bound for B*log_2(q)
    assert q>=1
    return (q.numerator**B//q.denominator**B).bit_length()-1


@lru_cache(None)
def gaproot(d,i):
    return ceil(scale*root_hi(F(i*d,M),4))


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
                   for w in [32,64,128,256] if (4096-n)%w==0)
    return total


def peaks(pairs,prices,largest,I,J):
    # R is a unit, thus for primitive pairs only lifts of unit residues occur.
    limit=2*I*J
    flags=bytearray([1])*(limit+1)
    out=[]
    for p in range(2,limit+1):
        if not flags[p]:
            continue
        for j in range(p*p,limit+1,p):
            flags[j]=0
        if p==5:
            continue
        q=p
        while q<=limit:
            sums=[0]*q
            inv=[0]+[pow(j,-1,q) if j%p else 0 for j in range(1,J+1)]
            for (l,n),f in zip(pairs,prices):
                if l%p and n%p:
                    j=l*inv[n]%q
                    sums[j]+=f
                    sums[q-j]+=f
            top=max(sums)
            if top>largest:
                out.append((top,q,p))
            q*=p
    return out


def run(g,d,w0=F('.076'),I=64,J=64,Q=64,t=300,verbose=True):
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
    pairs=[]
    prices=[]
    low=0
    alpha=[ceil(scale*sqrt_hi(j/Z)) for j in range(max(I,J)+1)]
    root=[ceil(scale*sqrt_hi(j)) for j in range(max(I,J)+1)]
    for L in range(1,I+1):
        for N in range(1,J+1):
            if gcd(L,N)>1:
                continue
            cap=gaproot(d,L*L+N*N)
            lo0=up=0
            for k in range(1,min(I//L,J//N)+1):
                f=2*x[k*N]*y[k*L]
                lo0+=f*max(0,alpha[k]-s)
                up+=f*max(0,(root[k]*cap+scale-1)//scale-s)
            low+=2*lo0
            ub=loglo(Z*(L*L+N*N))
            price=ceil(F((up-lo0)*2*B,ub*scale**2))
            assert up>=lo0
            pairs.append((L,N))
            prices.append(price)
    # Optimize theta, charging at most log Z once plus the exceptional prime powers.
    largest=max(prices)
    extras=peaks(pairs,prices,largest,I,J)
    def bill(theta):
        return F(theta,scale)+F(sum(max(0,f-theta)*(1+loglo(p))
                       for f,q,p in extras),loglo(Z)*scale)
    # prices are slopes per log2(gcd), normalized to Z0
    theta=min([largest]+[f for f,q,p in extras],key=bill)
    joint=bill(theta)*F(1+loglo(Z),B)+F(low,scale**3)
    main=w*a*a/g
    loss=w*((Y0-a*a/g)*F(M,2*T*t)**2+2*g**3/(3*lo**4*a*a*Q**3))
    mu=main-base-axis-tail-joint-loss
    if verbose:
        print('g,d,main,loss,base,axis,tail,joint,mu',g,d,int(ppm*main),
              *(ceil(ppm*k) for k in [loss,base,axis,tail,joint]),int(ppm*mu),flush=True)
    return mu


if __name__=='__main__':
    for g,d in [(3,3),(4,4),(4,8),(7,7),(8,8),(9,9),(9,27)]:
        run(g,d)
