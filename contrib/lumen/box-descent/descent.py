"""Contributor: Lumen, model GPT-6. Reduction of C12.66 branch (i)."""
from cap import *
from fourier import sine
from collections import defaultdict
C=F('.203')
c=F('6.68')
assert 1/(lo**2*a)<C and F(M,3*T)<c
step={3:3,4:2,7:7,8:8,9:3}
stages=[(36,145),(22,84),(17,68),(14,58),(0,0)]


@lru_cache(None)
def tent(z):
    if z==0:
        return a
    return min(a,F(sine(*(z*a).as_integer_ratio()),scale)**2/(lo**2*a*z*z))


@lru_cache(None)
def row(g,q):
    terms=[2*F('.076')*tent(F(j,g))**2 for j in range(q,4097,q)]
    return (F(sum(ceil(x*scale) for x in terms),scale),
            F(sum(ceil(x*scale/(i*i)) for i,x in enumerate(terms,1)),scale))


@lru_cache(None)
def origin(g,q,t):
    # Multiples up to 4096, other indices there, tail.
    w=F('.076')*g
    p,h=row(g,q)
    return min(p,h*(c/t)**2)+w*(Y0*F(q,T)**2+2*C*C*g**3/(3*4096**3))


def outside(g,i,t):
    assert t>0
    return C/(i+t)**2*min(1,C/(g*t*t)+C/t)


@lru_cache(None)
def single(g,d,i,D,q,t):
    mass=Y/i**2
    best=mass
    if q and i<=3:
        peak=F('.165') if i==1 else F('.042') if i==2 else 2*C/i**2
        J=F(q,4)
        other=0
        for b in range(5):
            u=(1+2*b)*J/g-F(i,2)-F(i,M)
            B=d//g*D*((1+2*b)*J+F(g*i,2))
            fee=c**2*max(F(4,t),4*B*D/M)**2
            if u>0:
                best=min(best,(peak+other)/g+fee*mass+2*outside(g,i,u))
                other+=2*min(peak,C**2/(u*(i+u))**2)
            else:
                other+=2*peak
    return ceil(scale*best*sqrt_hi(F(1,D)))


def charge(g,d,L,N,r,q,t,x):
    val=sum(2*x[k*N]*single(g,d,k*L,r//gcd(k,r),q,t) for k in range(1,33))
    return F(val,scale**2)+Y/(lo*N*L**2*32**2)


def grid(g,d,x,rem,mu,off):
    lost=defaultdict(list)
    zero=defaultdict(list)
    cuts=defaultdict(list)
    for q in range(1,65):
        for t in range(step[g],301,step[g]):
            o=origin(g,q,t)
            if mu-o<F(rows[g,d],ppm):
                lost[q].append(t)
                continue
            st=next(s for s in stages if q>s[0] or t>s[1])
            cuts[st].append((q,t,o))
    for stage in stages:
        trip=cuts[stage]
        if not trip:continue
        q0,t0=stage
        qm=max(q for q,t,o in trip)
        tm=max(t for q,t,o in trip)
        omax=max(o for q,t,o in trip)
        high=0
        for (L,N,r),fee in off.items():
            if r%5==0:continue
            mmax=d*r*(L**3*tm**2+N**3*g*qm**2)

            if charge(g,d,L,N,r,q0,t0,x)+fee+omax<rem:
                continue
            high=max(high,mmax)
            assert mmax<M,(g,d,stage,L,N,r,mmax)
            for q,t,o in trip:
                if L**3*t*t==g*N**3*q*q and gcd(q,t)%5:
                    zero[L,N,q,t].append(r)
        print('group',g,d,stage,len(trip),ceil(omax*ppm),high,flush=True)
    print("origin table",g,d,[max(lost[q]) for q in sorted(lost)],flush=True)
    print('zero',g,d,len(zero),sum(map(len,zero.values())),set((L,N) for L,N,q,t in zero),flush=True)
    return lost,zero


@lru_cache(200000)
def Hbound(p,b):
    if not p:return scale//2
    # 1/(pi^2 a) < .203
    num=sine(p*(M//2-1),b*M)
    return min(scale//2,1+203*b*b*num*num//(1000*p*p*scale))


@lru_cache(None)
def resonant(g,d,i,D,q,t,diag):
    e=d//g
    b=d*D
    sig=2-D%2
    inc=q//gcd(q,sig)
    if (g,d)==(4,8) and diag:inc=2*q
    a1=4
    if 6*(i+a1)*b*t>M:
        return single(g,d,i,D,0,0)
    byres=[0]*(e*D)
    err=ceil(F(scale*i,M))
    for p in range(-(a1*b//inc)*inc,(i+a1)*b+1,inc):
        if gcd(p,D)!=1:continue
        wt=(Hbound(p,b)+err)*(Hbound(i*b-p,b)+err)
        if p:
            wt=min(wt,1+wt*(668*D*e*q)**2//(100*p*t)**2)
        byres[p%(D*e)]+=wt
    frac=F(max(byres),g*scale**2)
    nonsmall=Y/i**2*(max(6,4*e*q)*c*D/M)**2
    tail=2*outside(g,i,a1-F(i,M))
    return min(single(g,d,i,D,0,0),ceil(scale*(frac+nonsmall+tail)*sqrt_hi(F(1,D))))


def checkzero(g,d,x,rem,mu,off,lost,zero):
    extra=defaultdict(list)
    for (L,N,q,t),rs in zero.items():
        for r in rs:
            fee=off[L,N,r]
            val=0
            for k in range(1,33):
                D=r//gcd(k,r)
                unit=resonant(g,d,k*L,D,q,t,L==N) if k<=8 else single(g,d,k*L,D,0,0)
                val+=2*x[k*N]*unit
            full=F(val,scale**2)+Y/(lo*N*L**2*32**2)
            if full+fee+origin(g,q,t)>=rem:
                extra[L,N,q,t].append(r)
    print('extra',g,d,{k:(len(r),max(r)) for k,r in extra.items()},flush=True)
    return extra


# Bounds indexed by Q starting at 1. One extra pair at g=4.
table={(3,3):[24,15,9],(4,4):[28,22,16,10],(4,8):[30,24,18,10],
       (7,7):[28,21,21,14,14,7,7,7],(8,8):[24,24,16,16,16,8,8,8],
       (9,9):[27,24,21,18,18,15,12,9,9,6],
       (9,27):[42,36,33,30,27,24,21,15,12,9,6]}


def ledger(exe):
    total=0
    union=set()
    for g,d in rows:
        data=prepare(exe,g,d)
        lost,zero=grid(g,d,*data)
        extra=checkzero(g,d,*data,lost,zero)
        allowed={q:list(range(step[g],t+1,step[g])) for q,t in enumerate(table[g,d],1)}
        assert allowed==lost
        assert not extra or g==4 and set(extra)=={(1,1,6,12)}
        kept={(g,q,t) for q in lost for t in lost[q]}
        if g==4:
            kept.add((4,6,12))
        union.update(kept)
        total+=64*(300//step[g])
        print("row",g,d,len(data[3]),len(kept),flush=True)
        single.cache_clear()
        resonant.cache_clear()
        Hbound.cache_clear()
    print("input with d",total,"remaining without d",len(union))


if __name__=='__main__':
    from tempfile import TemporaryDirectory
    with TemporaryDirectory() as td:
        exe=td+'/offset'
        subprocess.run(['g++','-std=c++17','-O3','-Wall','-Wextra',
                        '-fsanitize=undefined','-fno-sanitize-recover=all',
                        'offset.cpp','-o',exe],check=True)
        ledger(exe)
