"""Contributor: Lumen, model GPT-6. Cost on the exceptional line."""
from pre import *

c=F(668,100)
C=F(203,1000)
assert F(M,3*T)<c and 1/(lo**2*a)<C


def outside(g,i,t):
    # xi < -t or xi > i+t, one of these two sides
    assert t>0
    return C/(i+t)**2 * min(1,C/(g*t*t)+C/t)


@lru_cache(None)
def one(g,d,i,D):
    e=d//g
    sig=2-D%2
    allwt=Y/i**2
    bound=allwt
    peak=F(165,1000) if i==1 else F(42,1000) if i==2 else 2*C/i**2
    for J in (16,12,8,5):
        t=F(J,g)-F(i,2)-F(i,M)
        if t<=0:
            continue
        Pmax=e*D*(J+F(g*i,2))
        frac=c**2*max(F(1,75),4*Pmax*D/M)**2
        bound=min(bound,peak/g+frac*allwt+2*outside(g,i,t))
    if i<=2 and D<=8:
        # Three adjacent blocks
        J=16
        t=F(J,g)-F(i,2)-F(i,M)
        Pmax=e*D*(3*J+F(g*i,2))
        frac=c**2*max(F(1,75),4*Pmax*D/M)**2
        fee=max(frac,(c*D*sig*e/300)**2)
        high=F(64//sig+1,d*D)-F(i,M)
        single=peak
        if high>=i:
            single=min(peak,C/(2*high**2))
        if D==1:
            single=max(single,C/(2*(i-F(i,M))**2) if i%2 else F(1,10**9))
        bound=min(bound,(single+2*C*C/(t*(i+t))**2)/g+
                  fee*allwt+2*outside(g,i,t+F(32,g)))
    # Small P
    t=F(64//sig+1,e*D*g)-F(i,M)
    if t>i:
        direct=allwt*(c*D*sig*e/300)**2+outside(g,i,t)+outside(g,i,t-i)
        if D==1:
            direct+=C/(2*g*(i-F(i,M))**2) if i%2 else F(1,10**9)
        bound=min(bound,direct)
    return bound*sqrt_hi(F(1,D))


def line(x,g,d,L,N,r):
    val=Y/(lo*N*L**2*64**2)
    for k in range(1,65):
        val+=F(2*x[k*N],scale)*one(g,d,k*L,r//gcd(k,r))
    return val


def ledger(exe):
    from ast import literal_eval
    # Check transcription and order against the earlier result.
    rows=subprocess.check_output(['python3','-B','../nonunit-box/cap.py'],
                                 text=True).splitlines()
    assert len(rows)==2*len(caps)
    count=0
    for h,(g,d) in enumerate(caps):
        assert tuple(map(int,rows[2*h].split()[1:3]))==(g,d)
        assert literal_eval(rows[2*h+1])==caps[g,d]
        x,s,rem=run(g,d)
        off=offsets(exe,g,d,x,s)
        count+=len(off)
        data=[]
        for (L,N,r),charge in off.items():
            if (g,d,L,N,r)==(3,3,1,1,1):
                continue  # separate tent
            cost=line(x,g,d,L,N,r)
            data.append((rem-charge-cost,L,N,r,charge,cost))
        margin,L,N,r,charge,cost=min(data)
        print(g,d,len(off),int(ppm*rem),(L,N,r),ceil(ppm*charge),
              ceil(ppm*cost),int(ppm*margin),flush=True)
        assert margin>F(850,ppm)
    assert count==2666
    w=F('0.07')
    main=w*F('.499')/3
    atzero=w*(F(M,600*T)**2+6*F('.204')/64)
    away=sqrt_hi(F(M,3))/T+2*sqrt_hi(F(18,M))
    print('separate tent',int(ppm*main),ceil(ppm*atzero),ceil(ppm*away))
    assert main>atzero+away+F(5,1000)


if __name__=='__main__':
    from tempfile import TemporaryDirectory
    with TemporaryDirectory() as td:
        exe=td+'/offset'
        subprocess.run(['g++','-std=c++17','-O3','-Wall','-Wextra',
                        '-fsanitize=undefined','-fno-sanitize-recover=all',
                        'offset.cpp','-o',exe],check=True)
        ledger(exe)
