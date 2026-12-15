"""Recheck F at the new threshold and test the added Fourier estimates."""
from math import sin, cos, pi, sqrt, gcd
from pathlib import Path
import runpy

F=runpy.run_path(str(Path(__file__).resolve().parents[1]/'cofactor-four'/'tests.py'))
centre,root,tri=F['centred'],F['root'],F['tri']

def mass(t,squared):
    if not t:
        return 1 if squared else 4/pi
    if squared:
        return sin(pi*t)*(4-t+t*t)/(2*pi*t*(1-t*t)*(2-t))
    return 4*cos(pi*t)/(pi*(1-4*t*t)) if t!=.5 else 1

def coeff(x,squared):
    x=abs(x)
    if squared:
        if x in (0,1):
            return .5 if x==0 else .25
        return abs(sin(pi*x)/(2*pi*x*(1-x*x)))
    if x==.5:
        return .5
    return abs(2*cos(pi*x)/(pi*(1-4*x*x)))

def kernel(t):
    x=abs(t)
    return (2-x+sin(pi*x)/pi)/4 if x<=2 else 0.

def functions():
    n=0
    for i in range(1001):
        t=i/2000
        for squared in (False,True):
            exact=mass(t,squared)
            assert exact<(1.16 if squared else 1.274)
            data=sum(coeff(j-t,squared) for j in range(-150,151))
            assert -.0000001 <= exact-data <= (.00001 if squared else .0022)
            n+=1
        for p in (0,1):
            data=sum(kernel(2*t+j)*(1 if (p+j)%2 else 1/sqrt(2))
                     for j in range(-3,4))
            assert abs(data-(1+1/sqrt(2))/2)<1e-12
    print('Mass series and parity tests:',n,'each')

def weighted():
    tests=0
    for P in (101,211):
        for x in (1,3,65,P-2):
            m=4*P
            b=m+1
            s=x*x%m
            T=P//7
            for low in (False,True):
                ell=-1-x*x//m if low else x*x//m
                for squared in (False,True):
                    v=[((ell+(T+i+1)*s)%m,(T-abs(i))/T**2) for i in range(1-T,T)]
                    v=[(l,w*sin(pi*l/m)**(1+squared)) for l,w in v]
                    total=0.
                    for h in range(2*b):
                        V=abs(sum(w*F['char'](-h*l,b) for l,w in v))
                        total+=(1+(h!=0))*kernel(h/b)*V*(1 if h%2 else 1/sqrt(2))
                    assert total <= .854*(1.17 if squared else 1.282)*m/T
                    tests+=1
    print('Direct parity-weighted mass tests on small square progressions:',tests)

def units(P):
    # Enumerate all possible small odd residues including non-reduced ones.
    m=4*P
    T=((3*P+9)//10-150-5)//2
    classes=[0,0]
    for q in (1,3,5,7):
        for tau in range(-121,122,2):
            x0=root(tau*pow(q,-1,P),P)
            for x in range(x0,m,P):
                if x%2==0:
                    continue
                if (q*x**3-tau)%m==2*P:
                    classes[0]+=1
                    for j in (1,2,3,5,6,7):
                        assert min(abs(centre((i-j*P)*x*x,m)) for i in range(-5,6))>(100 if q==1 else 35)
                if q==1 and abs(tau)<=15 and (x**3-tau)%m==0:
                    classes[1]+=1
                    if x in (1,m-1):
                        continue
                    assert min(abs(centre(i*x*x,m)) for i in range(1,36))>180
                    if abs(tau)!=3:
                        continue
                    # Full (untruncated) weighted V(0), V(m), computed from
                    # the actual base-b labels y = A + l, at both ends.
                    for low in (False,True):
                        s=x*x%m
                        ell=-1-x*x//m if low else x*x//m
                        A=s+1 if low else -s
                        v0=0.
                        vm=0j
                        for i in range(1-T,T):
                            l=(ell+(T+i+1)*s)%m
                            w=(T-abs(i))/T**2*sin(pi*l/m)
                            v0+=w
                            vm+=w*F['char'](A+l,m+1)
                        assert v0>.623 and abs(vm)<.227
                        print('P',P,'tau',tau,'low',low,'V(0) and |V(m)|',round(v0,7),round(abs(vm),7))
    print('Odd classes at P =',P,classes)
    assert classes==[488,16]

if __name__=='__main__':
    functions()
    weighted()
    for P in (4000037,4000039):
        F['prime'](P)
    print('Even-denominator Gauss reconstructions:',sum(F['gauss'](p) for p in (17,31,43)))
    F['walls'](4000037)
    F['arcs'](4000039,1)
    F['margins']()
    units(4000037)
