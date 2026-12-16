"""Contributor: Lumen, model GPT-6. §7 interval certificates and actual hits."""
from fractions import Fraction as F
from math import gcd, isqrt

L = 8
R = 8*L*L
width = F(840,10000)
def shapes():
    for e in (1,-1,2,-2):
        for q in ((1,) if abs(e)==1 else (4,8,16)):
            for h in range(q//abs(e)+1):
                if q>1 and h%2==0:
                    continue
                a = F(h*abs(e),q)
                if a==0 and e<0 or a==1 and e>0:
                    continue
                yield a,e

def arc(m,a,e,side):
    # side +1 for high, -1 for low
    g = e**2
    b = a*a*m+2*a*e
    off = side*(b//1-g)-(side<0)
    cut = (b%1) if side<0 else 1-(b%1)
    for shift in (0,):
        for k in range(R):
            z = e**3*(k*(k-1)//2)+(a**3*m*m+3*a*a*e*m+3*a*g)*k
            z += a**3*m+3*a*a*e+e**3*shift
            for square in range(2):
                for cube in range(2):
                    delta = z//1+cube-off-square
                    if delta%g:
                        continue
                    p = delta//g%L
                    start = ((b%1)*(p-side)+side*a*a)%1
                    for move in range(2):
                        x = max(F(0),cut if square else 0,1-z%1 if cube else 0,start-move)
                        y = min(F(1),1 if square else cut,1 if cube else 1-z%1,
                                start+width*g-move)
                        if y-x>F('.01'):
                            return shift,k,p,x,y,z,cube,square
    raise AssertionError((m,a,e,side))

def hit(m,a,e,side,data):
    shift,k,p,x,y,z,cube,square = data
    b = m+1
    E = (840*m+9999)//10000
    j = int(shift*m)
    digit = int(a*m)+e
    B,s = divmod(digit**2,m)
    g = gcd(m,s)
    assert g==e**2 and L%a.denominator==0
    initial = k+j+side*2*R
    assert abs(j)+R<=abs(initial)<=abs(j)+3*R
    X = digit**3
    def phase(v):
        return F(X*(v*(v-1)//2)) + F(X*v,m) + F(X,m*m)
    # The integer part against which the arc was constructed.
    offset = (e**3*(initial-j)+3*a*g)/m + F(e**3,m*m)
    A = phase(initial)-z%1-offset
    assert A.denominator==1
    A = int(A)
    def lift(t):
        d = side*R*t
        return A+e**3*d*(2*(initial-j)+d-1)//2+int(3*a*g*d)
    direction = 1 if e>0 else -1
    target = m*(x+y)/2
    if direction==1:
        target += m*((A-target)//m+1)
    else:
        target += m*((A-target)//m)
    lo,hi = 0,2*isqrt(m)//R
    assert direction*(lift(hi)-target)>0
    while hi-lo>1:
        mid = (lo+hi)//2
        if direction*(lift(mid)-target)>=0:
            hi=mid
        else:
            lo=mid
    v = initial+side*R*hi
    assert (-E<=v<=-1 if side<0 else 2<=v<=E-5)
    raw = lift(hi)%m
    assert x+F('.003')<F(raw,m)<y-F('.003')
    actual = (m+1)*(X*pow(m+1,v,m**3)%m**3)//m**3
    assert actual==raw+cube
    N = actual-square
    start = (s-B-1 if side<0 else B-s)
    assert (N-start)%g==0
    pos = ((N-start)//g*pow(s//g,-1,m//g))%(m//g)
    assert pos%L==p and 2<=pos<=E-3
    squareval = side*digit**2*pow(b,side*pos-1,m*m)
    assert b*(squareval%(m*m))//(m*m)==actual

def main():
    m0 = 3*2**58
    assert 32*R<isqrt(m0)//1000
    assert m0%((4*L)*L)==0 and m0%(16*R)==0
    assert m0%(4*L**4)==0
    assert len(set(shapes()))==len(list(shapes()))
    n = alt = maxk = tests = 0
    for a,e in shapes():
        for side in (-1,1):
            for i in (58,):
                m = 3*2**i
                data = arc(m,a,e,side)
                n += 1
                alt += data[0]!=0
                maxk = max(maxk,data[1])
                for j in (i,i+1,i+121):
                    hit(3*2**j,a,e,side,data)
                    tests += 1
    assert n==32 and alt==0 and maxk==5 and tests==96
    print('Shapes, arcs, shifted, max k, direct hits',len(list(shapes())),n,alt,maxk,tests)
if __name__=='__main__':
    main()
