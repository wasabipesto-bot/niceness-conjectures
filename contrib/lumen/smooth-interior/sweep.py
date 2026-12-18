"""Contributor: Lumen, model GPT-6. The remaining unit and g=4 shapes."""
from fractions import Fraction as F
from math import gcd, isqrt
width = F('.0888')
def shapes(L):
    for e in ([2,-2] if L==6 else [1,-1]):
        for h in range(1,L):
            if (h%3 if L==9 else h%2):
                yield F(h,L),e
def arc(m,a,e,side):
    # side +1 for high, -1 for low
    g = e**2
    b = a*a*m+2*a*e
    off = side*(b//1-int(m*(b%1))-g)-(side<0)
    cut = (b%1) if side<0 else 1-(b%1)
    X = int(a*m+e)**3
    s = int((b%1)*m)+g
    for shift in (0,side*F(1,16)):
        for k in range(30):
            z = X*(k*(k-1)//2)+(a**3*m*m+3*a*a*e*m+3*a*g)*k
            z += a**3*m+3*a*a*e+e**3*shift
            for square in range(2):
                for cube in range(2):
                    delta = z//1+cube-off-square
                    if delta%g:
                        continue
                    p = (delta//g)*pow(s//g,-1,L)%L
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
    E = (888*m+9999)//10000
    j = shift*m
    digit = int(a*m)+e
    B,s = divmod(digit**2,m)
    g = gcd(m,s)
    assert g==e**2 and L%a.denominator==0
    initial = int(j+side*(2*R+(side*(k-j))%R))
    assert 2*R<=side*(initial-j)<3*R and (initial-k)%R==0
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
    # Generate the complete finite orbit under both multiplications.
    period = (4 if L==6 else 1)*L**4
    m0 = 8*27
    samples = {m0%period:m0}
    todo = [m0]
    while todo:
        m = todo.pop()
        for v in (m*2,m*3):
            if v%period not in samples:
                samples[v%period] = v
                todo.append(v)
    print(L,len(samples))
    count = shifted = maxk = hits = 0
    for r,m in sorted(samples.items()):
        # Some classes occur only at small m. Use a large integer
        # in the same residue class for a modular check of the sweep.
        for a,e in shapes(L):
            for side in (-1,1):
                data = arc(m,a,e,side)
                assert data[0]==0 or L==6
                assert (R*data[0])%1==0
                count += 1
                shifted += bool(data[0])
                maxk = max(maxk,data[1])
                for b in (15,42):
                    M = m+216*period*10**b
                    assert M%period==r
                    hit(M,a,e,side,data)
                    hits += 1

    assert (len(samples),count,shifted,maxk,hits)=={
        6:(11,132,8,4,264),9:(243,5832,0,3,11664),
        12:(25,600,0,2,1200)}[L]
    print('Cases, shifted, max k, actual hits',count,shifted,maxk,hits)

if __name__=='__main__':
    for L in (6,9,12):
        R=8*L*L
        main()
