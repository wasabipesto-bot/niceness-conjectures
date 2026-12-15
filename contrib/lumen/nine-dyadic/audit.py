"""Contributor: Lumen, model GPT-6. Rational bounds and grid table for #53."""
from fractions import Fraction as F
from math import gcd, factorial
from pathlib import Path
from ast import literal_eval

m = 9*2**58
P = 2**55
s = F('.04439')
T = m*s
B = F(m+1,m)
pi = F('3.14')
rmax = 600000
gamma = F('.0013')
assert F('.0888')+F(1,9)+F(4,m)<F(1,5)
assert 2*s+F(6,m)<F('.0888')
assert 2*B/s<F('45.1')
assert rmax<T and (1+F(rmax**2,4*T*T))**2<rmax*gamma**2
assert m<gamma**2*T**2

def invert(r,level,bound):
    assert r**3<(T*F('.002'))**4*level**2
    assert r**3<(s*pi*bound)**4*level**2
invert(rmax,gamma,4400000)
invert(9,F('.003'),700)
for d,D in [(1,9),(8,9),(9,2)]:
    q=4*d*rmax
    assert F('7.1')*d*8800000*q*D**2<m
    assert F(1,4*d*D)+F(4*q*D+6,m)<F('.0888')
assert F(1,72)+F(3*143*9+6,m)<F('.0888')
assert 9>4*B and 4*8*700*9*(143*9+B)<m
assert 143*F('.003')+F('45.1')*gamma+F(8,m**3)<F('.5')
assert 2*143*143*700<m and F(143*700,m)<F('.001')
assert 143*(F(27)/(T/143)**2+F(648)/T**2)+F(8,m**3)<F('.000001')
assert F('45.1')*gamma+F('.000001')<F('.06')
assert 1/(s*pi)<F('7.18')

def atan_inv(n,k):
    return sum(F((-1)**i,n**(2*i+1)*(2*i+1)) for i in range(k+1))
lo,hi = F('3.1415926'),F('3.1415927')
assert 16*atan_inv(5,7)-4*atan_inv(239,2)>lo
assert 16*atan_inv(5,8)-4*atan_inv(239,3)<hi
def sine(x,k):
    return sum((-1)**j*x**(2*j+1)/factorial(2*j+1) for j in range(k+1))
assert sine(lo/1000,1)>pi/1000
def weight(z):
    v = min(z%1,1-z%1)
    if z<=1:
        w = (1 if v==F(1,2) else sine(v*hi,6))/lo
    else:
        w = -sine(v*lo,7)/hi
    return min(1,(2-z+w)/2+F(2,m))

def table(d,shift=True):
    K = 9 if d==9 else 9*d
    weights = [weight(F(j,K)) for j in range(2*K)]
    C = {1:F(1),3:F('.578'),9:F(1,3)}
    assert all(r*c*c>=1 for r,c in C.items())
    result = []
    for q in range(1,2*K):
        if shift and (q%4==2 or (d==8 and q%2)):
            continue
        active = []
        for j in range(1,2*K):
            e = gcd(K//d,j)
            r,N = K//d//e,j//e
            if N%q==0:
                active.append((weights[j]*C[r], F('7.18')*q*r/N))
        if not active:
            continue
        for t in range(1,701):
            if gcd(q,t)!=gcd(q,m) or (q&-q)!=(t&-t):
                continue
            if (d==9 and t%3) or (d!=9 and q%3 and not t%3):
                continue
            if sum(w*min(1,(z/t)**2) for w,z in active)<F('.44'):
                break
            result.append((q,t))
    return result

def perfect(z):
    return all(any(v**3==a for v in range(1,11)) for a in (z.numerator,z.denominator))

tables = {}
for d in (1,8,9):
    rows = table(d)
    tables[d] = rows
    print('d',d,rows)
    assert max(t for q,t in rows)<=71 and max(q for q,t in rows)<=32
    assert all(q%2 or q%4==0 for q,t in rows)
    if d==9:
        assert rows==[(q,t) for q in (1,3,5,7) for t in (3,9)]
    rational = []
    for q,t in rows:
        if d==9 and q<5:
            continue
        if perfect(F(t,q*(3 if d==9 else 1))):
            assert t==q and d!=9
            rational.append(q)
            continue
        g = {1:1,8:4,9:9}[d]
        spacing = F(g*gcd(q,d//g),q)
        assert max(0,(spacing-F('.08')*d*t/q)/2)+F(d*t,m)<F('.69')
    assert rational=={1:[1,4],8:[4,8,16,32],9:[]}[d]
    print('Rational cubes at',rational)
# Arc selection, quadratic sum and counting margins.
h,S,R = map(F,('.0001','.04','.06'))
assert F('.0888')-F(7,m)-2*32*h>F('.08')
assert 71*h<F('.008') and F('.69')+2*F('.008')<F('.71')
assert 1-F('.71')-F(8,P)>4*R
assert 2*S+F(6,P)<F('.0888')
assert F('1.25')**2*1024*h<1
assert (32**2*9+71**2)*200**3<P
H0,S0,R0 = (x-1/F(P) for x in (h,S,R))
assert R0-1/(pi*200*S0)**2-1/(pi**2*R0*S0*200**2)>F('.05')
assert P*(H0*S0*F('.05'))**2>1

def residues(qs):
    return {sign*t*pow(q,-1,512)%512 for q,t in tables[9] if q in qs for sign in (-1,1)}
def local(ends):
    mid = residues([1,3,5,7])
    roots = [x for x in range(512) if 3*x**3%512 in ends]
    pairs = [(x,y) for x in roots for y in roots if 3*x*x*(3*y-2*x)%512 in mid
             and 3*y*y*(3*x-2*y)%512 in mid]
    print('Local roots, pairs, unequal pairs',len(roots),len(pairs),sum(x!=y for x,y in pairs))
    return roots,pairs,mid
ends = residues([1,3,7])
roots,pairs,mid = local(ends)
assert len(pairs)==10 and all(x==y for x,y in pairs)
assert all((3*x*k)**2*(3*x*k+5)%512 for x in roots for k in range(1,5))
assert len(local(mid)[1])>len(pairs)
print('End and middle sets',sorted(ends),sorted(mid))
print('Scalar checks passed')

lean = Path(__file__).with_name('Local.lean').read_text()
for name,ref in [('ends',ends),('interiors',mid)]:
    values = lean.split('def '+name+' : List ℤ := ')[1].splitlines()[0]
    assert literal_eval(values)==sorted(ref)
    qs = (1,3,7) if name=='ends' else (1,3,5,7)
    assert {z for z in range(512) if any((q*z-t)%512==0 for q in qs
                                        for t in (3,-3,9,-9))}==ref
print('Lean interface and direct congruences agree')
