"""Contributor: Lumen, model GPT-6. Exact margins and local obstruction for #51."""
from fractions import Fraction as F
from math import gcd, factorial

m = 4*3**19
B = F(m+1,m)
s,a,l = map(F,('.03499','.04439','.06499'))
pi = F('3.14')
assert F('.0888')+F(1,9)+F(4,4*3**14)<F(1,5)
assert F(6,m)<F('.00002')
assert 4*(F('1.5')+B/4)<F('7.1') and 5*B<6
edge = F(8,m**3)
def short(d,D,q,t):
    assert D>=4 or D==2 and q==2
    assert F('7.1')*d*D**2*q*t < m
    assert F(1,108 if d==27 else 36)+F(4*q*D+6,m)<F('.0888' if d==27 else '.07')

def invert(r,width,level,u):
    # Assumes |U| >= level. First show theta < .001, then m theta < u.
    assert r**3 < (width*m*F('.002'))**4*level**2
    assert r**3 < (u*width*pi)**4*level**2

def tail(r,d,width,level):
    assert r<width*m
    assert (1+F(r**2,4*(width*m)**2))**2 < r*level**2
    assert m < d*(width*m)**2*level**2

for d in (1,4):
    tail(243,d,s,F('.0642'))
invert(81,s,F('.0642'),971)
invert(162,s,F('.0642'),1632)
short(1,36,162,971)
short(1,9,648,3264)
short(4,9,648,971)
tail(2187,27,a,F('.0214'))
for D,r,u in ((4,729,6900),(1,1458,11600)):
    invert(r,a,F('.0214'),u)
    q = 54*r*(1 if D==4 else 2)
    t = u*(1 if D==4 else 2)
    assert F(9,108)+F(2*q*D+6,m)<F('.0888')
    assert 2*D*27*B*t<m
    short(27,2,2,2*D*27*B*t)

def cost(d,g,width,U,total,rows,limit):
    assert 2*B/width<F(total)
    previous = F(U)
    bound = edge
    for k,mass,sup in rows:
        K = (108 if d==27 else 4)*3**k
        assert m%K==0 and K%d==0 and K%g==0
        assert 2*(3 if g==1 else 1)*(g+K/(width*m))*B-F('.5')<F(mass)
        tail(3**(k+1),d,width,F(sup))
        assert previous>F(sup)
        bound += (previous-F(sup))*F(mass)
        previous = F(sup)
    bound += previous*F(total)
    assert bound<F(limit)
    print('d',d,'off-grid plus edge below',limit)
cost(1,1,s,'.0642','57.2',[(11,'5.527','.001372')],'.427')
cost(4,4,s,'.0642','57.2',[(9,'7.501','.004116'),(12,'7.527','.000793'),
                          (15,'8.206','.000210')],'.493')
cost(27,9,a,'.0214','45.1',[(10,'17.562','.00238')],'.45')
assert F('.493')+7*F('.001')<=F('.5')
assert F('.45')+215*F('.00023')<F('.5')
invert(4,s,F('.001'),815)
invert(1,s,F('.001'),292)
invert(4,a,F('.00023'),1350)
short(1,36,14,1630)
short(4,9,7,292)
short(27,4,430,2700)

def small(r,width,level,sin_min):
    assert r**3 < (width*m*sin_min)**4*level**2
# Second pass for I, II
g = F('.0014')
assert max(u*3**k for u in (1,2,4) for k in range(13) if u*3**k<520000)==354294
assert 2*354294*1630<F('.3')*m and 8*520000*292<F('.3')*m
tail(520000,1,s,g)
small(520000,s,g,F(2,5*6))
invert(1,s,g,250)
assert F(2*250,m)<F('.001')
# Grid and second pass for III
assert 215*2700*4*430<m and F(215*2700,m)<F('.001')
assert F(215*8,1)/(a*m/(2*430))**2 < F('.000001')
assert 215*48/(s*m)**2 + edge < F('.000001')
assert 1/(a*pi)<F('7.18')
assert sum(F(1,n*n) for n in range(1,11))+F(1,10)<F('1.65')
assert F('.45')+F('1.65')*(F('57.44')/340)**2+F('.000002')<F('.5')
assert max(u*3**k for u in (1,2,4) for k in range(11) if u*3**k<3**10)==39366
assert 54*39366*340<F('.25')*m
tail(3**10,27,a,F('.0042'))
small(39366,a,F('.0042'),F(1,2*430))
assert F('.0042')*F('45.1')+F('.000002')<F('.20')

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
    s = (F(1) if v==F(1,2) else sine(v*hi,6))/lo if z<=1 else -sine(v*lo,7)/hi
    return min(1,(2-z+s)/2+F(2,m))

w3,w6 = weight(F(3,4)),weight(F(6,4))
assert w3<F('.738') and w6<F('.091')
w3,w6 = F('.738'),F('.091')
assert 2*F('.708')**2>1
assert 2*B/F('.04999')<F('40.1') and 2*B/l<F(31)
assert g*F('40.1')+F('.000002')<F('.057')
assert g*31+F('.000002')<F('.044')
assert w3/2+F('.708')*w6+F('.057')<F('.5')
assert w3/(s*pi*12)**2+w6/(s*pi*24)**2+F('.057')<F('.5')
assert sine(hi*F('.39'),6)<F('.945') and sine(hi*(1-l*12),6)<F('.65')
assert w3*(F('.945')/(l*pi*6))**2+w6*(F('.65')/(l*pi*12))**2+F('.044')<F('.5')
assert w3/(l*pi*12)**2+w6+F('.044')<F('.5')
assert 4*3**8*430 < m
print('Analytic margins passed')

# The decision uses the unreduced parity shift, even when j is even.
M = 3**8
w = {j:weight(F(j,108)) for j in range(1,216)}
c = {1:F(1),2:F('.708'),4:F('.5')}
def table(cutoff,require_gcd):
    survive = []
    slopes = set()
    for q in range(3,431,3):
        active = []
        for j in range(1,216):
            r = 4//gcd(j,4)
            if (j*r+2*q*(r>1))%(4*q)==0:
                assert j%(q//gcd(2,q))==0
                active.append((j,w[j]*c[r]))
        if not active:
            continue
        g = gcd(q,3**6)
        for t in range(g,341,g):
            if t//g%3==0 or (require_gcd and gcd(q,t)!=gcd(q,m)):
                continue
            cost = sum(wj*min(1,(F('7.18')*4*q/(j*t))**2) for j,wj in active)
            if cost<cutoff:
                # Every later t at this q has a smaller envelope.
                break
            survive.append((q,t))
            slopes.update(sign*(t//g)*pow(q//g,-1,M)%M for sign in (1,-1))
    print('Retained (q,|t|)',len(survive),'residues',len(slopes))
    def middle(a,b):
        return (3*b-2*a)*a*a%M
    roots = [a for a in range(M//3) if a**3%M in slopes]
    pairs = [(a,b) for a in roots for b in roots if (a-b)%3==0 and (a-b)%9]
    one = [(a,b) for a,b in pairs if middle(a,b) in slopes]
    both = [(a,b) for a,b in one if middle(b,a) in slopes]
    print('Roots',len(roots),'pairs before and after each cut',len(pairs),len(one),len(both))
    return survive,slopes,both

survive,slopes,both = table(F('.30'),True)
assert not both

# Interface to the kernel-checked local obstruction.
from pathlib import Path
import re
lean = Path(__file__).with_name('Local.lean').read_text()
bits = re.findall(r'0x[0-9a-f]+',lean)
assert len(bits)==1 and int(bits[0],16)==sum(1<<i for i in slopes)
rows = lean.split('def rows : List Row := ')[1].split('def valid')[0].strip()
from ast import literal_eval
assert [(q,t) for q,t,_,_,_ in literal_eval(rows)]==survive
print('Lean row and residue tables agree')

print('Negative control without the gcd condition')
assert len(table(F('.30'),False)[2])==40
print('Negative control with a weaker cost cutoff')
assert len(table(F('.20'),True)[2])==16
