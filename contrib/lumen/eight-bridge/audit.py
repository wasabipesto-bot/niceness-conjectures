"""Rational checks of the estimates in PROOF.md, issue 43."""
from fractions import Fraction as F
from math import factorial, comb, gcd
from itertools import product

P = 2_000_000
m = 8*P
b = m+1
lo, hi = F('3.1415926'), F('3.1415927')
pi = F('3.14')
T = F('.29968')
B = F('26.7')
tiny = F('.000001')
edge = F(8,b**3)

def atan_inv(n,j):
    return sum(F((-1)**k,n**(2*k+1)*(2*k+1)) for k in range(j+1))

# Machin's identity, then alternating sine series on [0,pi/2].
assert lo < 16*atan_inv(5,7)-4*atan_inv(239,2)
assert hi > 16*atan_inv(5,8)-4*atan_inv(239,3)

def sine(x,j=6):
    return sum((-1)**k*x**(2*k+1)/factorial(2*k+1) for k in range(j+1))

assert sine(lo/1000,1) > pi/1000
assert 6216**4*8**11 < P**4
assert 1029 < F('.0006')*P
assert T < (F('.5994')-F(7,P))/2 and F(b,P) < B*T
assert 2*B**2/4000+edge < F('.357')
assert 1414**2 < P
w = [F(i,1000) for i in (0,999,988,960,910,835,738,624,501,377,263,166,91,41,13,2)]
for j in range(1,16):
    a = F(min(j%8,8-j%8),8)
    s = sine(hi*a)/lo if j<=8 else -sine(lo*a,7)/hi
    assert (2-F(j,8)+s)/2+F(2,b) < w[j], j
W = sum(w)
assert W == F('7.508') and F('.357')+W*F('.019') < F('.5')
assert 8**3 < (2*T*P/1000)**4*F('.019')**2
assert B**4*8**3 < (300*pi)**4*F('.019')**2
assert (F('.5')-F(15*300,m))/15 > F('.03')
assert sine(lo*F('.03'),1) > F('.09') and 23/(T*P*F('.09'))**2 < F(1,10**8)
assert 23**2 > 8**3
inactive = 15*F(1,10**8)
assert lo**2/6-hi**4/480 > F('1.43')
assert F('.32')-F('1.16')*F('.128')+F('-.6032')/2+F('.54')/4 > 0
# For |i| >= 61 the scaled argument is at least |i|-1 here
# for moderate i only. Use the uniform ratio (m/b)(|i|-.5)/(|i|-1).
u = F(m,b)
assert u*F('60.5') > 60
assert 2/(lo*(4*u**2-F(1,60**2))) < F('.16')
assert 1/(2*lo*u*(u**2-F(1,60**2))*60) < F('.16')
extra = hi*121*F('60.5')/b + F('.32')*(F(1,60**2)+F(1,60))
assert F('.708')**2 > F('.5')
for a,d,cost in ((F('1.16'),F('1.17'),F('.179')),(4/lo,F('1.282'),F('.196'))):
    assert a+extra < d
    assert F('.854')*d*B**2/4000+edge < cost

rows = [(1,1,69,3130,6,99),(1,71,175,540,4,34),
        (3,1,107,909,4,52),(3,109,173,177,4,21),
        (5,1,147,429,4,29),(7,1,157,228,4,20)]
cr = {2:F('.708'),4:F('.501'),8:F('.354')}
assert all(r*c*c>=1 for r,c in cr.items())
def envelope(q,t):
    return sum(w[j]*cr[8//gcd(8,j)]*min(1,(F('68.1')*q/(j*t))**2)
               for j in range(q,16,q) if j!=8)

assert 8*B/pi < F('68.1') and B/pi < F('8.52')
assert F(15*300,8*m) < F(1,1000)
assert 448*W/(T*P)**2+inactive < tiny
assert F('.357')+F('.142')+tiny < F('.5')
assert F(15*100,8*b) < F('.005') and 6/(F('.12')*T*P) < F('.001')
assert F('.357')+W*F('.001')+tiny < F('.5')
assert (1-(B/(pi*100))**2)/2 > F('.49')
assert 1/(2*pi*(1-F(1,9))) < F('.18')
for q in range(1,16,2):
    sub = [row for row in rows if row[0]==q]
    upper = -1
    for _,start,end,c,J,V in sub:
        assert start==upper+2 and envelope(q,start) < F(c,1000), (q,start)
        upper = end
        assert q*q*V**3+J**3*end**2 < P
        cost = F('1.17')*(F('8.52')/V)**2+F('.36')*(F(1,(J-1)**3)+F(1,2*(J-1)**2))
        assert F('.179')+F(c,1000)*cost+2*tiny < F('.245'), q
    assert envelope(q,upper+2) < F('.142'), q
assert F('.357')+w[8]*(B/(pi*17))**2+tiny < F('.5')
assert 180**3+35**3*15**2 < m
assert 8000+5 < F(m,100) and F('.051')*m < F('.5994')*P-6
assert F('1.282')*(B/(pi*180))**2 < F('.003')
assert 2/(pi*(4-F(1,35**2))) < F('.16')
assert F('.32')*(F(1,35**2)+F(1,35)) < F('.010')
assert 2/hi-F('.013') > F('.623')
assert 2/(3*pi)+F('.013')+2*hi/b < F('.227')
assert F('.196')+w[8]*F('.227')+tiny < F('.623')/2
print('Odd estimates including all six envelope rows passed')

# Middle and end bounds.
assert F('.4')-F(5,2*P) > F('.3999')
assert 2*B/(F('.3999')*1414)+edge < F('.095')
assert 2*B/(T*1414)+edge < F('.127')
assert F('.127')+W*F('.049') < F('.5')
assert 1 < F('.049')*(2*T*P/1000)**2
assert 64 < F('.049')*(40*pi*T)**2
assert F(15*40,m) < F('.001') and (1-F(15*40,m))/15 > F('.06')
assert 1/(2*F('.06')*T*P)**2 < F(1,10**8)
assert sum(F(1,i*i) for i in range(1,16)) < F('1.65')
assert F('.127')+F('1.65')*(F('8.52')/18)**2+tiny < F('.5')
assert max(F('.095')+w[9],F('.127')+w[10])+tiny < F('.5')
assert 2*(F('.5994')*P-7)-324 > P
assert 17*4*9*10 < P//2 and 4*9 > F(b,m)*(8+18)
assert sine(hi*(1-2*T)) < F('.96') and sine(hi*F('.3')) < F('.81')
assert (F('.96')/(2*pi*T))**2 < F('.265')
assert F('.127')+w[2]*F('.265')+sum(w[2*i]*(F('8.52')/(16*i))**2
        for i in range(2,8))+tiny < F('.5')
assert F('.127')+w[8]*(F('.81')/(pi*T))**2+tiny < F('.5')
ends = set()
for Q,parity in product((2,4,6),(1,0)):
    ts = {t for t in range(1,16) if gcd(Q,t)==gcd(Q,8)
          and any((Q*y**3-t)%8==0 for y in range(parity,8,2))}
    assert ts==({2:{2,6,10,14},4:{4,12},6:{2,10,14}}[Q] if parity else {8})
    for t in ts:
        a = F(t,Q)
        assert (3*a).denominator==1 and 3*a<=21 and a.numerator%2==parity
        ends.add((a,Q,parity))
assert 3*17+2*21*7==345
assert max(345**2+9*21**2*49,345**2*7+3*21*345*49)<P
cubes = {F(i,j)**3 for i in range(1,8) for j in range(1,8)}
for (a,q,r),(c,s,p),sign in product(ends,ends,(-1,1)):
    if c/a not in cubes:
        continue
    assert a==c and p==r
    if p==0 or abs(((3*sign-2)*a).numerator)>17:
        continue
    if q==s and q in (2,6) and sign==1:
        continue
    if q==s==2:
        assert a in (1,3)
    else:
        assert (a==F(1,3) and q==s==6) or (a in (1,3) and 4 in (q,s))
print('Even and middle estimates, end list and pair exclusions passed')

assert F(3,2)+F(comb(16,8),4**8) < F('1.698')
assert 9*F('.04')/2 < 1
assert 10*55**3 < P and 3*700**2 < P and 700 < F(2*P,1000)
smin = F('.399')
def error(r,j):
    return (2/(pi*smin*j))**2+4/(pi**2*r*smin*j**2)
for d in (F('.5994'),F('.8')):
    assert F('.79979')-d/2 > smin and F('.0002')*P > 7
    for q,v,h,r,a in ((3,1,F('.07'),F('.28'),F('.708')),
                      (2,6,F('.04'),F('.41'),F('.582')),
                      (2,2,F('.0375'),d/2-F('.1501'),1-d/2+F('.15')+F(6,P))):
        assert (d-2*q*h)*P-7 > q
        D = v*h
        offset = max(0,(4-d*v)/(2*q)+D+F(7*v,2*q*P))+F(v,P)
        assert max(2*D,offset+D) <= a and (1-a)*2*P-8 > 2*r*P
        assert F(4,P) < F('.00001')
        if v!=2:
            ml = F('.13') if v==1 else F('.20')
            assert (r-F(1,P))/2-error(r-F(1,P),55)>ml
            assert (h-F('.00001'))*smin*ml*1414/2 > 1
        else:
            assert error(r-F(1,P),700) < F('.0001')
            assert (F('.79979')-d/2)*(d/2-F('.15011')) > F('.0747')
margin = F('.03749')*(F('.0747')/2-F('.0001'))*1414/2
assert F(849,875) < margin < 1
assert F(6,P)+F(4,1414) < F('.003')
assert F(32,1414)+F(58,P) < F('.023') < F('.04')-F(1,P)
assert 16*F(99,100)**2 > 2 and F(4,1414)+F(9,P) < F('.5994')
for low,eps in product((True,False),(-1,1)):
    for t in ((54,59) if low==(eps==1) else (10,14)):
        z = (F(3 if low else 1,4)+F(t,200))%1
        lower, upper = (F('.019'),F('.4')) if eps==1 else (F('.519'),F('.9'))
        assert lower+F(4,P) < z < upper-F(4,P)
print('Arcs and count passed, tight sufficient ratio',margin,'against',F(849,875))
