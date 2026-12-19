# Contributor: Lumen, model GPT-6
"""Rational checks for #107. Adapted from ../eight-bridge/audit.py."""
from fractions import Fraction as F
from math import factorial, gcd

P = 1_890_000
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
assert P**4 < 6216**4*8**11
assert 1029 < F('.0006')*P
assert T < (F('.5994')-F(7,P))/2 and F(b,P) < B*T
assert 3888**2 < m and 2*B**2/3888+edge < F('.367')
assert 1374**2 < P
w = [F(i,1000) for i in (0,999,988,960,910,835,738,624,501,377,263,166,91,41,13,2)]
for j in range(1,16):
    a = F(min(j%8,8-j%8),8)
    s = sine(hi*a)/lo if j<=8 else -sine(lo*a,7)/hi
    assert (2-F(j,8)+s)/2+F(2,b) < w[j], j
W = sum(w)
assert W == F('7.508') and F('.367')+W*F('.0175') < F('.5')
assert 8**3 < (2*T*P/1000)**4*F('.0175')**2
assert B**4*8**3 < (310*pi)**4*F('.0175')**2
assert (F('.5')-F(15*310,m))/15 > F('.03')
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
for a,d,cost in ((F('1.16'),F('1.17'),F('.184')),(4/lo,F('1.282'),F('.201'))):
    assert a+extra < d
    assert F('.854')*d*B**2/3888+edge < cost

rows = [(1,1,65,3130,6,99),(1,67,143,594,4,80),
        (3,1,101,909,4,51),(3,103,125,198,4,45),
        (5,1,107,429,4,35),(7,1,87,228,4,29),
        (9,1,67,134,4,24)]
cr = {2:F('.708'),4:F('.501'),8:F('.354')}
assert all(r*c*c>=1 for r,c in cr.items())
def envelope(q,t):
    return sum(w[j]*cr[8//gcd(8,j)]*min(1,(F('68.1')*q/(j*t))**2)
               for j in range(q,16,q) if j!=8)

assert 8*B/pi < F('68.1') and B/pi < F('8.52')
assert F(15*310,8*m) < F(1,1000)
assert 448*W/(T*P)**2+inactive < tiny
assert F('.367')+F('.132')+tiny < F('.5')
assert F(15*100,8*b) < F('.005') and 6/(F('.12')*T*P) < F('.001')
assert F('.367')+W*F('.001')+tiny < F('.5')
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
        assert F('.184')+F(c,1000)*cost+2*tiny < F('.245'), q
    assert envelope(q,upper+2) < F('.132'), q
assert F('.367')+w[8]*(B/(pi*17))**2+tiny < F('.5')
assert 180**3+34**3*15**2 < m
assert 8000+5 < F(m,100) and F('.051')*m < F('.5994')*P-6
assert F('1.282')*(B/(pi*180))**2 < F('.003')
assert 2/(pi*(4-F(1,34**2))) < F('.16')
assert F('.16')*B/(34**2)+F('.32')*(F(1,(m//2-1)**2)+F(1,m//2-1)) < F('.004')
assert 2/hi-F('.007') > F('.629')
assert 2/(3*pi)+F('.007')+2*hi/b < F('.220')
assert F('.201')+w[8]*F('.220')+tiny < F('.629')/2
print('Odd estimates including all seven envelope rows passed')

# Even end bounds.
assert 2*B/(T*1374)+edge < F('.130')
assert F('.130')+W*F('.049') < F('.5')
assert 1 < F('.049')*(2*T*P/1000)**2
assert 64 < F('.049')*(40*pi*T)**2
assert F(15*40,m) < F('.001') and (1-F(15*40,m))/15 > F('.06')
assert 1/(2*F('.06')*T*P)**2 < F(1,10**8)
assert sum(F(1,i*i) for i in range(1,16)) < F('1.65')
assert F('.130')+F('1.65')*(F('8.52')/18)**2+tiny < F('.5')
assert F('.130')+w[10]+tiny < F('.5')
assert 2*(F('.5994')*P-7)-324 > P
assert 17*4*9*10 < P//2 and 4*9 > F(b,m)*(8+18)
assert sine(hi*(1-2*T)) < F('.96') and sine(hi*F('.3')) < F('.81')
assert (F('.96')/(2*pi*T))**2 < F('.265')
assert F('.130')+w[2]*F('.265')+sum(w[2*i]*(F('8.52')/(16*i))**2
        for i in range(2,8))+tiny < F('.5')
assert sine(lo/1000,1) > F("3.1415")/1000
assert sine(hi*T)/(F("3.1415")*T) < F('.859')
assert F('.130')+w[8]*F('.859')**2+tiny < F('.5')
rows_even = set()
for q in (2,4,6):
    for t in range(2,16,2):
        if gcd(q,t) != gcd(q,8):
            continue
        if not any((q*y**3-t)%8 == 0 for y in range(8)):
            continue
        if q == 2 and t in (2,6):
            continue
        rows_even.add((q,t))
assert rows_even == {(2,8),(2,10),(2,14),(4,4),(4,8),(4,12),
                     (6,2),(6,8),(6,10),(6,14)}
from pathlib import Path
import re
source = Path(__file__).with_name("verify.cpp").read_text()
section = source.split("rows = ")[1].split(";")[0]
assert sorted(rows_even) == sorted((int(q),int(t)) for q,t in re.findall(r'{(\d+),(\d+)}',section))

# The sweep for the two special digits in E8 §3.4.
assert F(6,P)+F('1.6')/1374 < F('.002')
assert F(4,P)+F('1.6')/1374 < F('.5994')-F(6,P)
assert F('12.8')/1374+F(58,P) < F('.010')
assert 16*(F('.4')-F(1,1374))**2 > 2
assert F('.58')*P+3 < F('.5994')*P
assert F('.01')*P > 10
print("Even estimates, ten rows and short sweep passed")
