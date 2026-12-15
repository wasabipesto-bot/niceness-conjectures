"""Exact constants and the two finite tables, issue 47."""
from fractions import Fraction as F
from math import gcd, factorial

m = 3**19
a = F('.04439')
T = a*m
B = F(m+1,m)
pi = F('3.14')
edges = F(8,m**3)
assert F(889,10000)<F(1,9)
assert F(888,10000)+F(1,9)+F(4,3**16)<F(1,5)
assert a <= (F('.0888')-F(6,m))/2 and 2*B/a<F('45.1')
assert B<F('1.001') and 5*B<6
assert 4*(F('1.5')+B/4)<F('7.1')
assert F(1,27)+F(4*162*27+6,m)<F('.0888')
assert F(2,27)+F(2*54*729+6,m)<F('.0888')
assert F('7.1')*800*162*27**2 < m
assert 54*B<F('54.01') and F('7.1')*16*27*F('54.01')*6900<m
assert F('7.1')*27*235*53*16<m
assert F(54*6900,m)*B<1

def small(r,gamma,lim):
    assert r**3 < (2*T/1000)**4*gamma**2
    assert r**3 < (lim*pi*a)**4*gamma**2

def large(r,gamma):
    assert r<T and (1+F(r*r,4*T*T))**2 < r*gamma**2
    assert F(m,T*T)<gamma**2

def mass(d,g,c):
    return 2*c*(g+d*3**10/T)*B-F('.5')

small(81,F('.0642'),800)
small(729,F('.0214'),6900)
large(243,F('.0642'))
large(2187,F('.0214'))
large(3**11,F('.00238'))
assert mass(1,1,3)<F('5.51') and mass(27,9,1)<F('17.57')
assert F('5.51')*F('.0642')+F('45.1')*F('.00238')+edges<F('.462')
assert F('17.57')*(F('.0214')-F('.00238'))+F('45.1')*F('.00238')+edges<F('.45')
small(1,F('.038'),40)
small(1,F('.00094'),235)
assert F('.45')+53*F('.00094')<F('.5')
assert 1/(a*pi)<F('7.18')
assert F(53*235,m)<F('.001')
assert (F(1,27)-F(53*235,m))/53>F('.00069')
assert 53/(2*T*F('.00069'))**2<F('.000001')
assert sum(F(1,i*i) for i in range(1,54))<F('1.65')
assert F('.45')+F('1.65')*(F('7.18')/45)**2+F('.000001')<F('.5')
assert F(54*3**9*14,m)<F(1,54)
assert (3**9)**3 < (F('.0042')*(2*T/(54*53))**2)**2
large(3**10,F('.0042'))
assert F('.0042')*F('45.1')+edges+F('.000001')<F('.2')
print('Analytic margins passed')

def invtan(n,j):
    return sum(F((-1)**i,n**(2*i+1)*(2*i+1)) for i in range(j+1))

lo,hi = F('3.1415926'),F('3.1415927')
assert 16*invtan(5,7)-4*invtan(239,2)>lo
assert 16*invtan(5,8)-4*invtan(239,3)<hi

def sine(x,j):
    return sum((-1)**k*x**(2*k+1)/factorial(2*k+1) for k in range(j+1))

assert sine(lo/1000,1)>pi/1000

def weight(z):
    a = min(z%1,1-z%1)
    s = sine(a*hi,6)/lo if z<=1 else -sine(a*lo,7)/hi
    return min(1,(2-z+s)/2+F(2,m))

slopes = set()
table = {}
for G in (1,3,9):
    for q in range(1,2*G):
        for t in range(1,15):
            if gcd(q,3*t)>1 or t%3==0:
                continue
            cost = sum(weight(F(i*q,G))*min(1,(F('7.18')*G/(27*i*t))**2)
                       for i in range(1,(2*G-1)//q+1))
            if cost>=F('.3'):
                table.setdefault((G,q),[]).append(t)
                slopes.update(sign*t*pow(q,-1,243)%243 for sign in (-1,1))
print(table)
assert table=={(3,1):[1],(3,2):[1],(9,1):[1,2,4,5],(9,2):[1,5],
               (9,4):[1],(9,5):[1,2,4],(9,7):[1,2],(9,8):[1],(9,10):[1]}
assert sorted(slopes)==[1,2,4,5,35,49,61,73,91,97,98,104,119,121,
                        122,124,139,145,146,152,170,182,194,208,238,239,241,242]
def middle(a,c):
    return ((3*c-2*a)*a*a)%243
roots = [u for u in range(81) if u**3%243 in slopes]
assert roots==[1,16,25,31,40,41,50,56,65,80]
pairs = [(u,v) for u in roots for v in roots if (u-v)%3==0 and (u-v)%9]
first = [(u,v) for u,v in pairs if middle(u,v) in slopes]
assert not any(middle(v,u) in slopes for u,v in first)
print('Local pairs before middle tests, after one, after both',len(pairs),len(first),0)
