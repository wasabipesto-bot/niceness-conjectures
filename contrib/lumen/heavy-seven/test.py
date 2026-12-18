# Contributor: Lumen, model GPT-6
"""Exact author tests for the square addresses and mixed-segment lifts."""
from collections import Counter
from itertools import product
from math import gcd

count = Counter()


def digits(i):
    P = 2**i
    m = 7*P
    result = []
    for e in (1,-1):
        y = pow(e*pow(7,-1,P),pow(3,-1,P//2),P)
        x = 7*y
        assert 0 < x < m and gcd(x*x,m) == 7
        assert (x**3-49*e) % (7*m) == 0
        result.append(x)
    assert sum(result) == m
    if i <= 12:
        direct = [x for x in range(7,m,14) if x**3 % (7*m) in (49,7*m-49)]
        assert sorted(result) == direct
    return result


def word(b,a,c,u,v):
    return (a*b**(u+v)+(c-a)*b**v-c)//(b-1)


def interior(m,a,c,u,v):
    terms = [(u+v,a),(v,c-a),(0,-c)]
    Y = Counter()
    for (i,x),(j,y),(k,z) in product(terms,repeat=3):
        Y[i+j+k] += x*y*z
    Z = [(f,z) for f,z in Y.items() if f>v]
    X = sum(z for f,z in Z)
    W = sum(f*z for f,z in Z)
    assert min(f for f,z in Z) == v+min(u,v)
    assert X == 3*a*c*c-2*c**3
    assert (X-5*a**3) % (7*m) == 0 and gcd(X,m)==7
    assert all(z%7==0 for f,z in Z)

    def phase(k):
        assert v+4 <= k < v+min(u,v)
        r = X + m*(W-(k+1)*X) + m*m*sum(
            z*(f-k-1)*(f-k-2)//2 for f,z in Z)
        assert r % m**3 == sum(z*pow(m+1,f-k-1,m**3) for f,z in Z)%m**3
        return r
    return X,phase


def cube(m,x):
    def phase(k):
        return x**3 * (1+m*k+m*m*(k*(k-1)//2))
    return x**3,phase


def square(m,x,side,p):
    # p is the address. Physical high digit p+1 after the point
    # or low digit p-1 from the bottom, numbered from zero.
    b = m+1
    return b*((side*x*x*pow(b,side*p,m*m))%(m*m))//(m*m)


def small():
    for i in range(7,11):
        m = 7*2**i
        b = m+1
        L = (m+5)//5
        for a in digits(i):
            c = m-a
            for u in (L//2-1,L-L//2+1):
                v = L-u
                n = word(b,a,c,u,v)
                X,phase = interior(m,a,c,u,v)
                power = n**3//b**(v+4)
                for k in range(v+4,v+min(u,v)):
                    assert b*(phase(k)%m**3)//m**3 == power%b
                    power //= b
                    count['direct mixed'] += 1
                for side,x,w in [(1,a,u),(-1,c,v)]:
                    for p in range(3,w-4):
                        pos = 2*L-1-p if side>0 else p-1
                        assert square(m,x,side,p) == n**2//b**pos%b
                        count['direct square'] += 1


def check(m,lo,hi,q,g,sq,sign,X,phase,delta,kind):
    # Remainders in units of 1/m². Work on k=0 mod q in the
    # trimmed window, reaching the next multiple modulo g.
    b = m+1
    s = sq*sq%m
    assert gcd(s,m) == g
    M = m//g
    R = pow(s//g,-1,M)
    k = ((lo+(m+999)//1000+q-1)//q)*q
    D = g*m*m
    start = phase(k)-sign*sq*sq*m
    direction = 1 if delta>0 else -1
    step = abs(delta)*m*q
    t = ((-direction*start)%D+step-1)//step
    k += t*q
    assert k+(m//100000)*q <= hi and gcd(X,m)==7 and gcd(R*X,m)==7
    val = direction*((direction*start+t*step)%D)
    assert 0 <= direction*val < step
    for idx in range(512):
        j = idx*(m//100000)//512
        r = phase(k+q*j)
        w = val+delta*m*q*j
        h,rem = divmod(r-sign*sq*sq*m-w,D)
        assert rem == 0
        p = (h*R)%M
        z = b*(r%m**3)//m**3
        zp = (r+sign*s*m*m)%m**3
        good = (3 <= p <= 85*m//1000-4 and
                m**3<=b*zp<(b-1)*m**3 and 0<=zp+m*w<m**3)
        if good:
            assert z == square(m,sq,sign,p)
            count[kind] += 1
            return
    raise AssertionError((m,kind,sq,sign,k))


def large():
    for i in (55,56,57,58,63,71,128,199,512):
        m = 7*2**i
        L = (m+5)//5
        t = (m+9)//10
        for x in digits(i):
            X,phase = cube(m,x)
            e = 1 if X%(7*m)==49 else -1
            for side in (1,-1):
                lo,hi = (2,t-5) if side==1 else (-t,-1)
                for sq in (1,2,m-3,m-6):
                    g = gcd(sq*sq,m)
                    check(m,lo,hi,8,g,sq,-side,X,phase,49*e,'cross '+str(g))
                u = L//2+side
                v = L-u
                Y,inside = interior(m,x,m-x,u,v)
                check(m,v+4,v+min(u,v)-1,1,7,x,1,Y,inside,-245*e,'interior')


if __name__ == '__main__':
    small()
    large()
    print(dict(count))
