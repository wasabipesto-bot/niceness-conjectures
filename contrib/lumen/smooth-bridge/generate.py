"""Contributor: Lumen, model GPT-6. Certified unit frequency list."""
from math import gcd, isqrt
from fractions import Fraction as F

S = 10**10
def hi(x):
    return 1+isqrt((x*S*S)//1)

def unit(i,j,m,E):
    T = (E-5)//2
    assert T>=F('.04439')*m
    floor = hi(F(m,T*T))
    top = 2*F(m+1,T)-F(1,2)
    D = 1
    levels = []
    breaks = sorted([2**a for a in range(1,i+1)]+[3**a for a in range(1,j+1)])
    for r in breaks:
        if r>=T:
            break
        v = hi((1+F(r*r,4*T*T))**2/r)
        if v<=floor:
            break
        D *= 2 if r%2==0 else 3
        w = min(top,4*F((T+D)*(m+1),m*T)-F(1,2))
        levels.append((v,m if w==top else D,w))
        if w==top:
            break
    levels.append((floor,m,top))
    cost = floor*top
    for (v,D,w),(p,_,_) in list(zip(levels,levels[1:]))[::-1]:
        if cost+(v-p)*w>=F('.499')*S:
            gamma = p+(F('.499')*S-cost)//w
            break
        cost+=(v-p)*w
    else:
        raise AssertionError
    assert gamma>floor and F(8,m**3)<F('.001')
    # Recompute with gamma and check every smooth denominator separately.
    cost = floor*top
    weights = []
    for (v,D,w),(p,_,_) in zip(levels,levels[1:]):
        w1 = min(top,4*F((T+D)*(m+1),m*T)-F(1,2))
        assert w==w1
        c = min(gamma,v)-min(gamma,p)
        assert c>=0
        weights.append((D,c))
        cost += c*w
    assert cost<=F('.499')*S
    tab = {}
    for r in [2**a*3**b for a in range(i+1) for b in range(j+1)]:
        bound = floor if r>=T else hi((1+F(r*r,4*T*T))**2/r)
        assert min(bound,gamma)<=floor+sum(c for D,c in weights if D%r==0)
        if bound<gamma:
            continue
        # m theta <= r^.75 m / (3.14 T sqrt(gamma/S)).
        assert r**3*S**2*50**4 < T**4*gamma**2
        t = 1+isqrt(isqrt((F(r**3*S**2*m**4,gamma**2*T**4)/F('3.14')**4)//1))
        assert t**4*F('3.14')**4*T**4*gamma**2>r**3*S**2*m**4
        for p in range(1,2*r):
            if gcd(p,r)!=1:
                continue
            q = p if r%2 else 2*p
            u = t if r%2 else 2*t
            # If a reflection is cheap use it. Otherwise keep the entry.
            if q%3 and q%2 and 2*27**2*u*q<=m and m//27+3*q*27<=E-6:
                continue
            if q%3 and q%4==2 and r%2==0 and 6*3**2*u*q<=m and m//12+4*q*3<=E-6:
                continue
            key = q,int(r%2==0)
            tab[key] = max(tab.get(key,0),u)
    return [(q,odd,t) for (q,odd),t in sorted(tab.items())]

def bases():
    for i in range(3,54):
        for j in range(3,35):
            m = 2**i*3**j
            if 16000000<m<10**16:
                yield (m,i,j)

if __name__=='__main__':
    rows = sorted(bases())
    assert len(rows)==591 and 2**54>10**16 and 3**35>10**16
    for m,i,j in rows:
        E = (888*m+9999)//10000
        tab = unit(i,j,m,E)
        brute = (sum(t for _,_,t in tab) > m)
        if brute:
            assert m < 2*10**8
        print(i,j,-1 if brute else len(tab))
        if not brute:
            for row in tab:
                print(*row)
