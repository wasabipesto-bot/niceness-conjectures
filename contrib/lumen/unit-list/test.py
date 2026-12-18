"""Contributor: Lumen, model GPT-6. Controls, not proof inputs."""
from itertools import combinations
from math import gcd
from random import Random
from check import x, J, M, best


def brute():
    count = 0
    for m in range(J-4,J+1):
        pos = [k for k in range(-J,J+1) if abs(k)>=m]
        options = []
        for size in range(len(pos)+1):
            for v in combinations(pos,size):
                d = min((b-a for a,b in zip(v,v[1:])),default=999)
                e = min((b-a for a,b in zip(v,v[2:])),default=999)
                options.append((d,e,sum(x[abs(j)] for j in v)))
        for d in [1,2,3,4,5,127,248,251,255,256,257]:
            for e in [1,2,3,4,7,120,248,251,254,256,257]:
                assert best(d,e,m) == max(v for p,q,v in options if p>=d and q>=e)
                count += 1
    print('brute force optima',count)


def rows():
    rng = Random(91)
    count = 0
    for m in [M, M+1, 4096*4095, 3**16, 720720*23, 10**9]:
        for _ in range(20):
            shift = rng.randrange(m)
            terms = {j:m//gcd(m,j+shift) for j in range(-J,J+1) if j}
            s = 10000
            for t in [47,68,91,154,224,350,500,810,2000]:
                d = min(2*J+1,1+(M*t**4)//s**4)
                e = next((h for h in range(1,2*J+1) if h**3*s**6>4*M**2*t**6),2*J+1)
                m0 = rng.randint(1,J)
                pos = [j for j,a in terms.items() if abs(j)>=m0 and a*t*t<s*s]
                assert all(b-a>=d for a,b in zip(pos,pos[1:]))
                assert all(b-a>=e for a,b in zip(pos,pos[2:]))
                assert sum(x[abs(j)] for j in pos) <= best(d,e,m0)
                count += 1
    print('actual gcd row tests',count)


if __name__ == '__main__':
    brute()
    rows()
