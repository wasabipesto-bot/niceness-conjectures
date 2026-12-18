"""Contributor: Lumen, model GPT-6. Direct digit controls, measurements only."""
from math import gcd
from random import Random
from subprocess import check_output
from sys import argv

M = 16_000_000
rng = Random(93)
rows = []
for Z in (1,-1,2,-2):
    for h in range(1,232 if abs(Z)==1 else 160):
        if h<=9 and abs(Z)==1:
            continue
        # Construct actual N by aligning residues with the near and far ends.
        stride = h*Z*Z
        options = []
        for t in range(stride):
            x = Z+t
            if gcd(x,h)>1 or gcd(Z,t)>1:
                continue
            if h>(100 if abs(Z)==1 else 64) and (x*x+x*Z+Z*Z)%h:
                continue
            if h>1 and (2*Z+t)%h==0:
                continue
            options.append(t)
        if not options:
            continue
        for j in range(16):
            a = rng.randrange(1,h) if h>1 else int(Z<0)
            if h>1:
                while gcd(a,h)>1:
                    a = rng.randrange(1,h)
            if h==1:
                t = rng.choice([1,3])
            else:
                t = rng.choice(options)*pow(a,-1,h)%h
                if gcd(t,Z)>1:
                    t += h
            first = (M+h-1)//h
            last = (10**9-1)//h
            first += (t-first)%stride
            last -= (last-t)%stride
            N = first if j%3==0 else last if j%3==1 else rng.randrange(first,last+1,stride)
            m,x = h*N,Z+a*N
            assert M<=m<10**9 and 1<=x<m and gcd(x,m)==1
            assert h==1 or (x*x-Z*Z)%m
            assert h<=(100 if abs(Z)==1 else 64) or (x**3-Z**3)%m==0
            for eps in (-1,1):
                rows.append((h,Z,a,N,eps))

data = ''.join('%d %d %d %d %d\n'%row for row in rows)
out = check_output([argv[1]],input=data,text=True).splitlines()
assert len(out)==len(rows)
longer = shifted = 0
for (h,Z,a,N,eps),line in zip(rows,out):
    k,u,n = map(int,line.split())
    longer += abs(k)>250
    shifted += n!=0
    m,x = h*N,Z+a*N
    E,b = (m+9)//10,m+1
    R = pow(x*x,-1,m)
    assert (Z*Z*R-1-u*N)%(Z*Z*m)==0
    assert (2<=k<=E-5 if eps>0 else -E<=k<=-1)
    # Direct b-power digit. Try both nearest lifts independently.
    raw = x**3*pow(b,k,m**3)%m**3
    digit = b*raw//m**3
    q = (raw-eps*x*x*m)//(m*m)
    for lift in (q,q+1):
        addr = R*lift%m
        if not 7<=addr or 10*(addr+7)>m:
            continue
        square = b*(eps*x*x*pow(b,eps*addr,m*m)%(m*m))//(m*m)
        if digit==square:
            break
    else:
        raise AssertionError((h,Z,a,N,eps,k))
print('actual matches, nonzero shifts, |k|>250',len(rows),shifted,longer)
