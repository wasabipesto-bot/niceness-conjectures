# Contributor: Lumen, model GPT-6
"""Author tests. No search results are used in the proof."""
from math import gcd
from collections import Counter

CLASSES = [(1,27), (1,54), (2,27), (2,54), (3,27)]


def digit(m, X, k):
    # Works for negative positions as well, since b is invertible mod m³.
    b = m+1
    return b*(pow(b,k,m**3)*X % m**3)//m**3


def check(H, R, X, a, e, A):
    m = 9*R*H
    b = m+1
    D = 2*m**3
    C = 216*m*m*H*H
    assert 2*X == 9*m*A+54*e and R*A % 2 == 0
    assert 4096*C <= D
    k = a+(-(3*e*(2*a+2*R-1)+A)*e*pow(6,-1,H))%H
    assert (3*e*(2*k+2*R-1)+A) % H == 0

    def f(i):
        t = k+2*H*i
        return e*b*X*(m*m*t*(t-1)+2*m*t+2)

    w = f(1)-f(0)
    n = ((D//32-w)%D)//C + 1
    for i in range(n,n+33):
        assert i*C <= 2*D
        assert (f(i+1)-f(i)-w-i*C)%D == 0
        if 0 < 8*(f(i)%D) <= D:
            l = k+2*H*i
            assert a <= l < l+2*R and 20*(l+2*R-a) < m
            assert digit(m,X,l) == digit(m,X,l+2*R) == (e*f(i)//D)%b
            return i-n
    raise AssertionError("no hit")


def controls():
    # Literal [C12] windows for the first ceil(m/10) places, by long
    # division for K and b-adic extraction for J (including position 0).
    found = {}
    for R,H in [(2**i,1) for i in range(7,11)]+[(1,p) for p in (127,131,137,139,149)]:
        m = 9*R*H
        b = m+1
        t = (m+9)//10
        for x in range(3,m,3):
            if gcd(x*x,m) != 9:
                continue
            if not any((q*x**3-e*r)%(9*m) == 0 and gcd(q,(q*x**3-e*r)//(9*m)) == 1
                       for q,r in CLASSES for e in (-1,1)):
                continue
            high,low = [],[]
            for p in (2,3):
                d = m**p
                s = x**p
                u = (-1)**p*s
                inv = pow(d,-1,b)
                started = False
                for j in range(t):
                    z,s = divmod(s*b,d)
                    started |= (z != 0)
                    if started and j < t-p-1:
                        high.append(z)
                    z = u*inv % b
                    low.append(z)
                    u = (u-d*z)//b
            for end,seq in [('K',high),('J',low)]:
                if len(seq) == len(set(seq)):
                    found.setdefault(('pure' if H==1 else '9P',end),(m,x))
    print('outside controls (m,x)',found)
    assert found and set(k[1] for k in found) == {'K','J'}


def small():
    counts = Counter()
    for R in (3,4,8,9,12,16,27,36,64,81,108,128):
        for H in (7,11,13,17,19):
            m = 9*R*H
            for x in range(3,m,3):
                if gcd(x*x,m) != 9:
                    continue
                for e in (-1,1):
                    for q,r in CLASSES:
                        A,t = divmod(q*x**3-e*r,9*m)
                        if t or gcd(q,A) != 1:
                            continue
                        assert r == q*27 and (R*(2//q)*A)%2 == 0
                        counts[q,e] += 1
    print('small class instances by Q and sign',sorted(counts.items()))
    assert len(counts) == 4


def trials():
    counts = Counter()
    for H in (7,11,13,49,77,91,703,10559,31883):
        for R in (50000*H, 2**31, 3**21, 2**23*3**12, 3**80):
            m = 9*R*H
            for e in (-1,1):
                for j in range(1,(2 if R%2==0 else 1)*H+1):
                    y = e+(3*R//gcd(R,2))*j
                    if not 0 < y < 3*R*H or (2*y**3-2*e)%(3*R*H):
                        continue
                    X = (3*y)**3
                    A,t = divmod(2*X-54*e,9*m)
                    assert t == 0 and gcd((3*y)**2,m)==9
                    for a in (2,-((m+9)//10),m*m,-m*m-43):
                        delay = check(H,R,X,a,e,A)
                        counts[A%2,e] += 1
                        counts['delay',delay] += 1
    print('position checks by A parity and sign',
          [(k,v) for k,v in counts.items() if k[0]!='delay'])
    print('maximum extra steps',max(j for (k,j) in counts if k=='delay'))
    assert all(counts[u,e] for u in (0,1) for e in (-1,1))


if __name__ == '__main__':
    small()
    controls()
    trials()
