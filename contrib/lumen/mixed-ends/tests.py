"""Direct digit, reflection and local-window controls for issue 49."""
from pathlib import Path
from itertools import product
from random import Random
from math import gcd

rng = Random(49)

def segments():
    ncases = 0
    for e in (4,5,6):
        m = 4*3**e
        b = m+1
        L = (b+4)//5
        for u in (L//2-3,L//2,L//2+4):
            v = L-u
            for mode in range(5):
                a,c = rng.sample([3*z for z in range(1,m//3,2) if z%3],2)
                if mode==1:
                    a = 2
                if mode==2:
                    c = 4
                n = (a*b**L+(c-a)*b**v-c)//m
                for power,sections in (
                    (2,((v,c*(c-2*a)),(max(2*v,L),a*(2*c-a)))),
                    (3,((v,(3*a-2*c)*c*c),(2*L if u>=v else L+2*v,(3*c-2*a)*a*a)))):
                    terms = {0:1}
                    for _j in range(power):
                        r = {}
                        for j,x in terms.items():
                            for k,y in ((0,-c),(v,c-a),(L,a)):
                                r[j+k] = r.get(j+k,0)+x*y
                        terms = r
                    for lo,X in sections:
                        above = [(f,z) for f,z in terms.items() if f>lo]
                        assert sum(z for f,z in above)==X
                        if power==3 and (c if lo==v else a)%2==0:
                            assert sum(f*z for f,z in above)%4==0
                        if X%m==0:
                            continue
                        for k in (lo+4,lo+min(u,v)//2,lo+min(u,v)-1):
                            assert all(f>k for f,z in above)
                            num = 0
                            for f,z in above:
                                j = f-k-1
                                num += z*(1+m*j+m*m*(j*(j-1)//2))
                            assert b*(num%m**power)//m**power==n**power//b**k%b
                            ncases += 1
    print('Interior digits against integer powers',ncases)


def controls():
    # Long examples outside this row of the mixed family.
    path = Path(__file__).resolve().parents[3]/'PUSH24/XII11/data/elines_1001_1e6.txt'
    count = 0
    residues = set()
    for line in path.read_text().splitlines():
        _,b,x,side,length = line.split()
        m,x,length = int(b)-1,int(x),int(length)
        r = m
        for p in (2,3):
            while r%p==0:
                r //= p
        if r!=1 or m%6:
            continue
        assert m%8!=4
        residues.add((x**3+m//2)%m-m//2)
        seen = set()
        for i in range(2,length-4):
            low = side=='J'
            k = -i if low else i
            y = (m+1)*((x**3*pow(m+1,k,m**3))%m**3)//m**3
            p = -i-1 if low else i-1
            z = (m+1)*(((-1 if low else 1)*x*x*pow(m+1,p,m*m))%(m*m))//(m*m)
            assert y!=z and y not in seen and z not in seen
            seen.update((y,z))
        count += 1
    assert residues=={-27,27,9}
    print('Mixed positive controls',count,'residues',sorted(residues))

def walls():
    tested = 0
    covered = set()
    for j,eta,sgn,d in product((29,36),(-1,1),(-1,1),(1,4,27)):
        m = 4*3**j
        D = {1:36,4:9,27:4}[d]
        M = m//(d*D)
        J = M if d!=27 else 8*M
        for i in range(1500):
            q = 3*rng.randrange(25200000)+rng.choice((1,2))
            t = sgn*(3*rng.randrange(3666666)+1)
            W = rng.randrange(-m*m,m*m)
            if i%3==0 and d==27:
                q = 1
                t = sgn*(6*rng.randrange(1000000)+1)
                Z = t
            elif i%3==0 and j==29:
                # Place qZ just above or below m, to exercise the second test.
                Z = 6*rng.randrange(720000,1500000)+rng.choice((1,5))
                q = m//Z+int(sgn>0)
                t = q*Z-m
                if q%3==0:
                    continue
            else:
                if gcd(q,m)!=1 or (d!=4 and not t%2):
                    continue
                Z = t*pow(q,-1,m)%m + m*rng.randrange(-m,m)
            assert gcd(Z,m)==1 or (d==4 and Z%3)
            def pair(Q,T):
                H,r = divmod(Q*Z-T,m)
                assert r==0
                c = ((T-2*(eta*H+Q*W))*pow(2*T,-1,M))%M
                c += rng.randrange(-4,4)*M
                def phase(k):
                    return (m+1)*(m*(d*Z*(k*(k-1)//2)+d*W*k)+eta*d*Z*k)
                drift = 2*(m+1)*eta*D*d*T
                base = -phase(c-Q*D)-drift//2
                def label(k):
                    return (phase(k)+base)//(m*m)%(m+1)
                def collided(v,l):
                    return label(v-l*Q*D)==label(v+l*Q*D)
                assert not collided(c,1)
                return collided(c,2),collided(c+J,1)
            if not pair(q,t)[1]:
                Q = 2 if d==27 else 1
                T = (Q*Z+m//2)%m-m//2
                assert abs(T)*m<=2*D*d*(D if d!=27 else 1)*(m+1)*abs(t)
                assert pair(Q,T)[0]
                covered.add((d,eta,sgn,1))
            else:
                covered.add((d,eta,sgn,0))
            tested += 1
    assert len(covered)==24, sorted(covered)
    print('Forced first-pair failures',tested)

def parity():
    # Compare the active index criterion (5) to unreduced signed phases.
    tested = 0
    for q in range(3,431,3):
        for H in (-1,1,q+1,2*q-1,5,8):
            if gcd(q,H)!=1:
                continue
            for j in range(1,216):
                r = 4//gcd(j,4)
                shifted = 2*q*(r>1)
                assert ((j*r+shifted)%(4*q)==0)==((j*r*H+shifted)%(4*q)==0)
                tested += 1
    print('Active grid comparisons',tested)

if __name__=='__main__':
    controls()
    walls()
    parity()
    segments()
