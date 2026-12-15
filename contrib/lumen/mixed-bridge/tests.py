"""Direct digit, reflection and local-window controls for issue 51."""
from pathlib import Path
from itertools import product
from random import Random
from math import gcd

rng = Random(51)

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

def direct(m,x,k):
    return (m+1)*((x**3*pow(m+1,k,m**3))%m**3)//m**3

def finite():
    checked = 0
    for e,low in product(range(14,19),(True,False)):
        m = 4*3**e
        for _ in range(500):
            x = rng.randrange(1,m)
            if x%9==0 or x%6==0 or (low and x%3==0):
                continue
            g = gcd(x*x,m)
            B,s = divmod(x*x,m)
            cut,base = (s,s-B-1) if low else (m-s,B-s)
            inv = pow(s//g,-1,m//g)
            a,r = divmod(x**3,m*m)
            b,c = divmod(r,m)
            t = b+m-c if low else b+2*c
            a = (a+c+m-b-(b<c) if low else a+2*b+c+t//m)%m
            b = t%m
            f = (2*m+c-b-(c!=0))%m if low else b
            l = (-c)%m if low else c
            for i in range(45):
                k = -1-i if low else 2+i
                z = a+(a+b+(b+c>=m)>=m)
                assert z==direct(m,x,k)
                v = (z-(z>cut)-base)%m
                p = ((v//g)*inv)%(m//g)
                if p>=2:
                    val = (-1 if low else 1)*x*x*pow(m+1,-p-1 if low else p-1,m*m)
                    assert (v%g==0 and z!=cut)==(z==(m+1)*(val%(m*m))//(m*m))
                b += l
                a = (a+f+(b>=m))%m
                b %= m
                f = (f+c)%m
                checked += 1
    print('Limb comparisons',checked)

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

def reflections():
    # Exercise the five rows, including both power-of-two exceptions.
    rows = [(1,36,162,971),(1,9,648,3264),(4,9,648,971),
            (27,4,54*729,6900),(27,1,108*1458,23200)]
    tested = fallback = 0
    outcomes = set()
    for j,eta,sgn,row in product((19,20,31),(-1,1),(-1,1),rows):
        d,D,qmax,tmax = row
        m = 4*3**j
        B = m+1
        even = d*D in (9,27)
        for i in range(300):
            q = 6*rng.randrange(qmax//12)+rng.choice((1,5)) if even else rng.randrange(1,qmax)
            t = rng.randrange(1,tmax//(2 if even else 1))*sgn
            if d==27 and i%4==0:
                q = 1
            if gcd(q,m)>1 or t%3==0 or (d!=4 and t%2==0):
                continue
            Z = pow(q,-1,m)*t%m + m*rng.randrange(-m,m)
            if even:
                Z += m//2
                q *= 2
                t *= 2
            assert gcd(d*Z,m)==d and q<qmax and abs(t)<tmax
            W = rng.randrange(-m*m,m*m)
            def test(Q,T,D,translate):
                H,r = divmod(Q*Z-T,m)
                M = m//(d*D)
                P = M//gcd(M,4)
                assert r==0 and T%3
                c = ((T-2*(eta*H+Q*W))*pow(2*T,-1,P))%P
                c += rng.randrange(-4,4)*P
                assert (T*(2*c-1)+2*(eta*H+Q*W))%M==0
                assert gcd(2*T,M)*P==M
                def phase(k):
                    return B*(m*(d*Z*(k*(k-1)//2)+d*W*k)+eta*d*Z*k)
                drift = 2*B*eta*D*d*T
                # Make the first pair straddle a boundary with the constant term.
                base = -phase(c-Q*D)-drift//2
                def label(k):
                    return (phase(k)+base)//(m*m)%B
                def collided(v,l):
                    return label(v-l*Q*D)==label(v+l*Q*D)
                assert not collided(c,1)
                if translate:
                    return collided(c+2*m//27,1)
                return collided(c,2)
            hit = test(q,t,D,d==27)
            outcomes.add((d,D,eta,sgn,hit))
            if not hit:
                assert d==27
                T = (2*Z+m//2)%m-m//2
                assert abs(T)*m<2*B*D*d*abs(t)
                assert test(2,T,2,False)
                fallback += 1
            tested += 1
    assert len(outcomes)==28
    print('Forced boundary crossings',tested,'translated failures',fallback)

def subgroup():
    tests = 0
    for d,j in product((1,4,27),(19,20,27)):
        m = 4*3**j
        for _ in range(1800):
            k = rng.choice((9,11,12,15) if d!=27 else (10,))
            K = (108 if d==27 else 4)*3**k
            n = m//K
            h = rng.randrange(1,2*K)*n+rng.choice((0,0,1,n//3))
            Z = rng.choice((1,5,7,11))+rng.randrange(-m*m,m*m)*12
            r = m//gcd(h*d*Z,m)
            assert (h%n==0)==(r//gcd(4,r)<=3**k)
            tests += 1
    print('Subgroup identities',tests)

if __name__=='__main__':
    controls()
    segments()
    finite()
    parity()
    reflections()
    subgroup()
