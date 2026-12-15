"""Direct digit, reflection and local-window controls for issue 47."""
from itertools import product
from random import Random
from math import gcd

rng = Random(47)

def positive():
    n = 0
    for e in range(7,13):
        m = 3**e
        for x in (2*m//3+3,2*m//3-3):
            # Low b-adic digits by long division until first collision.
            a,c = x*x,-x**3
            m2,m3 = m*m,m**3
            u,v = pow(m2,-1,m+1),pow(m3,-1,m+1)
            seen = set()
            for j in range(m):
                s,y = (a*u)%(m+1),(c*v)%(m+1)
                if s==y or s in seen or y in seen:
                    break
                seen.update((s,y))
                a,c = (a-m2*s)//(m+1),(c-m3*y)//(m+1)
            assert j==m//9+1,(e,x,j)
            n += 1
    print('Long low ends by direct division',n)

def direct(m,x,k):
    return (m+1)*((x**3*pow(m+1,k,m**3))%m**3)//m**3

def finite():
    checked = 0
    for e,low in product(range(16,19),(True,False)):
        m = 3**e
        for _ in range(500):
            x = rng.randrange(1,m)
            if x%9==0 or (low and x%3==0):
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

def walls():
    n = 0
    used = set()
    for e,eta,sgn,d in product((19,20,26),(-1,1),(-1,1),(1,27)):
        m = 3**e
        P = m//27
        D = 27//d
        for _ in range(160):
            q = 3*rng.randrange(54 if d==1 else 13122)+rng.choice((1,2))
            t = sgn*(3*rng.randrange(266 if d==1 else 2299)+1)
            W = rng.randrange(-m*m,m*m)
            Z = t*pow(q,-1,m)%m + m*rng.randrange(-m,m)
            if d==27 and _%4==0:
                q = 1
                Z = t
            def pair(Q,T):
                H,r = divmod(Q*Z-T,m)
                assert r==0
                c = ((T-2*(eta*H+Q*W))*pow(2*T,-1,P))%P
                c += rng.randrange(-4,4)*P
                def phase(k):
                    return (m+1)*(m*(d*Z*(k*(k-1)//2)+d*W*k)+eta*d*Z*k)
                # Choose an additive constant so the first pair straddles a boundary.
                drift = 2*(m+1)*eta*D*d*T
                base = -phase(c-Q*D)-drift//2
                def label(k):
                    return (phase(k)+base)//(m*m)%(m+1)
                def collided(v,i):
                    return label(v-i*Q*D)==label(v+i*Q*D)
                assert not collided(c,1)
                return collided(c,2),collided(c+P,1)
            other,adj = pair(q,t)
            if d==1:
                assert other
                kind = 1
            elif not adj:
                u = (Z+m//2)%m-m//2
                assert abs(u)*m<=54*(m+1)*abs(t)
                assert pair(4,4*u)[0]
                kind = 3
            else:
                kind = 2
            used.add((kind,eta,sgn))
            n += 1
    assert len(used)==12
    print('Forced first-pair failures',n)

def segments():
    ncases = 0
    for e in (5,6,7):
        m = 3**e
        b = m+1
        L = (b+4)//5
        for u in (L//2-3,L//2,L//2+4):
            v = L-u
            for _ in range(5):
                a,c = rng.sample([3*z for z in range(1,m//3) if z%3],2)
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

if __name__=='__main__':
    positive()
    finite()
    walls()
    segments()
