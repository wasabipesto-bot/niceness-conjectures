"""Contributor: Lumen, model GPT-6. Diagnostics for issue 183."""
from cmath import exp
from collections import Counter
from fractions import Fraction as F
from math import ceil, floor, sqrt, tau


def budget():
    # Grids in rational exponents, tested exactly.
    for i in range(7001):
        a = F(i,10000)
        assert (a+2*(-F(3,7)+2*a/7) < 0) == (a < F(6,11))
        assert (a+2*(a-1)/2 < 0) == (a < F(1,2))
    for i in range(3000,6001):
        x = F(i,9000)
        l = 1-3*x
        u, v = -l/7, -2*l/7
        assert 0 <= u <= v <= x
        assert max(-2*u, -v, -x, (l+u+v)/2, -x-(l+u+v)/2) == 2*l/7
        assert (x-1)/2+l/14 == -F(3,7)+2*x/7
    for a,c,z,k in [(540,5,0,0),(330,320,10,0),(530,5,2,10)]:
        V = F(a+c+z+k,1000)
        assert V < min(F(2,3),1-F(c,1000),(6-4*F(a,1000))/7)
    print("exponent tests",7001+3001+3)


def case(N,b,v,r,theta,P,Q):
    # Floating comparison of the sum with the interior term of (5).
    # Evaluate at the stationary point directly, then in translated form.
    assert 1 <= P < Q <= N and P*b >= N
    assert N <= v**3 <= N*N and abs(r)*b*b <= v+1e-8
    def e(y):
        return exp(1j*tau*(y % 1))
    def f(x):
        return v*x*x*x/(N*N) + r*x*x/N + theta*x
    def fp(x):
        return 3*v*x*x/(N*N) + 2*r*x/N + theta
    t = r*N/(3*v)
    beta = theta-r*r/(3*v)
    total = sum(e(f(x)) for x in range(P,Q+1)) - (e(f(P))+e(f(Q)))/2
    main, mutant = 0j, 0j
    count = 0
    for j in range(ceil(fp(P)+1),floor(fp(Q)-1)+1):
        y = N*sqrt((j-beta)/(3*v))
        x = y-t
        assert P < x < Q and abs(fp(x)-j) < 1e-8
        phase = f(x)-j*x
        closed = -2*v*y**3/(N*N) + j*t + f(-t)
        assert abs(phase-closed) < 1e-6
        lam = 3*v*y/(N*N)
        for end in (P,Q):
            h = end-x
            u = h*sqrt(1+h/(3*y))
            deriv = (1+h/(2*y))/sqrt(1+h/(3*y))
            assert abs(f(end)-j*end-phase-lam*u*u) < 1e-6
            assert abs(fp(end)-j-2*lam*u*deriv) < 1e-7
        main += e(closed+1/8)/sqrt(2*lam)
        mutant += e(closed-j*t+1/8)/sqrt(2*lam)
        count += 1
    return (count, abs(total-main)/sqrt(b*N/v), abs(total-mutant)>abs(total-main)+1)


def dual():
    result = []
    for N,v in [(512,8),(512,32),(4096,32),(4096,128),
                (32768,256),(32768,512)]:
        for b in [4,8]:
            for r in (0,v/(b*b),-v/(b*b)):
                for theta in (0,.625):
                    for P,Q in [(N//b,N),(N//2,N//2+N//16),(N-2,N)]:
                        result.append(case(N,b,v,r,theta,P,Q))
    counts,errors,worse = zip(*result)
    print("stationary tests",len(result),"dual terms",sum(counts),
          "empty interiors",counts.count(0))
    print("largest scaled error",format(max(errors),".6f"),
          "dropping jt worse by >1",sum(worse))
    assert any(worse) and 0 in counts


def legal(b,L):
    # Exact length test over [N/b,N), using the only possible
    # square and cube lengths.
    N = b**L
    for n in range(N//b,N):
        x,y = n*n,n**3
        l2 = 2*L-int(x<N*N//b)
        l3 = 3*L-int(y<N**3//b)-int(y<N**3//(b*b))
        if l2+l3==b:
            yield n


def data():
    # Exact histogram and total variation. Use an intentionally
    # short test scale. This is not an asymptotic instance.
    for b in (12,13,14,17,18,20,22):
        L = (b+4)//5
        d = b-1
        A = (L+1)//2
        B = b**A
        classes = [Counter() for _ in range(d)]
        sieve = Counter()
        joint = Counter()
        count = 0
        accepted = {r for r in range(d) if (r*r+r**3-b*d//2)%d==0}
        for n in legal(b,L):
            w = (n**3//b**(2*L-A))%B
            assert w == (n**3 % b**(2*L))*B//b**(2*L)
            classes[n%d][w] += 1
            if n%d in accepted:
                sieve[w] += 1
                # One digit from each word, including the low root residue.
                x, y = n**3//b**(2*L-1)%b, n**2//b**(L-1)%b
                assert x == w//(B//b)
                assert y == (n**2 % b**L)*b//b**L
                joint[x,y,n%b] += 1
            count += 1
        def distance(hist, size=B):
            m = sum(hist.values())
            assert m and len(hist)<=size
            above = sum(max(0,size*t-m) for t in hist.values())
            below = sum(max(0,m-size*t) for t in hist.values())+(size-len(hist))*m
            assert above == below
            return F(above,size*m)
        worst = max(map(distance,classes))
        assert distance(sieve)<=worst
        print("b",b,"width",A,"roots",count,
              "TV sieve",format(float(distance(sieve)),".6f"),
              "worst class",format(float(worst),".6f"),
              "TV joint",format(float(distance(joint,b**3)),".6f"))


if __name__ == "__main__":
    budget()
    dual()
    data()
