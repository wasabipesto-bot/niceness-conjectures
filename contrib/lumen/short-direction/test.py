"""Contributor: Lumen, model GPT-6. Controls, outside the proof."""
from math import gcd
from random import Random
import check


def arithmetic():
    rng = Random(85)
    seen = set()
    reduced = high = total = negative = 0
    for m in [*range(2,2002),*(check.M+rng.randrange(10**10)
                              for _ in range(2000))]:
        for _ in range(40):
            x = rng.randrange(1,m)
            X = x**3
            g,d = gcd(m,x*x),gcd(m,X)
            if g not in check.UP:
                continue
            R = pow(x*x//g,-1,m//g)
            Q = rng.randrange(1,41)
            A = (2*Q*X+g*m)//(2*g*m)
            v = gcd(Q,A)
            Q,A = Q//v,A//v
            t = Q*(X//g)-m*A
            assert t%check.STEP[g]==0 and d<=check.UP[g]
            B = gcd(Q,t)
            assert B==gcd(m,Q)
            E = gcd(m,Q*Q*X)
            assert E==gcd(m,B*B*X) and max(g,B)<=E<=d*B*B
            Z=m//E
            assert gcd(Z,R)==1
            def denom(l,n):
                r=m//gcd(m,Q*Q*(l+n*R)*X)
                assert r==Z//gcd(Z,l+n*R)
                assert r*B**2*g**2*(l**3*t*t+n**3*g*Q*Q)%(m//d)==0
                return r
            l,n,i,j = (rng.randrange(-80,81) for _ in range(4))
            r,s = denom(l,n),denom(i,j)
            assert r*s*(l*j-i*n)%Z==0
            k = rng.randrange(1,65)
            assert denom(k*l,k*n)==r//gcd(r,k)
            seen.add((g,d))
            reduced+=B<Q
            high+=E==d*B*B and B>1
            total+=1
            negative+=t<0
    assert {g for g,d in seen}==set(check.UP)
    print('arithmetic, B<Q, upper equality with B>1, t<0',
          total,reduced,high,negative,sorted(seen))


def ablation():
    # On the same proof ledger give the size term only d >= g.
    # Overestimate, even when a power of Q divides m.
    price = check.price
    def weak(g,B,z,f):
        a,b,c = price(g,B,z,f)
        mass = check.parts(check.UP[g],B,*z)[1]
        delta = check.sqrt_hi(check.F(check.M,g))-check.sqrt_hi(check.F(check.M,max(g,B)))
        return a+delta*mass/(check.M*f-1),b,c
    check.price=weak
    try:
        print('With the weaker size estimate (1,40,40) remains open')
        assert check.solve(1,40,40)=='open'
    finally:
        check.price=price


if __name__=='__main__':
    arithmetic()
    ablation()
