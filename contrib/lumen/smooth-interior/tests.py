"""Contributor: Lumen, model GPT-6. Stress tests outside the proof."""
from math import gcd
from pathlib import Path


def subgroup():
    # All integer differences which could give a positive Poisson term.
    checks = 0
    for m in (216,432,648,1728):
        for D in range(1,m+1):
            if m%D:
                continue
            near = set()
            for v in range(-m//D,m//D+1):
                a = (-v*D*(m+1))//m
                for delta in (a,a+1):
                    if abs(delta)<m and 2*abs(m*delta+v*D*(m+1))<m:
                        near.add(delta)
            for fixed in range(m):
                assert len({delta%D for delta in near if 0<=fixed-delta<m})<=2
                checks += 1
    print('Subgroup rows',checks)


def frequencies():
    # Autocorrelation for one period. For nonzero shifts the successive
    # ratios must be nontrivial r-th roots, so the geometric sum vanishes.
    counts = [0]*4
    for m in (216,432,648):
        for h in range(1,2*m):
            a = 5**3*h
            r = m//gcd(a,m)
            a //= gcd(a,m)
            shift = int(r%2==0)
            counts[0] += 1
            counts[1] += r<m
            counts[2] += r%4==2
            counts[3] += r%4==0
            def P(k):
                return (a*k*(k-1)-shift*k)%(2*r)
            for k in range(r):
                assert P(k+r)==P(k)
                if k:
                    d = (P(k+1)-P(k)-P(1)+P(0))%(2*r)
                    assert d and d*r%(2*r)==0
    assert min(counts)>0
    print('Frequencies, imprimitive, v2=1, v2>=2',counts)

    # Exact stationary values, including both signs and both moduli in §5.
    for j in range(3,9):
        M = 3**j
        for sign in (-1,1):
            roots = [a for a in range(M) if (a**3-sign)%M==0]
            assert len(roots)==3 and all((3*a-3*sign)%M==0 for a in roots)
    for j in range(3,13):
        M = 2**j
        for sign in (-1,1):
            assert [a for a in range(M) if (a**3-sign)%M==0]==[sign%M]


def reflections():
    count = 0
    for m in (8*3**32,2**27*3**19,2**55*27):
        for x,q,t,e in ((1,1,1,1),(m-1,1,-1,1),(m//2-1,2,-2,1),
                        (2,2,2,2),(m-2,2,-2,2),(4,1,8,0)):
            if not e and m%16==0:
                continue
            lhs = q*x**3
            tau = t*(e**3 if e else 8)
            zeta,rem = divmod(lhs-tau,m)
            assert rem==0
            if not e:
                D = 24
            else:
                if q==2 and (zeta//e**3)%2==0:
                    q,t,zeta,tau = q//2,t//2,zeta//2,tau//2
                D = 3 if q%2==0 else 27
            N = m//D
            half = q*D%2
            if half:
                step = N
                z = (-(zeta//e**3)*pow(t,-1,N))%N
            else:
                d = gcd(2*tau,N)
                assert (tau-2*zeta)%d==0
                step = N//d
                z = ((tau-2*zeta)//d*pow(2*tau//d,-1,step))%step
            assert step*12<=m
            def label(k):
                return (m+1)*((x**3*pow(m+1,k,m**3))%m**3)//m**3
            for j in range(-12,12):
                s = 2*(z+j*step)+half
                assert (tau*(s-1)+2*zeta)%N==0
                assert any(label((s-f*q*D)//2)==label((s+f*q*D)//2)
                           for f in ((1,3) if half else (2,4)))
                count += 1
    print('Reflections',count)


def controls():
    # The recorded mixed interior has no listed controls. Use the adjacent
    # 9*2^i row, checking §1 directly against modular powers.
    data = Path(__file__).resolve().parents[3]/'PUSH24/XII11/data/elines_1001_1e6.txt'
    count = 0
    for line in data.read_text().splitlines():
        _,b,x,side,length = line.split()
        b,x,length = map(int,(b,x,length))
        m = b-1
        odd = m//(m&-m)
        if m%216==0:
            while odd%3==0:
                odd //= 3
            assert odd!=1
            continue
        if odd!=9:
            continue
        assert x==m-3
        labels = set()
        sign = 1 if side=='K' else -1
        for p in range(2,length-2):
            val = sign*x*x*pow(b,sign*p-1,m*m)
            labels.add(b*(val%(m*m))//(m*m))
        indices = range(2,length-4) if sign>0 else range(-length,0)
        for k in indices:
            labels.add(b*((x**3*pow(b,k,m**3))%m**3)//m**3)
        assert len(labels)==length-4+len(indices)
        count += 1
    assert count==20
    print('Long-end controls',count)
    left = [2**i*3**j for i in range(3,54) for j in range(3,35)
            if 16000000<2**i*3**j<10**16]
    assert 2**54>10**16 and 3**35>10**16 and len(left)==591
    print('Remaining range',len(left),min(left),max(left))


if __name__=='__main__':
    subgroup()
    frequencies()
    reflections()
    controls()
