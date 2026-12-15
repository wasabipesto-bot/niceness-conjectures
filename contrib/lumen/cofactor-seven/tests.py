"""Adversarial checks for #31, independent of the proof. Standard library."""
import cmath
from math import floor, gcd, isqrt, pi, sin

def end_digit(b, x, k, power):
    # k is cube index, or square position. Direct modular powers.
    m = b-1
    den = m**power
    if power == 3:
        e, sign = k, 1
    elif k < 0:                      # encode low square position p by -p
        e, sign = k-1, -1
    else:
        e, sign = k-1, 1
    return b*((sign*x**power*pow(b,e,den))%den)//den

def long_division():
    carries = digits = 0
    for P in (11,17,29,31,43):
        m, b = 7*P, 7*P+1
        for x in range(1,m):
            for power in (2,3):
                den = m**power
                inv = pow(den,-1,b)
                high = x**power
                low = high if power==2 else -high
                for i in range(20):
                    y = (low*inv)%b
                    low = (low-y*den)//b
                    z, high = divmod(b*high,den)
                    if power == 2 and i < 2:
                        carries += int(i==1 and x*x%b==0)
                    else:
                        assert end_digit(b,x,-i if power==2 else -i-1,power) == y
                        digits += 1
                    assert end_digit(b,x,i+1 if power==2 else i,power) == z
                    digits += 1
    print('Digits checked by division:',digits,'square initial carries skipped:',carries)

def centre(v,m):
    return (v+m//2)%m-m//2

def odd_prime(P):
    return P%2 and P>1 and all(P%d for d in range(3,isqrt(P)+1,2))

def root(y,P):
    assert P%3==2
    return pow(y,pow(3,-1,P-1),P)

def weights(P):
    return ((7*P+9)//10-5)//2

def geometry(P):
    assert odd_prime(P)
    m,b = 7*P,7*P+1
    T,H,S,R = weights(P),16*P//1000,349*P//1000,122*P//1000
    cases = hits = lifts = 0
    fewest = 2*H
    covered = set()
    for q in range(2,13,2):
        for t in (-1,1):
            x = 7*root(t*pow(7*q,-1,P),P)
            Y = x**3//49
            a,res = divmod(q*Y-t,P)
            assert res==0 and gcd(q,a)==1
            B,s = divmod(x*x,m)
            sp = x*x//7
            for r in range(1,41):
                assert abs(centre(r*sp,P))>=27
            for low in (True,False):
                cases += 1
                pc,kc = T+1, -T if low else T+1
                c,rho = divmod(s-B-1 if low else B-s,7)
                sigma = s//7 if low else P-s//7
                base = Y-(rho+1)*P**2+sigma*P
                half = T-1-q*H
                def candidate():
                    for i in range(q):
                        k = kc+(i-kc)%q
                        h = centre(base+7*Y*k*P,7*P**2)
                        # nearest zero on this progression, also test endpoints
                        left = -((k-kc+half)//q)
                        right = (kc+half-k)//q
                        n0 = (-t*h)//(7*P)
                        for n in (left,right,n0,n0+1):
                            if left <= n <= right:
                                j = k+q*n
                                d = centre(base+7*Y*j*P,7*P**2)
                                yield abs(d), j, d
                dist,k0,d0 = min(candidate())
                C,rem = divmod(base+7*Y*k0*P-d0,7*P**2)
                assert rem==0 and 1000*dist<=639*P**2
                # Work in units P^-2, including a rational .112 margin.
                dl,du = min(0,1000*d0-112*P**2),max(0,1000*d0+112*P**2)
                left = sigma+4+(-dl+1000*P-1)//(1000*P)
                right = sigma+P-4-(du+1000*P-1)//(1000*P)
                z0 = (left+right)//2
                assert right-left >= 2*R
                inv = pow(sp,-1,P)
                found = 0
                for n in range(1-H,H):
                    k = k0+q*n
                    assert abs(k-kc)<T
                    z = (7*Y*(k*(k-1)//2)+a*n+C)%P
                    if abs(centre(z-z0,P))>=R or not 2<=z<=P-3:
                        continue
                    lifted = z if z>=sigma else z+P
                    value = (lifted-sigma)*P+d0+7*t*n*P
                    assert left<=lifted<=right and 4*P<=value<=P**2-4*P
                    expected = 7*z+rho+int(z>=sigma)
                    assert expected==end_digit(b,x,k,3)
                    lifts += 1
                    p = pc+centre((z-c)*inv-pc,P)
                    if abs(p-pc)<S:
                        assert expected==end_digit(b,x,-p if low else p,2)
                        covered.add((low,t,z>=sigma))
                        found += 1
                assert found
                fewest = min(fewest,found)
                hits += found
    assert len(covered)==8, covered
    print('P =',P,'rectangles:',cases,'cube checks:',lifts,
          'actual matches:',hits,'minimum per rectangle:',fewest)

def boundaries():
    # Test the two margins and the positions adjoining the wrap independently
    # of whether a given phase occurs for a real digit.
    checks=0
    for P in (43,71,101):
        for rho in range(7):
            for sigma in (1,2,3, P//2, P-3, P-2, P-1):
                for z in range(2,P-2):
                    lifted = z if z>=sigma else z+P
                    for v in (4*P,4*P+1,P*P-4*P-1,P*P-4*P):
                        d = v-(lifted-sigma)*P
                        if abs(d)>=P*P:
                            continue
                        num = (7*z+rho+1)*P*P-sigma*P+d
                        assert (7*P+1)*(num%(7*P**3))//(7*P**3)==7*z+rho+int(z>=sigma)
                        checks+=1
    print('Rounding margin checks:', checks)

def character(a,d):
    return cmath.exp(2j*pi*(a%d)/d)

def tri(a,d,T):
    a = centre(a,d)
    return (sin(pi*T*a/d)/(T*sin(pi*a/d)))**2 if a else 1.

def kernel(t):
    return (2-abs(t)+sin(pi*abs(t))/pi)/4 if abs(t)<=2 else 0.

def sums():
    tests = 0
    for P in (17,41,83,179):
        assert odd_prime(P)
        m,b,T = 7*P,7*P+1,weights(P)
        for x in (1,2,5,7,13,21,m-2):
            X = x**3
            for k0 in (-T,T+1):
                for j in range(1,14):
                    h = j*P
                    r = 7//gcd(7,j*X)
                    # Direct sum with exact integer reduction of every phase.
                    U = 0j
                    for i in range(1-T,T):
                        k = k0+i
                        U += (T-abs(i))*character(h*X*(pow(b,k,m**3)),m**3)/T**2
                    # Independent Gauss expansion including constant and translation.
                    reconstructed = 0j
                    for a in range(r):
                        c = sum(character(j*X*(k*(k-1)//2),7)*character(-a*k,r)
                                for k in range(r))/r
                        assert abs(abs(c)**2-1/r)<1e-12
                        l = j*X+a*(7*m//r)
                        reconstructed += c*character(l*k0,7*m)*tri(l,7*m,T)
                    reconstructed *= character(h*X,m**3)
                    assert abs(U-reconstructed)<1e-10
                    theta = centre(r*j*X,7*m)/(7*m)
                    assert abs(U)*(T*sin(pi*theta))**2 <= r**1.5+1e-9
                    if r==7:
                        assert abs(U)*7**.5 <= tri(centre(r*j*X,7*m),49*m,T)+294/T**2+1e-10
                        tests+=1
            if x%7:
                for scale in (1,-1):
                    ell = scale*(x*x//m)-int(scale<0)
                    labels = [(ell+(T+1+i)*x*x)%m for i in range(1-T,T)]
                    weights_v = [(T-abs(i))*sin(pi*l/m)**2/T**2
                                 for i,l in zip(range(1-T,T),labels)]
                    total = 0.
                    for h in range(2*b):
                        V = abs(sum(w*character(-h*l,b) for w,l in zip(weights_v,labels)))
                        total += (1 if h==0 else 2)*V*kernel(h/b)
                    assert total <= 1.5*m/T+1e-8
    print('r=7 direct Gauss reconstructions:',tests,'plus r=1 and square mass tests')

def unit_checks(P):
    m,T = 7*P,weights(P)
    cases=set()
    for q in (2,4):
        for tau in range(-63,64,2):
            xp = root(tau*pow(q,-1,P),P)
            for x in range(xp,m,P):
                if x%7==0 or (q*x**3-tau)%m:
                    continue
                assert gcd(x,m)==1
                assert min(abs(centre(r*x*x,P)) for r in range(1,9))>=46
                for j in range(q,14,q):
                    assert tri(j*P*x*x,m,T)<1e-8
                    for r in range(-8,9):
                        assert tri((j*P-r)*x*x,m,T)<.020
                cases.add((q,tau,x))
    assert len({(q,t>0) for q,t,x in cases})==4
    print('Small unit classes checked at threshold prime:',len(cases))

if __name__=='__main__':
    long_division()
    boundaries()
    sums()
    unit_checks(3603623)
    geometry(3603623)
