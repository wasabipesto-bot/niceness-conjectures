"""Contributor: Lumen, model GPT-6. Exact ledger for issue 91."""
from bisect import bisect_left
from math import isqrt, gcd
from functools import lru_cache
from fractions import Fraction as F

from fourier import M, lo, scale, norm, coef, sqrt_hi, root_hi, ceil

assert __debug__ and M == 16_000_000
T = M//20-3
a = F(1,2)-F(1,M)
Y = 1/(2*lo**2*a**2)
y0 = 2*a/3
v = 1-y0
w, h = F('.07'), F('.029999')
assert w+h < F(1,10)-F(5,M)
x = coef(w,h)
u, H = norm(w,h)
K = 2*Y*(sum(1/(j*(sqrt_hi(j)-F(1,scale))) for j in range(1,65))+F(2,8))
S = F(4000,T)
b = sqrt_hi(F(1,16*T))
A = root_hi(F(1,M),4)
base = S*(w+u-w*y0)
I,J = 512,128
ppm = 10**6


def axes():
    # The baseline covers both axes for |index| <= 324.
    assert F(18,4000)+b <= S
    return (4*Y*w+4*y0/(lo**2*h))/(18*4000)


def tails():
    # |j|>J, blocks of length B on each side. Charge the two leaders
    # and the remainder, then |i|>I with |j|<=J in one block.
    B = 64
    t = len(x)-1
    assert (t-J)%B == 0 and t == 4096
    maxima = sum(max(x[k+1:k+B+1]) for k in range(J,t,B))
    weighted = sum(max(x[j]*sqrt_hi(j) for j in range(k+1,k+B+1))
                   for k in range(J,t,B))
    U = 2*(F(maxima,scale)+(1+F(t,B))/(lo**2*h*t*t))
    V = 2*(F(weighted,scale)+(1+F(2*t,B))/(lo**2*h*t*64))
    # Explicit upper tail of unweighted coefficients, using per-mode uppers.
    uj = 2*F(sum(x[J+1:]),scale)+2/(lo**2*h*t)
    def rest(width):
        return max(0,root_hi(F(width**3,4*M*M),6)+b-S)
    out = 2*A*(U*K+V*v)+rest(B)*uj*v
    vi, ki = 2*Y/I, 4*Y/isqrt(I)
    top = max(F(x[j],scale)*sqrt_hi(j) for j in range(1,J+1))
    return out+2*A*(w*ki+top*vi)+rest(2*J)*u*vi


@lru_cache(None)
def best(d,e,jmin):
    """Max row weight at pair spacing d and triple span e."""
    if jmin > J:
        return 0
    pos = list(range(-J,1-jmin))+list(range(jmin,J+1))
    if d > 2*J:
        return max(x[jmin:J+1])
    if e > 2*J:
        # At most a pair.
        return max(x[abs(t)]+max((x[abs(s)] for s in pos if s<=t-d),default=0)
                   for t in pos)
    # row[k+1][t] ends at pos[k], preceding indices strictly below t.
    # row[0] represents the empty sequence.
    n = len(pos)
    rows = [[0]*(n+1)]
    for k,z in enumerate(pos):
        q = bisect_left(pos,z-e+1)
        p = bisect_left(pos,z-d+1)
        lead = x[abs(z)]
        row = [lead]
        for l in range(1,p+1):
            row.append(max(row[-1],lead+rows[l][q]))
        rows.append(row+[row[-1]]*(n-p))
    return max(r[-1] for r in rows)


def layers(small=False,D=0):
    # Cache by (spacings, left edge). D denotes the bound on r max(L,N).
    # Work at integer thresholds t/scale, integrating by upper sums.
    t = (S-b)*scale//1
    total = 0
    while M*t**4 < (I*I+J*J)*scale**4:
        end = (t*103+99)//100
        d = min(2*J+1,1+(M*t**4)//scale**4)
        e = 1
        while e<=2*J and e**3*scale**6 <= 4*M*M*t**6:
            e += 1
        def ok(i,j):
            if (i*i+j*j)*scale**4 <= M*t**4:
                return False
            if D and D*(i+j)*scale**2 <= M*t*t:
                return False
            if small and (small**2*i**3+j**3)*scale**2 <= M*t*t:
                return False
            return True
        jmin = J+1
        for i in range(1,I+1):
            while jmin>1 and ok(i,jmin-1):
                jmin -= 1
            total += 2*ceil(scale*Y/(i*i))*best(d,e,jmin)*(end-t)
        t = end
    assert M*t**4 >= (I**2+J**2)*scale**4
    return F(total,scale**3)


def determinant(D):
    # Alternative cost for all mixed modes, including both tails.
    # (sqrt(i+j)*sqrt(D/M)+b-S)_+ <= sqrt(D/M)(sqrt(i)+sqrt(j)).
    c = sqrt_hi(F(D,M))
    # Split off two tails, using untruncated upper sums in the other variable.
    total = c*((2*Y/I)*H+(4*Y/isqrt(I))*u+
               2*K/(lo**2*h*4096)+4*v/(lo**2*h*64))
    excess = [max(0,ceil((sqrt_hi(F(j*D,M))+b-S)*scale))
              for j in range(I+len(x))]
    s = sum(ceil(scale*Y/(i*i))*sum(x[j]*excess[i+j] for j in range(1,len(x)))
            for i in range(1,I+1))
    return total+F(4*s,scale**3)


def directions(mu,cube=0):
    B = 64
    limit = 64
    assert mu > max(6*w*Y,2*Y*F(7,5)/(lo**2*h))/(limit+1)**2
    assert B*limit < len(x)
    tail = 4*Y/(3*lo*B*isqrt(B))
    roots = [ceil(scale*sqrt_hi(k)) for k in range(B+1)]
    cap = {}
    for L in range(1,limit+1):
        for N in range(1,limit+1):
            if cube and (L,N)!=(1,cube**2):
                continue
            if mu*L**2 > 6*w*Y or mu*N**2 > 2*Y*F(7,5)/(lo**2*h):
                continue
            if gcd(L,N)>1:
                continue
            coeff = [0]+[ceil(2*Y*x[k*N]/(L*k)**2) for k in range(1,B+1)]
            def mass(r):
                return F(sum(coeff[k]*roots[gcd(k,r)] for k in range(1,B+1)),
                         scale**2)+tail/(L*L*N)
            r = (mass(0)/mu)**2//1
            while r and ((cube and gcd(r,10)>1) or mass(r)**2 < r*mu**2):
                r -= 1
            if r:
                cap[L,N] = r
    return cap


def extra(N):
    # Possible zero polynomial away from the selected line.
    z = sum(F(x[k*N],scale)*sqrt_hi(k)/(k*k) for k in range(1,129))
    z += F(2,3*128*11)/(lo*N)
    return 2*Y*A*3*root_hi(F(1+N*N,81),4)*z


def run():
    E = tails()
    C = base+axes()
    for small in (1,8,20,0):
        loss = y0-a*a if small else (y0-a*a)*(F(M,2*T*21))**2 + 2/(24*lo**4*a*a)+F(2,M*M)
        origin = w*(a*a-loss)
        print('small?',small,'origin, baseline+axes, mixed tails (ppm)',
              int(origin*ppm),ceil(C*ppm),ceil(E*ppm),flush=True)
        W = E+layers(small)
        prev = 0
        for it in range(1 if small else 10):
            mu = origin-C-W
            print('mixed, mu',ceil(ppm*W),int(ppm*mu),flush=True)
            if small:
                if small in (1,8):
                    c = 1 if small==1 else 2
                    print('exception surcharge ppm',ceil(ppm*extra(c*c)))
                    assert extra(c*c) < F(1,1000)
                    alt = directions(mu-F(1,1000))
                    cap = directions(mu,c)
                    print('cube cap',cap)
                    assert cap[1,c*c] <= (231 if c==1 else 159)
                else:
                    alt = directions(mu)
                result = max(r*(L**3*small**2+N**3) for (L,N),r in alt.items())
                print('resultant',result)
                assert result < M
                break
            cap = directions(mu)
            D = max(r*max(L,N) for (L,N),r in cap.items())
            print('D, directions',D,len(cap),flush=True)
            if D == prev:
                break
            prev = D
            W = min(W,E+layers(small,D),determinant(D))
    print(cap)
    return cap


if __name__ == '__main__':
    run()
