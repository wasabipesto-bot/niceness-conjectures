# Contributor: Lumen, model GPT-6
"""Independent modular-power checks of the local constructions."""
from collections import Counter
from math import gcd

counts = Counter()
scales = Counter()


def digit(m, X, k):
    return (m+1)*((X*pow(m+1, k, m**3)) % m**3)//m**3


def check(m, X, a, pairs, kind):
    assert m > 16_000_000
    assert all(a <= i < j and 500*(j-a) < 49*m for i, j in pairs)
    assert any(digit(m, X, i) == digit(m, X, j) for i, j in pairs)
    counts[kind] += 1


def visit(g, D, H, t0, kind, B0):
    # X need only satisfy the relation, even for noncubes.
    m = g*D*H
    for e in (1, -1):
        t = e*t0
        for A in (1, 2, m+3):
            B = B0*A
            X = B*m + g*t
            for a in (-m-7, -((m+9)//10), 2, m**2+11):
                if kind == 'short':
                    assert 7 <= H <= 255 and g == 4 and t0 == 2
                    k = a+(-(t*(2*a+2*D-1)+B//2)*pow(2*t,-1,H)) % H
                    T, C = 2*m**3, 16*m*m*H*H
                    def phase(i):
                        return 2*e*(m+1)*X*pow(m+1,k+i*H,m**3) % T
                    w = phase(1)-phase(0)
                    n = ((T//4-w) % T)//C + 1
                    assert (phase(2)-2*phase(1)+phase(0)) % T == C
                    i = next(i for i in range(n+1,n+5) if 0 < 5*phase(i) <= 2*T)
                    assert 6*i*C <= 7*T
                    l = k+H*i
                    check(m, X, a, [(l,l+2*D)], kind)
                    continue
                if kind == 'both':
                    assert D == 1 and H % 2 and B % g == 0
                    lam = 6*(4*t0+1)
                    start = 2*a+lam
                    s = start+(1-start-2*(B//g)*pow(t,-1,H)) % H
                elif kind == 'half':
                    assert B % g == 0 and D % 2
                    start = a+(3*(2*t0+1)*D-1)//2
                    s = 2*(start+(-start-(B//g)*pow(t,-1,H)) % H)+1
                else:
                    assert kind == 'integer' and 2*B % g == 0
                    start = a+3*(4*t0+1)*D
                    s = 2*(start+(-(t*(2*start-1)+2*B//g)*pow(2*t,-1,H)) % H)
                f = 1 if s%2 else 2
                assert (g*t*(s-1)+2*B) % (g*H*(2//f)) == 0
                c = 2*f*t0+1
                u = abs((f*f*t*D+H//2)%H-H//2)
                assert 2*(c+2)**2 <= H
                if u:
                    r = next(j for j in range(1,c+1,2) if j*u >= c)
                    assert 2*r*r*u <= H
                    scales[f,r] += 1
                    pairs = [((s-j*D)//2,(s+j*D)//2) for j in (f*r,3*f*r)]
                    check(m, X, a, pairs, kind)
                else:
                    l = (s-f*D)//2
                    check(m,X,a,[(l,l+f*D),(l+f*D,l+2*f*D)],'chain '+kind)


def control():
    m, X, c, d = 69, 343, 3, 2
    assert 2*X == 10*m-4 and (-4*(2*c-1)+20)%m == 0
    assert all(digit(m,X,c-j*d) != digit(m,X,c+j*d) for j in (1,2))
    assert digit(m,X,c-3*d) == digit(m,X,c+3*d)


def main():
    control()
    for H in range(7,256,2):
        visit(4,2**20,H,2,'short',2)
    for g in (7,8):
        visit(g,1,3**14,g,'both',g)
    for g in (3,7):
        for p in range(7 if g==3 else 3,2001,2):
            if gcd(p,5*g)==1:
                visit(g,p,2**((16_000_000//(g*p)).bit_length()),g,'half',g)
        visit(g,4,3**14 if g==7 else 7**8,g,'integer',g)
    # Zero residues at equal factors in both wall types.
    visit(3,2503,2503,3,'integer',3)
    visit(4,2011,2011,4,'integer',4)
    visit(7,1543,1543,7,'half',7)
    visit(4,3,3**13,4,'integer',4)
    visit(4,6,1423**2,2,'integer',2)
    for H in range(257,1300,2):
        visit(4,2**15,H,2,'integer',2)
    # Force small residues, including the maximal multipliers.
    for g,t,H in [(3,3,2503),(4,2,257),(4,4,2011),(7,7,2027)]:
        for kind,f in [('integer',2),('half',1)]:
            for u in range(1,2*f*t+2):
                D = u*pow(f*f*t,-1,H)%H + 2**16*H
                visit(g,D+(D%2==0)*H,H,t,kind,g)
    print('windows',sum(counts.values()),dict(counts))
    print('scales',sorted(scales.items()))


if __name__ == '__main__':
    main()
