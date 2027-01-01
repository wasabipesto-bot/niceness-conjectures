"""Contributor: Lumen, model GPT-6. Finite tests independent of the Lean code."""
from cmath import exp
from fractions import Fraction as F
from math import ceil, pi


def wave(t):
    return exp(2j*pi*float(t % 1))


def count(data, a, length):
    return sum((w for x, w in data if (x-a) % 1 < length), F(0))


def spectrum(data, D):
    return 2*sum(abs(sum(float(w)*wave(k*x) for x, w in data)) for k in range(1, D+1))


def check_arcs(data, D, rho, cuts):
    mass = sum(w for _, w in data)
    bound = float((2*rho+F(1, D)+8/(D*rho))*mass)+spectrum(data, D)
    for a, length in cuts:
        observed = count(data, a, length)
        assert observed+count(data, a+length, 1-length) == mass
        # At a tie, any intermediate endpoint values lie between these extremes.
        least = sum((w for x, w in data if 0 < (x-a) % 1 < length), F(0))
        most = sum((w for x, w in data if (x-a) % 1 <= length), F(0))
        assert least <= observed <= most
        for value in (least, observed, most):
            assert abs(float(value-length*mass)) <= bound+1e-7
    return bound


def rational_arcs():
    # Exact cut decisions. Frequencies use complex floating point.
    data = [(F(-3, 2), F(2)), (F(1, 2), F(1, 2)), (F(0), F(0)),
            (F(1), F(3)), (F(5, 4), F(1)), (F(-1, 8), F(4))]
    assert count(data, F(7, 8), F(3, 8)) == 7
    assert count(data, F(-1, 2), F(1, 2)) == F(13, 2)
    cuts = [(F(i, 16), F(j, 16)) for i in range(-17, 18) for j in range(17)]
    for sample in ([], [(F(0), F(0))], data):
        for D in (1, 4, 19):
            check_arcs(sample, D, F(1, 8), cuts)
    # High order and exact grid, where the bound is below the total mass.
    mesh = [(F(i, 521), F(1)) for i in range(521)]
    bound = check_arcs(mesh, 512, F(1, 12), cuts[::9])
    assert bound < 0.36*len(mesh)
    print(f"{9*len(cuts)+len(cuts[::9])} arcs, uniform grid bound/mass {bound/521:.6f}")
    # Signed weights of zero total mass and vanishing low modes.
    D = 12
    N = 2*(D+1)
    signed = [(F(i, N), (-1)**i) for i in range(N)]
    assert sum(w for _, w in signed) == 0 and spectrum(signed, D) < 1e-9
    assert count(signed, F(0), F(1, N)) == 1


def kernel_test():
    checked = 0
    for D in (1, 4, 13, 256):
        roots = [wave(F(i, 16*D)) for i in range(16*D)]
        for rho in (F(1, 8), F(1, 4)):
            for i in range(-4, 21):
                y = F(i, 16)
                shift = int((y+rho)*16)*D
                weights = [abs(sum(roots[(k*(shift-16*j)) % (16*D)]
                                   for k in range(D)))**2/D**2 for j in range(D)]
                assert abs(sum(weights)-1) < 1e-8
                for i in range(17):
                    length = F(i, 16)
                    size = min(D, ceil(D*(length+2*rho)))
                    assert int(y % 1 < length) <= sum(weights[:size])+8/(D*rho)+1e-8
                    checked += 1
    print(f"{checked} kernel majorants, signed control passed")


def parent_test():
    tested = 0
    for b, B in ((16, 16), (21, 441)):
        m = b*B
        for q in (3/2, 2/3):
            for j in ((B+7)//8, B//2, B-1):
                x = [m*((b*j+r)/m)**q for r in range(b)]
                weights = [(r % 5)/4 for r in range(b)]
                D = 4
                prefix = []
                for k in range(1, D+1):
                    row = [0j]
                    for t, w in zip(x, weights):
                        row.append(row[-1]+w*wave(k*t))
                    prefix.append(row)
                pairs = [(u, v) for v in range(b+1) for u in range(v+1)]
                total = 2*sum(max(abs(row[v]-row[u]) for u, v in pairs) for row in prefix)
                for u, v in pairs:
                    sample = list(zip(x[u:v], weights[u:v]))
                    assert spectrum(sample, D) <= total+1e-7
                    tested += 1
    # Exact substitution in the threshold and exceptional count.
    for T in (1, 2, 12, 64, 1000):
        D, P = T*T, 32*T**4
        assert 32*D <= P
        assert F(2, T)+F(1, D)+F(8*T, D)+F(1, T) <= F(12, T)
        assert F(256*D*D*T*T, P*P) == F(1, 4*T*T)
    print(f"{tested} parent subintervals and five scales")


if __name__ == "__main__":
    rational_arcs()
    kernel_test()
    parent_test()
