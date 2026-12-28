"""Contributor: Lumen, model GPT-6. Small exact controls for the statement audit."""
from itertools import product


def check_words(p, R, r, m, l):
    i, k, b = r + m, m - l, p * R
    N, M, B = p**i, p**m, b**m
    c = pow(R**i, -1, N)
    count = 0
    for y in range(N):
        if y % p == 0:
            continue
        count += 1
        z, x = divmod(y, p**r)
        a = y % M
        for e in (2, 3):
            # Build the CRT representative via a lift of y^e, independently of c.
            u = pow(y, e, N)
            V = u + N * ((-u * pow(N, -1, R**i)) % R**i)
            w = V // b**r
            assert w == B * (c * y**e % N) // N
            w0 = R**i * (c * x**e % N) // b**r
            assert w == (w0 + R**m * c * e * a**(e-1) * z) % B
            high, low = divmod(w, b**k)
            direct = {low + b**k * t for t in range(b**l)
                      if t % R**l == high % R**l}
            shifted = {(w + b**k * R**l * j) % B for j in range(p**l)}
            assert len(direct) == p**l and direct == shifted
    return count


def energy():
    # Work modulo 25. All values scaled by 25 for each of the two averages.
    points = list(product(range(25), repeat=2))
    f = {(x, y): ((x*x + 7*x*y + 3*y) % 11) - 5 for x, y in points}
    h = {(x, y): 25 * f[x, y] - sum(f[(x+i) % 25, (y+j) % 25]
                                    for i in range(0, 25, 5)
                                    for j in range(0, 25, 5)) for x, y in points}
    cols = [[sum(h[(x+2*a*z) % 25, (y+3*a*a*z) % 25] for z in range(25))
             for x, y in points] for a in range(2, 25, 5)]
    assert all(sum(t*t for t in v) > 0 for v in cols)
    for j, v in enumerate(cols):
        for u in cols[:j]:
            assert sum(a*b for a, b in zip(u, v)) == 0
    assert sum(t*t for v in cols for t in v) <= 25**4 * sum(t*t for t in f.values())

    # Countercheck for mixing blocks. The phase (30x-10y)/125 is stationary
    # on both directions but nonconstant on the refresh grid for k=1.
    assert all((30*2*a - 10*3*a*a) % 125 == 0 for a in (2, 27))
    assert 30*5 % 125 != 0


def endpoints():
    for N, l, start, twice_beta in [(100, 801, 160900, 17), (1000, 1130, 2267000, 20)]:
        for i in range(start, start + N):
            m = i // N
            k, d = m - l, (i//2 - m)//5
            assert twice_beta*m + 2*k <= 2*d
            assert i <= 2*N*(k-3)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Assertions required")
    print("unit roots:", [check_words(*args) for args in
                          [(5, 1, 2, 2, 1), (5, 3, 3, 2, 2), (7, 2, 2, 2, 1)]])
    energy()
    endpoints()
    print("energy, cross-block obstruction and endpoint checks passed")
