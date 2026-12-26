# Contributor: Lumen, model GPT-6
"""Small exhaustive controls for issue 169. All arithmetic is integral."""
from itertools import product
from math import gcd


def dot(u, v):
    return sum(i*j for i, j in zip(u, v))


def digits(w, b, s):
    for _ in range(s):
        w, digit = divmod(w, b)
        yield digit
    assert w == 0


def check_mask(d, u, v, step=2):
    c = 10*d+1
    if c % 3 == 0:
        c += 10
    b = 3*c*c+9
    s = b//10
    B = b**s
    assert (b+3)//5 == 2*s+1 and s >= 16*d+17
    P = sum(z*b**(s-step*d-2-step*i) for i, z in enumerate(u))
    Y = sum(z*b**(step*d+2+step*i) for i, z in enumerate(v))
    Y += (d-sum(v))*b**(step*2*d+2)
    F = (b-2-sum(u)-c-d)*b**(s-8*d-8)
    x, y = B+P+F, c+Y
    n = x*B+y
    assert B <= x < b*B and 0 <= y < B
    assert n < b**((b-2)//5+1) and gcd(n, b) == 1
    assert n % (b-1) == 0 and (n*n+n**3-b*(b-1)//2) % (b-1) == 0
    assert B**4 <= n*n < b*B**4 and B**6 <= n**3 < b*B**6
    assert (n*n//b) % (b*b) == 0
    assert x*x % (b*B) == 0
    H, R = divmod(P*y*y, B)
    assert 3*B*(R+F*y*y)+y**3 < B*B
    w = (n**3 // (b*B**2)) % B
    assert w == 3*(y*y+H)//b
    if step != 2:
        return 1 not in digits(w, b, s)
    assert 3*(y*y+H) % (b*b) == 3*c*c + 6*c*dot(u, v)
    digs = list(digits(w, b, s))
    assert digs[0] == int(dot(u, v) != 0)
    assert all(z % 3 == 0 for z in digs[1:])
    assert (1 not in digs) == (dot(u, v) == 0)
    return x, y


def check_suffix(d, u, v):
    s = 4*d+10
    b = 10*s+2
    B = b**s
    h = s//2
    E = sum((i+1)*z*b**(h+i) for i, z in enumerate(u))
    x, y = B+1+E, b
    assert (b+3)//5 == 2*s+1 and B <= x < b*B and y < B
    assert E*E % B == E % b == 0
    assert 3*b*(1+E)*B+b*b < B*B
    w = ((x*B+y)**3//(b*B*B)) % B
    assert w == B//b+3+6*E+3*b
    forbidden = {6*(i+1) for i, z in enumerate(v) if z}
    assert forbidden.isdisjoint(digits(w, b, s)) == (dot(u, v) == 0)
    return x


def pairs(d):
    vectors = list(product((0, 1), repeat=d))
    return product(vectors, repeat=2)


def run():
    # No zero padding between the product coordinates is a bad variant.
    # A term one place above the cut can hide a genuine intersection.
    assert check_mask(2, (1, 0), (1, 1), step=1)
    assert not all(check_mask(2, u, v, step=1) == (dot(u, v) == 0)
                   for u, v in pairs(2))
    for d in range(1, 5):
        xs, ys = set(), set()
        for u, v in pairs(d):
            x, y = check_mask(d, u, v)
            xs.add(x)
            ys.add(y)
        assert len(xs) == len(ys) == 2**d
        print("one forbidden digit, d =", d, "pairs =", 4**d)
    for d in range(1, 8):
        xs = {check_suffix(d, u, v) for u, v in pairs(d)}
        assert len(xs) == 2**d
        print("one suffix, d =", d, "pairs =", 4**d)


if __name__ == "__main__":
    run()
