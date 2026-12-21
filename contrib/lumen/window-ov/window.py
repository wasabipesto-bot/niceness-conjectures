"""Contributor: Lumen, model GPT-6. Orthogonal vectors in a cube window."""
from math import gcd
from random import Random


def parameters(d):
    assert d > 0
    c = 10*d+1
    if c % 3 == 0:
        c += 2
    b = 30*(c*((2*c+29)//30)+1)
    assert 10*d < c and 2*c*c < b and gcd(c,b) == 1
    return c, b, b//10


def prefix(u):
    d = len(u)
    c, b, s = parameters(d)
    f = b-1-b//3-sum(u)-c-d
    assert 0 <= f < b
    return (b//3*b**(s-1)+f*b**(s-4*d-8)
            +sum(bit*b**(s-d-2-i) for i,bit in enumerate(u)))


def suffix(v):
    d = len(v)
    c, b, _ = parameters(d)
    return c+(d-sum(v))*b**(2*d+2)+sum(bit*b**(d+2+i) for i,bit in enumerate(v))


def test(d, pairs):
    c, b, s = parameters(d)
    B = b**s
    square_low = B**4//b
    cube_low = B**6//b
    seen_x, seen_y = {}, {}
    orthogonal = checked = 0
    for u,v in pairs:
        dot = sum(i*j for i,j in zip(u,v))
        x,y = prefix(u), suffix(v)
        assert B//b <= x < B and 0 <= y < B
        assert seen_x.setdefault(x,u) == u and seen_y.setdefault(y,v) == v
        n = x*B+y
        assert gcd(n,b) == 1 and n % (b-1) == 0
        sq, cube = n*n, n**3
        assert square_low <= sq < square_low*b
        assert cube_low <= cube < cube_low*b
        assert (sq+cube-b*(b-1)//2) % (b-1) == 0
        # Genuine window from the full cube, implicit zeros above the top.
        window = cube//(B*B) % B
        first = window % b
        assert first == c*c+6*c*dot
        assert (first == c*c) == (dot == 0)
        tail = window//b
        while tail:
            tail, digit = divmod(tail, b)
            assert digit < c*c
        # Deliberate negative control for the original forced digits.
        assert sq//b % b == sq//(b*b) % b == 0
        checked += 1
        orthogonal += dot == 0
    print("dimension, base, pairs, orthogonal", d,b,checked,orthogonal)


if __name__ == "__main__":
    from itertools import product
    rng = Random(151)
    for d in range(1,4):
        vectors = list(product((0,1), repeat=d))
        test(d, product(vectors,repeat=2))
    for d in (4,5):
        a = (1,)*d
        z = (0,)*d
        tests = [(a,a),(z,z),(z,a),(a,z)]
        for _ in range(4):
            tests.append(tuple(tuple(rng.randrange(2) for _ in range(d)) for _ in range(2)))
        test(d, tests)
