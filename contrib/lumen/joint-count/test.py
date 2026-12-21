"""Contributor: Lumen, model GPT-6. Brute-force comparisons. Run without -O."""
from collections import Counter
from itertools import product
from random import Random

from count import interval_pair, boundaries, choose, collisions, joint, value


def direct(b, start, step, length, tests):
    return Counter(tuple((start+step*i)**e//b**p % b**w for e, p, w in tests)
                   for i in range(length))


def check(b, start, step, length, tests):
    ref = direct(b, start, step, length, tests)
    assert joint(b, start, step, length, tests) == ref, (b,start,step,length,tests)
    if step == 1 and len(tests) == 2 and [(e,w) for e,_,w in tests] == [(2,1),(3,1)]:
        assert interval_pair(b,start,length,tests[0][1],tests[1][1]) == ref
    return 1


if __name__ == "__main__":
    assert __debug__
    cases = 0
    for b in range(2, 9):
        for p, q in product(range(5), range(6)):
            for start, step in [(0, 1), (b**3-1, b), (2, b-1), (b, b**2+1)]:
                cases += check(b, start, step, 29, [(2,p,1), (3,q,1)])
    print("small", cases)

    # Floor changes at equalities, repeated values, sign changes and wrap.
    floors = 0
    for poly in product(range(-3, 4), repeat=4):
        for den in [2, 21, 1234]:
            cuts = sorted(set(boundaries(poly, den, 7, 31)) | {31})
            assert cuts[0] == 0
            for i, j in zip(cuts, cuts[1:]):
                assert len({value(poly, t)*7//den for t in range(i,j)}) == 1
            floors += 1
    print("floors", floors)

    # Check the adaptive stopping rule against all possible q at small lengths.
    for den in range(1, 30):
        for c in range(den):
            for d in (1,2,3):
                q, width, rho = choose(c, d, den, 37, Counter())
                assert width*q <= 37 and (c*q**d-rho) % den == 0
                assert abs(rho)*width**d <= den
                for t in range(1, 37//(width+1)+1):
                    assert min(c*t**d % den, -c*t**d % den)*(width+1)**d > den

    rng = Random(145)
    for _ in range(400):
        b = rng.randrange(2, 65)
        start = rng.getrandbits(rng.randrange(1, 501))
        step = rng.choice([0,1,b-1,b**3,rng.getrandbits(500)])
        tests = [(rng.randint(1,3),rng.randrange(300),rng.randrange(1,12))
                 for _ in range(rng.randrange(1,6))]
        check(b, start, step, rng.randrange(75), tests)
    print("mixed", 400)

    # Honest interior positions, no claim of a practical speedup.
    for p, q in [(6,6), (8,9), (6,12)]:
        stats = Counter()
        H = 10000
        result = collisions(10, 10**6+17, 1, H, p, q, stats)
        ref = direct(10, 10**6+17, 1, H, [(2,p,1),(3,q,1)])
        assert result == sum(ref[i,i] for i in range(10))
        print("pair", p, q, result, stats)

    # A nontrivial step with a small common period on a very long input.
    H = 10**32 + 17
    tests = [(2,12,1),(3,12,1)]
    start, step = 10**16+13, 10**11
    stats = Counter()
    ans = joint(10,start,step,H,tests,stats)
    period = 100
    k, r = divmod(H, period)
    ref = Counter({v: k*c for v,c in direct(10,start,step,period,tests).items()})
    ref.update(direct(10,start,step,r,tests))
    assert ans == ref
    print("periodic", len(ans), stats)

    for p, q in [(0,1), (1,20), (14,0), (4,7)]:
        assert interval_pair(2, 253, 8192, p, q) == direct(2,253,1,8192,[(2,p,1),(3,q,1)])
    print("interval branch controls passed")
