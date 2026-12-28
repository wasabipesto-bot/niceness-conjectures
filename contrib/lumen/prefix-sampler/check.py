"""Contributor: Lumen, model GPT-6. Exact checks of the conditional grid draws."""
from collections import defaultdict
from fractions import Fraction as Rat
from math import gcd
from pathlib import Path
from random import Random
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[3] / "W3" / "c4a"))
import pinned  # noqa: E402


def ceil_div(a, b):
    return -(-a // b)


class Grid:
    """Use integer indices, including in cells with enormous cardinality."""
    def __init__(self, b, P, residue):
        assert b % 10 == 0 and b % P == 0 and P >= 3 and gcd(P, b//P) == 1
        self.b, self.s = b, b//10
        self.B = b**self.s
        M = P**(2*self.s)
        self.off = M * ((residue * pow(M, -1, b-1)) % (b-1))
        self.step = M * (b-1)
        self.grid = range(ceil_div(self.B-2*self.off, 2*self.step),
                          ceil_div(199*self.B-200*self.off, 200*self.step))

    def x(self, j):
        return self.off + self.step*j

    def key(self, j, i):
        return tuple(self.x(j)**a // self.b**(a*self.s-i) for a in (2, 3))

    def lower(self, i, key, lo=None):
        # Both components are nondecreasing, hence tuple order suffices.
        l = self.grid.start if lo is None else lo
        r = self.grid.stop
        while l < r:
            m = (l+r)//2
            if self.key(m, i) < key:
                l = m+1
            else:
                r = m
        return l

    def cell(self, j, i):
        p, q = self.key(j, i)
        return range(self.lower(i, (p, q)), self.lower(i, (p, q+1), j))

    def clean(self, j, i, A, Z, slots):
        p, q = self.key(j, i)
        used = set()
        for level in range(i, 0, -1):
            p, u = divmod(p, self.b)
            q, v = divmod(q, self.b)
            if u not in (A if level in slots else Z) or v not in Z:
                return False
            used.update((u, v))
        return len(used) == 2*i

    def pool(self, cell, i, A, Z, slots):
        # Jump over whole children. Each is one interval of indices.
        l = cell.start
        while l < cell.stop:
            p, q = self.key(l, i+2)
            r = min(cell.stop, self.lower(i+2, (p, q+1), l))
            assert r > l
            if self.clean(l, i+2, A, Z, slots):
                yield range(l, r)
            l = r

    def accept(self, j, A, Z, slots):
        if not self.clean(j, self.s, A, Z, slots):
            return False
        D = pinned.D_list(self.b, self.x(j))
        return len(set(D)) == len(D) and A <= set(D) <= Z | A


def draw(rng, pools, b):
    n = sum(p.stop-p.start for p in pools)
    if n == 0:
        return None
    for _ in range(b):
        j = rng.getrandbits((n-1).bit_length())
        if j < n:
            for p in pools:
                if j < p.stop-p.start:
                    return p.start+j
                j -= p.stop-p.start
            raise AssertionError("index outside pool")
    return None


def trial(g, A, Z, h, R, rng):
    """One trial with given public data and cutoffs. Supply fair bits for the law."""
    available = [i for i in range(2, g.s+1, 2) if g.s <= 3*i <= 2*g.s]
    if len(A) > len(available) or not 0 <= h <= R <= g.s or h % 2 or R % 2:
        return None
    slots = set(available[:len(A)])
    if any(not h < i <= R for i in slots):
        return None
    j = draw(rng, [g.grid], g.b)
    if j is None or not g.clean(j, h, A, Z, slots):
        return None
    for i in range(h, R, 2):
        j = draw(rng, list(g.pool(g.cell(j, i), i, A, Z, slots)), g.b)
        if j is None:
            return None
    return g.x(j) if g.accept(j, A, Z, slots) else None


def check_law(g, Z, A, h, R):
    slots = set([2, 4][:len(A)])
    # Independent direct digit read from the left endpoint.
    def valid(j, i):
        n = g.x(j)*g.B
        sq, cu = (pinned.digits(g.b, n**a)[::-1][:i] for a in (2, 3))
        return (len(set(sq+cu)) == 2*i and set(cu) <= Z and
                all(v in (A if l in slots else Z) for l, v in enumerate(sq, 1)))

    full = {j for j in g.grid if valid(j, g.s)}
    assert full == {j for j in g.grid if g.clean(j, g.s, A, Z, slots)}
    law = {j: Rat(1, len(g.grid)) for j in g.grid if valid(j, h)}
    formula = law.copy()
    for i in range(h, R, 2):
        groups = defaultdict(list)
        for j in law:
            groups[g.key(j, i)].append(j)
        out = {}
        for group in groups.values():
            cell = g.cell(group[0], i)
            assert list(cell) == group
            good = [j for j in group if valid(j, i+2)]
            assert good == [j for p in g.pool(cell, i, A, Z, slots) for j in p]
            for j in good:
                out[j] = sum(law[k] for k in group)/len(good)
                formula[j] *= Rat(len(group), len(good))
                assert out[j] == formula[j]
        law = out
    assert full <= law.keys()
    good = {j for j in full if g.accept(j, A, Z, slots)}
    for j in good:
        x = g.x(j)
        assert x % (g.b-1) == g.off % (g.b-1) and x % 3**(2*g.s) == 0
        assert pinned.join_input(g.b, [x], [])
    mass = sum(law[j] for j in good)
    assert 0 <= mass <= sum(law.values()) <= 1
    return len(law), len(full), len(good), mass


if __name__ == "__main__":
    g = Grid(60, 3, 0)
    Z = {i for i in range(60) if i % 4 != 3}
    for A, expected in [(set(), (41, 5, 5, Rat(5, 217))),
                        ({59}, (4, 1, 1, Rat(1, 8))),
                        ({7}, (2, 0, 0, Rat(0)))]:
        stats = check_law(g, Z, A, 0, 4)
        assert stats == expected
        rng = Random(217)
        outputs = {trial(g, A, Z, 0, 4, rng) for _ in range(256)} - {None}
        assert len(outputs) <= stats[2]
        for x in outputs:
            D = pinned.D_list(g.b, x)
            assert A <= set(D) <= A | Z and len(D) == len(set(D))
        print("grid", len(g.grid), "markers", sorted(A), "law", *stats)
