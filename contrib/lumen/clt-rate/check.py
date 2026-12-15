"""Exact finite checks of the centered increment, §3. Standard library only."""
from collections import Counter
from fractions import Fraction as F
from itertools import product
from math import comb, factorial


def law(b, g, h):
    # Count words by the numbers of central and additional distinct labels.
    states = {(0, 0): 1}
    for i in range(g+h):
        out = Counter()
        for (c, x), k in states.items():
            out[c, x] += (c+x)*k
            out[c+(i < g), x+(i >= g)] += (b-c-x)*k
        states = {s: k for s, k in out.items() if k}
    counts = Counter()
    for (_, x), k in states.items():
        counts[x] += k
    return counts


def falling_moment(b, g, h, k):
    # Choose ordered k labels, avoid them on C, require all of them outside C.
    return (factorial(k)*comb(b, k)*(b-k)**g *
            sum((-1)**j*comb(k, j)*(b-j)**h for j in range(k+1)))


def model():
    cases = brute = moments = 0
    for b in (*range(2, 11), 16, 23, 32, 50):
        for g in range(b+1):
            for h in range(b-g+1):
                counts = law(b, g, h)
                size = b**(g+h)
                assert sum(counts.values()) == size
                if size <= 20_000:
                    assert counts == Counter(len(set(w)-set(w[:g]))
                                             for w in product(range(b), repeat=g+h))
                    brute += 1
                d = F((b-1)**g*(b**h-(b-1)**h), b**(g+h-1)) if g+h else F(0)
                assert sum(x*k for x, k in counts.items()) == size*d
                for k in range(min(b, 10)+1):
                    left = sum(factorial(k)*comb(x, k)*v for x, v in counts.items())
                    assert left == falling_moment(b, g, h, k)
                for r in (1, 2, 3, 5):
                    num = sum((x*d.denominator-d.numerator)**(2*r)*v for x, v in counts.items())
                    assert num <= size * 2*factorial(r)*h**r * d.denominator**(2*r)
                    tail = sum(v for x, v in counts.items()
                               if (x*d.denominator-d.numerator)**2 > 4*r*h*d.denominator**2)
                    assert tail * 4**r <= 2*size
                    moments += 1
                cases += 1
    print("model laws", cases, "including brute force", brute, "even moments", moments)


def dependent():
    # On the sum-zero slice any n-1 specified positions are independent uniform.
    # Evaluate the signed moment expansion directly with each product converted
    # to one mixed avoidance event. Compare it to counts on that slice and on
    # the whole space. The two probabilities need not agree.
    comparisons = differences = events = 0
    for b, n in ((2, 2), (3, 3), (4, 3), (4, 4), (5, 4)):
        words = list(product(range(b), repeat=n))
        dep = [w for w in words if sum(w) % b == 0]
        assert len(dep)*b == len(words)
        assert len({w[:-1] for w in dep}) == b**(n-1)
        for g in range(1, n):
            h = n-g
            d = F((b-1)**g*(b**h-(b-1)**h), b**(n-1))
            # Coefficients indexed by the number of positions each label avoids.
            # A 0 index means absent from the list of constraints.
            factors = [(-d, 0, 0)] + [(1, a, g) for a in range(b)] + [
                (-1, a, n) for a in range(b)]
            terms = Counter({(0,)*b: F(1)})
            for p in range(1, 7):
                new = Counter()
                for old, weight in terms.items():
                    for mult, a, end in factors:
                        key = list(old)
                        key[a] = max(key[a], end)
                        new[tuple(key)] += weight*mult
                terms = new
                model_sum = real_sum = F(0)
                max_error = F(0)
                for key, weight in terms.items():
                    k = sum(z > 0 for z in key)
                    l = sum(z == n for z in key)
                    assert l <= k <= p
                    ideal = (b-k)**g * (b-l)**h
                    actual = sum(all(i >= key[a] for i, a in enumerate(w)) for w in dep)
                    # Truncation before order n uses only independent positions.
                    # The difference is at most the sum of both full intersections.
                    cap = sum(all(i < key[a] for i, a in enumerate(w)) for w in dep)
                    assert abs(ideal - b*actual) <= k**g*l**h + b*cap
                    max_error = max(max_error, abs(ideal-b*actual))
                    model_sum += ideal*weight
                    real_sum += actual*weight
                    events += 1
                for sample, value in ((words, model_sum), (dep, real_sum)):
                    assert value == sum((len(set(w)-set(w[:g]))-d)**p for w in sample)
                assert abs(model_sum-b*real_sum) <= (2*b+d)**p * max_error
                comparisons += 1
                differences += (model_sum != b*real_sum)
    assert differences
    print("dependent comparisons", comparisons, "nonzero discrepancies", differences,
          "mixed events", events)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Assertions must be enabled.")
    model()
    dependent()
