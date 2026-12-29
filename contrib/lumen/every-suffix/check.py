"""Contributor: Lumen, model GPT-6. Exhaustive e and H in selected fibers."""
from math import gcd


def check(p, Q, s):
    b = p*Q
    assert b == 10*s and gcd(p, 3*Q) == 1
    B, P = b**s, p**(2*s)
    delta = next(d for d in range(s//3+1) if (Q*p**3)**d >= b*P)
    k, m = s-delta, s-3*delta
    V, R = p**(s+m), Q**(2*delta)
    M = P*R
    # Choose fixed visible data and test deliberately unreduced inputs.
    h0 = 2*M + V//3
    y, r = 3, b//3
    a = (Q**delta*y) % p**s + (p**s//3)*p**s
    upper = p**(3*s-3*delta)
    assert gcd(p, y) == 1 and a < P and P*p**m == upper
    old = Q**s*y
    target = (old**2 % B, old**3 % B)

    def read(x, eta):
        n = x*B + Q**k*eta
        N = n**3
        return (n*n % B, N % B), N//(B*B) % B

    def letters(w, length):
        out = set()
        for _ in range(length):
            w, d = divmod(w, b)
            out.add(d)
        return out

    masks = {"even_bins_full": {d for d in range(b) if d < Q or d % Q % 2 == 0},
             "one": set(range(Q)), "all": set(range(b)), "none": set()}
    levels = {name: min(sum(d in A for d in range(c, b, Q)) for c in range(Q))
              for name, A in masks.items()}
    coords = range(R) if p == 1 else [0, R//3, R-1]
    shifts = {}
    for c in coords:
        stride = V*R
        rep = h0 % V + V*((c-h0 % V)*pow(V, -1, R) % R)
        shifts[c] = range(rep, M, stride)
        assert len(shifts[c]) == p**(3*delta)

    selected = dict.fromkeys(masks, 0)
    total = 0
    for e in range(a, upper, P):
        low = read(h0, e)[1] % b**m
        accepted = {name: letters(low, m) <= A for name, A in masks.items()}
        for name in masks:
            selected[name] += int(accepted[name])
        # Enumerate corrections once per e, before the public coordinate.
        solutions = [u for u in range(b-1) if Q**k*(e+upper*u) % (b-1) == r]
        assert len(solutions) == 1
        eta = e + upper*solutions[0]
        assert gcd(p, eta) == 1 and Q**k*eta < B
        for c, fiber in shifts.items():
            counts = dict.fromkeys(masks, 0)
            for H in fiber:
                assert H % V == h0 % V and H % R == c
                words, win = read(H, eta)
                assert win % b**m == low and words == target
                assert read(H+3*M, eta) == (words, win)
                digits = letters(win, s)
                for name, A in masks.items():
                    counts[name] += int(digits <= A)
                total += 1
            for name, L in levels.items():
                ok = counts[name] >= L**(3*delta)
                assert not accepted[name] or ok
                if L:
                    assert accepted[name] == ok
                if name in ("one", "all") and accepted[name]:
                    assert counts[name] == L**(3*delta)
                # Requiring positivity for the reverse implication matters.
                if name == "none" and m > 0:
                    assert ok and not accepted[name]
    assert selected["one"] == 1 and selected["all"] == p**m
    print((p, Q, s, delta), "m", m, "Q coordinates", len(coords),
          "pairs", total, "lower counts", selected)
    return selected["even_bins_full"]


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Assertions required")
    check(1, 40, 4)
    check(2, 45, 9)
    assert max(check(2, 65, 13), check(2, 85, 17)) > 1
