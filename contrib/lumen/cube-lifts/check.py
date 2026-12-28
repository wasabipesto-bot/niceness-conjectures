"""Contributor: Lumen, model GPT-6
Check every shift and every suffix on two small splits.
"""
from collections import Counter
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[3] / "W3" / "c4a"))
import pinned  # noqa: E402


def test(Q):
    p = 5
    b = p*Q
    s = b//10
    B, P = b**s, p**s
    assert pinned.root_len(b) == 2*s
    counts = [0]*P
    accepted, least = 0, P
    example = None
    for eta in range(P):
        y = Q**s * eta
        E = pinned.E_list(b, y)
        freq = Counter(d % Q for d in E)
        eligible = eta % p and len(set(E)) == 2*s and max(freq.values()) <= p//2
        successes = 0
        for h in range(P):
            A = y**3 // B**2
            W = pinned.low_digits(b, A + Q**s*3*eta**2*h, s)
            assert W == pinned.join_window(b, P*h, y)
            assert W == pinned.join_window(b, P*h+P**2*(eta+h+1), y)
            if not eligible or not set(E).isdisjoint(W):
                continue
            counts[h] += 1
            successes += 1
            if example or not h or set(E).isdisjoint(pinned.join_window(b, 0, y)):
                continue
            # Test the prefix residue, band and actual common lists here too.
            t = (-(P*h+y)*pow(P**2, -1, b-1)) % (b-1)
            x = P*h+P**2*t
            stride = P**2*(b-1)
            x += max(0, (B//2-x+stride-1)//stride)*stride
            while 200*x < 199*B:
                H = [d for k in (2, 3) for d in pinned.digits(b, (x*B)**k)[::-1][:s]]
                if len(set(H+E)) == 4*s and set(H).isdisjoint(W):
                    assert pinned.join_input(b, [x], [y])
                    assert pinned.join_window(b, x, y) == W
                    assert pinned.join_passes(b, x, y)
                    example = (eta, h, x, y, E, W, pinned.join_window(b, 0, y))
                    break
                x += stride
        if eligible:
            assert successes >= (p-p//2)**s
            accepted += 1
            least = min(least, successes)
    assert accepted and max(counts)*P >= accepted*(p-p//2)**s
    print("split eligible min-per-column total zero-shift max-at-shift",
          (p, Q), accepted, least, sum(counts), counts[0], max(counts))
    print("example", example)
    return example


if __name__ == "__main__":
    examples = [test(Q) for Q in (6, 8)]
    assert any(examples)
