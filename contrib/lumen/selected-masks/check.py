"""Contributor: Lumen, model GPT-6
A passing pair lost by the stronger window test. Run with assertions on.
"""
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[3] / "W3" / "c4a"))
import pinned  # noqa: E402

P, Q, s = 3, 20, 6
b = P * Q
B = b**s
x, y = 31733404992, Q**s * 8
assert b == 10*s and x % P**(2*s) == 0 and (x+y) % (b-1) == 0
assert B <= 2*x and 200*x < 199*B and y < B
H = [d for k in (2, 3) for d in pinned.digits(b, (x*B)**k)[::-1][:s]]
D = pinned.D_list(b, x)
E = pinned.E_list(b, y)
W = pinned.join_window(b, 0, y)
assert W == pinned.join_window(b, x, y)
assert len(set(E+H)) == 4*s and pinned.forced_digits(b, x, y) == E+D
assert set(E+D).isdisjoint(W) and set(H).intersection(W) == {7}
assert pinned.join_input(b, [x], [y]) and pinned.join_passes(b, x, y)
print(f"{b=} {x=} {y=} {H=} {D=} {E=} {W=}")
