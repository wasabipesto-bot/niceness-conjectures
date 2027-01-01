"""Contributor: Lumen, model GPT-6. Exact curved-unit and threshold diagnostics."""
from fractions import Fraction as F


def depth(a):
    return F(31, 100)+F(3, 10)/a


def accept(a, u, z):
    d = depth(a)
    return u <= 1-a*d+z or u >= 1-a*(1-d)-z


def pieces(a, h, u):
    # Y(t) = u + a*t + h*t^2/2 on [0,1], F=Y'.
    def Y(t):
        return u+a*t+h*t*t/2

    first = Y(depth(a)) <= 1
    if Y(1) < 1:
        return first, False
    # r at Y(r)=1 satisfies 1-r >= depth(a+h*r) exactly when
    # (a+0.69h)r >= 2(1-u) + 0.30 - 0.69a. Compare without a sqrt.
    c = F(69, 100)
    assert a+c*h > 0
    root_cut = (2*(1-u)+F(3, 10)-c*a)/(a+c*h)
    second = root_cut <= 0 or (root_cut <= 1 and Y(root_cut) <= 1)
    return first, second


def main():
    cases = changed = 0
    for j in range(40, 61):
        a = F(j, 60)
        for k in range(-3, 4):
            h = F(k, 60)
            if not F(2, 3) <= a+h <= 1:
                continue
            d = depth(a)
            ties = {1-a*d, 1-a*(1-d), 1-a-h/2, 1-a*d-h*d*d/2}
            for u in ties | {F(i, 100) for i in range(100)}:
                assert 0 <= u < 1
                f, s = pieces(a, h, u)
                assert not (f and s)
                assert accept(a, u, -2*abs(h)) <= (f or s) <= accept(a, u, 2*abs(h))
                changed += (f or s) != accept(a, u, 0)
                cases += 1
            if not h:
                assert pieces(a, h, 1-a*d) == (True, False)
                assert pieces(a, h, 1-a*(1-d)) == (False, True)
                assert pieces(a, h, 1-a) == (True, False)  # crossing at t=1
    a = F(3, 4)
    u = 1-a*depth(a)
    assert accept(a, u, 0) and not any(pieces(a, F(1, 40), u))
    assert pieces(a, 0, F(0)) == (True, False)  # no crossing
    print(f"{cases} exact quadratics, {changed} changes from the tangent test")
    print(f"Zero-margin failure at a={a}, h=1/40, u={u}")


if __name__ == "__main__":
    main()
