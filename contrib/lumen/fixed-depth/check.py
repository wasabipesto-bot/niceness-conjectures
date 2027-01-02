"""Contributor: Lumen, model GPT-6. Exact worst-case populations and controls."""
from fractions import Fraction as F
from math import ceil, floor


def density(j):
    return F(1, 2*200**j) + F(1, 400**j)


def main():
    assert density(1) == F(1, 200)
    transitions = ties = swallowed = 0
    for n in range(1, 33):
        T = max(60000, 20**(n-1))
        low = max((700*10000**8)**2, (32*T**4)**5, 1000*(1000+4*n))
        for b in (low, low+1, low+199):
            m = ceil(F(b, 200))
            B = b
            for j in range(1, n+1):
                assert m >= B*density(j)
                if j == n:
                    break
                assert T*T >= 400**j and 1000*(1000+4*j) <= b
                ties += T*T == 400**j
                assert (density(j)-F(1, 2*400**j))/200 == density(j+1)
                # Maximal integer loss, then minimal integer growth per parent.
                m = (m-floor(F(B, 2*T*T)))*ceil(F(b, 200))
                B *= b
                transitions += 1
        # A fixed parameter can eventually charge every parent of a
        # population at the claimed lower density. No realizability assumed.
        if F(1, 2*60000**2) >= density(n):
            swallowed += 1
    assert swallowed > 0 and ties > 0
    print(f"96 runs, {transitions} transitions, {ties} tight error budgets")
    print(f"{swallowed} fixed-parameter controls can exhaust the lower density")


if __name__ == "__main__":
    main()
