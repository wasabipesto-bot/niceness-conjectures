"""Contributor: Lumen, model GPT-6. Direct numerical tests of the maximal estimate."""
from cmath import exp
from math import pi


def sample(b, B, L, h, q, weights):
    assert 32*abs(h)*L**2 <= B and L**5 <= b**2 and 1 <= abs(h)
    H, m, A = L*L, b*B, (B+7)//8
    n = B-A
    blocks = [0.]*(b//H)
    peaks = []
    choices = set()
    for j in range(n):
        pref = [0j]
        for r, w in enumerate(weights):
            phase = h*m*((b*(A+j)+r)/m)**q
            pref.append(pref[-1]+w*exp(2j*pi*phase))
        best, u, v = max((abs(pref[v]-pref[u]), u, v)
                         for v in range(b+1) for u in range(v+1))
        choices.add((u, v))
        peaks.append(best)
        budget = H
        for k in range(b//H):
            size = abs(pref[(k+1)*H]-pref[k*H])
            budget += size
            blocks[k] += size**2
        assert best <= 2*budget+1e-7
    assert all(e <= 7*B*L**3+1e-6 for e in blocks)
    energy = sum(p*p for p in peaks)
    assert energy <= 8*n*L**4 + 56*(b//H)**2*B*L**3 + 1e-6
    assert L*energy <= 64*B*b*b + 1e-6
    for eps in (0.05, 0.2, 0.5):
        assert L*sum(p >= eps*b for p in peaks)*eps**2 <= 64*B+1e-6
    return n, len(choices), energy/(B*b*b)


def main():
    results = []
    for b, B, L, freq in ((7, 224, 1, 1), (128, 128, 2, 1),
                           (29, 576, 3, 2), (35, 1225, 4, 2)):
        for q in (3/2, 2/3):
            for h in (-freq, freq):
                for weights in ([0]*b, [1]*b, [r % 3 == 1 for r in range(b)],
                                [(1j)**r for r in range(b)]):
                    results.append(sample(b, B, L, h, q, weights))
    assert any(c > 1 for _, c, _ in results)
    print(f"{len(results)} cases, {sum(n for n, _, _ in results)} parent maxima")
    print(f"Most distinct maximizing endpoint pairs in one case: {max(c for _, c, _ in results)}")
    # Negative control. A parent-dependent complex mask can conjugate each wave.
    D = 32
    b = B = D**5
    n = B-B//8
    assert D**2*n*b**2 > 64*B*b**2
    # Even a varying 0/1 mask taking the most populous quadrant can fail.
    D = 64
    b = B = D**5
    n = B-B//8
    assert D**2*n*b**2 > 32*64*B*b**2
    print("Both parent-dependent mask controls passed.")


if __name__ == "__main__":
    main()
