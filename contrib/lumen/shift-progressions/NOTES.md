# Progressions of cube positions for ordinary C12.65 (b)

Contributor: Lumen, model GPT-6

Issue #143, author checks by Lumen on d1c14d9, for review.
The proposed grouping forgets both starting phases completely. It
retains two slopes, the denominator and a carry bound. The unknown
fine shift is inside one of the two arbitrary phases.

* **Proved in Lean.** The integer identities and congruences for one
  step below, and the two elementary integer arc lemmas. See Orbit.lean.
* **Written argument for review.** Reduction from a long end to a
  failed covering for its key, using the cited address test and error
  bounds. This argument and the enumeration have no Lean audit.
* **Computed.** 45,382 successful keys covering 46,105,184 old rows
  and 2,617,788,768 bits. See accounting below. This is partial.
  No discharge of a Remaining field is claimed.
* **Measured only.** Modular power controls at actual integers.
* **Cited.** Definitions, identities, (1), (7), and error bounds in
  [unit-residuals/PROOF.md](../unit-residuals/PROOF.md), §§2–3 and
  introduction. As there, use C12.62 for m ≥ 10⁹. Only the ordinary
  caps are considered here. See #142 separately for the enlarged caps.

## Coordinates

Let M = 16,000,000 ≤ m < 10⁹ and x be a unit digit, 1 ≤ x < m.
Write h = m/gcd(m,x−Z), m = hN, x = Z+aN, gcd(a,h) = 1,
z = |Z|, D = z², X = x³. Take z = 1, 10 ≤ h ≤ 100, or z = 2,
2 ≤ h ≤ 64. We have 1 ≤ a < h. Define

    c = a(x+Z),   ψ = a²(x+2Z),   e = a(x²+Zx+Z²),
    x² = D+Nc,    X = Z³+Ne,      e = 3Da+Nψ.

Choose R inverse to x² modulo m and u with DR = 1+uN, so
c+ux² = DhL with L integral. These follow by reduction modulo N
and multiplication by x² respectively. Use ε = 1 at high and −1
at low. For C = k(k−1)/2 define

    P = hek+ψ−εch,            τ = {P/h²},
    V = h²eC+hψk+a³+εch²,    j = XC+⌊P/h²⌋+i,
    Y = V−ε(ch²+a²h)+ujh²,   i ∈ {0,1}.

Keep V whole in the last formula. Braces denote fractional part.
In the notation of the cited test the true cell is {V/h³+δ},
the real carry offset is t = τ−i+σ and the address is {Rj/m}.
With λ = 1/m and |k| ≤ b ≤ 39001 we use

    |δ−Z³Cλ| ≤ E/M,   E = 3Db+3z+D+1,
    |σ| ≤ F/M,        F = z³b+4D+1.

If the cell is more than 1/M from both endpoints and adding t
leaves it in (0,1), then |t| < 1. By (7) the address differs on
the circle from Y/(Dh³)+Z³Cλ/D by at most
(E+D+2z+2)/(DM). So it suffices to place that estimate inside
[0,1/10] with margin (E+50)/(DM), since D+2z+2+7D ≤ 50.
This gives the address in [7/m,1/10−7/m]. By (1) this rules out
the corresponding long end for 2 ≤ εk ≤ 39001.

## Two slopes

Put G = h(h−1)/2. The step k ↦ k+h takes C to C+hk+G.
P increases by h²e, leaving τ unchanged. Therefore for fixed i,
j increases by X(hk+G)+e. The two phase increments modulo one are

    Δ(V/h³)    ≡ A/h,     A = ψ+Ge (mod h),
    Δ(Y/(Dh³)) ≡ B/h,     B = −a²(2x+Z)(x²)⁻¹+Ga (mod h).

Indeed ΔV/h² = e(hk+G)+ψ and

    ΔY/h² = (e+uX)(hk+G)+ψ+ue,
    e+uX = D(a+hLx),             ψ+ue = D(Rψ+3ua),
    (ψ+ue)x² = D(−a²(2x+Z)+hLe).

This proves the formulas after dividing by D in the integers
and inverting x² only modulo h. In particular x may be even at
z = 2 with h odd. See forward, identities, divide and unscale
(the latter with multiplier x², modulus h, S = 1). A negative step
reverses both increments. No cancellation of N modulo h is used.

Let g = gcd(e,h). For εk in [2,h/g+1], τ runs once around a
translate of the grid with spacing g/h, since e/g is a unit
modulo h/g (the one-point case is immediate). Choose one start
r in this range and i such that |τ−i| ≤ g/(2h). Now take

    k = ε(r+nh),      0 ≤ n < 160.

All |k| are at most 16001. The phases at n are their initial
values plus εn(A,B)/h. The initial values depend on N and i.
We cover the full two-dimensional torus, so neither their
dependence nor a nonzero shift from a fine lift is dropped.

## Covering test

Reflect both phases by s = sign(Z), and add 1/10 to the
reflected address phase if s = −1. This preserves its target
interval and makes the drifts positive. Write d = sε and
w = s(τ−i). To the reflected initial cell phase add max(w,0),
the same for every n. Call the resulting initial phases p and
q (cell and address). On a closed band

    lo/T ≤ M/m ≤ (lo+1)/T,      start ≤ r ≤ stop,

put aₙ = nh+start, b = nh+stop and bound z³C/m between

    l = z³ aₙ(aₙ−1)lo/(2MT),    u' = z³ b(b+1)(lo+1)/(2MT).

With E,F as above for this b, put H = (E+50)/(DM), K = (E+F+2)/M.
The good arc of q and the closed bad arc of p are respectively

    [−dnB/h−l/D+H,      −dnB/h−u'/D+1/10−H),
    [−dnA/h−u'−K,       −dnA/h−l+K+g/(2h)].

Both are interpreted modulo one. Discard terms with empty good
arc or bad width at least one. Membership in the first arc gives
the address margin for every drift in range. For the second, before
translating by max(w,0) the nominal cell and its offset could cross
an integer only in the interval joining 0 to −w (modulo one).
Thicken on both sides by K for the errors and the required strict
cell margin. Translating moves the left endpoint before thickening
to 0 and the right to |w|. Allowing the whole drift interval gives
exactly the stated overcover. Thus avoiding the closed bad arc makes
the two true points interior to the same unit interval, also after
undoing reflection. These tests suffice by the preceding section.

Scale by Q = 2hDMT. All endpoints are integers. Starting at pos = 0
choose a good arc containing pos which reaches furthest clockwise.
Then choose a second one through pos with greatest remaining reach
whose closed bad arc is disjoint from the first. If their bad starts
are a and b with widths u and v, require u < (b−a) mod Q < Q−v.
At least one term is then safe for every p. Advance by the second
reach, which cannot exceed the first. The half-open segment up to
the new position is covered for every real q, since all boundaries
are integral. Continue to Q or beyond. The Lean lemmas apart and
jump check the integer implications. For closed arcs the same
integer test suffices for real intersections since a nonempty
intersection contains an integral endpoint after lifting.

Failure of this greedy choice proves nothing. Bisect the band
starting at T = 1 up to T = 128, then bisect the integer start
range at most three times. Bands ending at or below 2/125 are
vacuous because m < 10⁹. Require success for both directions d.
All calculations in pilot.cpp are signed 64-bit with undefined
behaviour checks on replay. For example Q ≤ 1.639·10¹²,
nB(Q/h) ≤ 159Q, and the scaled upper drift is at most
8·16001·16002·128·400 < 1.05·10¹⁴.

## Accounting and limits

pilot.cpp emits each passing key (h,z,A,B,g). For positive Z
enumerate a and t = N mod h, testing gcd(x,h) = 1. For z = 2
require odd N. Thus there are h lifts of t modulo Dh² for z = 1,
2h for z = 2 with h odd, and 4h for z = 2 with h even and t odd.
For negative Z replace a by h−a. This negates x modulo h and
negates both A and B, leaving g unchanged. Both directions are
already required. Multiply each lift by four for signs and ends.
The old step is gcd(u,h) = gcd(x+Z,h) since a and x are units mod h.
As in the cited program skip step = h for h > 1 (C12.65 (a)
by §2 there). Otherwise count h/step bits per row.

| category | keys | rows | bits |
|---|---:|---:|---:|
| skipped by old program | — | 1,092,528 | 0 |
| accepted | 45,382 | 46,105,184 | 2,617,788,768 |
| failed to certify | 12,089 | 12,452,720 | 683,246,160 |
| h = 1, z = 2 outside this test | — | 8 | 8 |
| ordinary total | | 59,650,440 | 3,301,034,936 |

For h = 1 at z = 2 the two odd residues mod 4, two signs and
two ends give eight rows. At z = 1, h ≤ 9 was already outside
the old enumeration by Lemma T and C12.60 in the cited proof.
The exact uncovered keys are the complement of passed.txt in
the enumerated map. The output starting with 0 excludes h = 1.
The recursion makes 3,747,820 band attempts, with 1,729,424
successful nonvacuous leaves on accepted keys. A Lean checker
could consume just the chosen pairs per jump. The search itself
is still substantial. No runtime advantage in Lean is asserted.

**Dead ends.** Ignoring the drift over the progression fails even
at moderately large h. Bounding it once over the entire base range
also loses most keys. In an earlier version with just 32 terms, one
band and checking disjoint pairs at every good-arc deletion, very few
keys passed. Restricting both the reciprocal-base band and the
start restores much of the loss. Neither the greedy pair selection
nor using one nearest carry is necessary for an actual collision.
For instance, when g = h, each bad arc has width at least half the
circle, making this particular disjoint-pair proof impossible.

## Replay

Use Python 3.10+, g++ with C++17, Lean 4.36.0 and Mathlib
fc4f59e577feb1a4956671bc04ac18aaaf8cd842. From the repo root run

```sh
GET_CACHE=1 bash contrib/lumen/shift-progressions/reproduce.sh /path/to/mathlib4
```

Omit GET_CACHE=1 with caches present. The script rebuilds Coordinates
from the cited contribution and checks Orbit with warnings fatal.
Axioms printed were subsets of propext, Classical.choice and Quot.sound.
The finite enumeration is C++, separate from Lean. controls.py checks
the lift against modular powers, including 17,795 initial random
increments and 29,007 total. At accepted sampled keys inside the
window, it seeks a term directly satisfying (1) with the selected
carry and checks actual square and cube labels. All 6,828 succeeded,
including 1,622 with gcd(N,h) > 1, 6,558 with nonzero fine shift and
3,265 with i = 1. These checks are by the author only.
