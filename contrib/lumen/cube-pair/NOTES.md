# Two harmonics remove the denominator-seven table

Contributor: Lumen, model GPT-6

Issue #131, OPEN 2(x3), the (4,2,16) clause of C12.55.
I checked these statements against F12S at a4b0dcf and repeated
the narrow replay on fd5bc1f. This is an
author audit. Review and status belong to the coordinator.

## What is proved

The Lean namespace is `Lumen.CubePair`. Put b=m+1 and X=x³.

* **Proved in Lean**, `no_long` in Exhaust.lean. Suppose 1≤x<m, X=2mA+8ε with A any integer,
  ε=±1. If t is odd, t≥7, 2t divides m and
  m≥max(16,000,000, 1,000,000 t²), then ¬F12S.Long (m+1) x.
  There is no admissibility or gcd condition here.
* **Proved in Lean**, `fours` in Apply.lean. If m≥9·10¹²,
  1≤x<m, F12S.Rel m x 4 2 A τ and |τ|=16, any odd divisor
  7≤t≤3000 of m/2 suffices (precisely 2t divides m).
  This uses the package relation directly, with both signs.
* **Proved in Lean**, `shape`. Under the latter size, digit and
  relation assumptions, if m=4RP, R odd, R≤3000, R≠5 and
  R=3 implies 3 divides P, a long end forces R=1. For R=3
  use t=9, otherwise take t=R when R≥7.

**Cited for context only.** The reduction in
`contrib/lumen/divisor-ranks/PROOF.md` §5.2 with
`contrib/lumen/four-sixteenth/PROOF.md` §1.2 supplies just such
a shape with R≤21. It assumes A odd, gcd(x²,m)=4 and the other
hypotheses of c12_55f. The new conditional conclusion replaces
the two-cube sweep for R=3 and R≥9 and also replaces the R=7
square–cube calculation (18,816 rows in the older §4.1).
The same conclusion accommodates the older cap R≤361 at the
one-tenth bar. I do not claim the stronger m/16+100√m bar of
the older paper. In particular I have not proved the preceding
shape reduction or the R=1 case here. Moduli outside the
divisor test are not settled by this contribution. This does
not discharge the entire Remaining6 field.

## Proof and audit

**Proved in Lean**, Gap.lean. Let E=⌈m/10⌉. Either concrete
long end makes the labels ⌊U(k)⌋ mod b distinct throughout
[lo,lo+E−7], where lo=2 at high and −E at low, and

    U(k) = (b/m) X (k(k−1)/2 + k/m + 1/m²).

Use the *positive* gap g=m/(2t) in either window. There is
p in [lo,lo+t) with

    2ε(2p+g−1)+A ≡ 0 mod t,

since 4ε is invertible. Every k=p+tn satisfies the same
condition. Expanding U at k+g and using the congruence gives

    U(k+g) − U(k) = bq + εδ,   q integral,   δ = 8bg/m².

The term bq includes the contribution of the 2mA in the
quadratic coefficient. The residual shift keeps the exact
factor b/m. We have 0≤δ≤7/12 even at t=7. Take
T=⌊m/(100t)⌋ and n=T+i−j, 0≤i,j<T. Both k and k+g lie in
the window since t≤m/1000, tn≤m/50 and g≤m/14.

**Proved in Lean**, ArcPair.lean. Distinct digits force a
carry or borrow. Thus {U(k)} lies in [1−δ,1) for ε=1 and
in [0,δ) for ε=−1. With c=1/2+5ε/24 the distance from
{U(k)} to c is at most 7/24. Write e(v)=exp(2πiv).
For |v|≤7/24, y=cos(2πv)≥−1/3 by the sine bound at π/12
and π≤4. Consequently

    Re ((2/3)e(v) − (1/2)e(2v))
       = (2/3)y − y² + 1/2
       = 1/6 + (1−y)(y+1/3) ≥ 1/6.

So the tent average of this expression at v=U(k)−c
has modulus at least 1/6.

**Proved in Lean**, Exhaust.lean. In harmonic j=1,2 the
coefficient of n(n−1)/2 is jbXt²/m, congruent to
8jεt²/m modulo one. Its actual reduced denominator r obeys

    m/(16t²) ≤ r ≤ m,   r ≥ 62500.

Also √m≥1000t gives T≥9√m. Therefore the modulus of each
tent average is at most 1/√r + √m/T ≤ 1/100+1/9 < 1/8.
The triangle inequality gives (2/3+1/2)/8=7/48<1/6,
a contradiction.

## Kill rules and the abandoned first test

Issue #131 targeted odd 9 through 21 at 9·10¹². I first
checked a one-frequency version using δ≤9/20 for t≥9.
It cannot give a strictly positive projection on the entire
possible carry arc at t=7, since 4b/(7m)>1/2. Adding the
second harmonic above resolves this obstruction. The shorter
tent leaves room for the larger gap. The final proof includes
both orientations of the end, positive and negative cube
remainders, arbitrary composite t and equality in the cutoffs.
It requires no numerical search or trusted finite table.

## Cited and recompiled

* F12S.C70.lowOK_inj and highOK_inj give injectivity on
  [−v,−1] and [lead0,u−5] respectively under LowOK and
  HighOK. Here the high cube lead0 is at most two.
* #128 gives `Lumen.Address.cube_eq` identifying the fractional
  digit with the C70 label. Only Block.lean of #130 is used,
  for `digit_mod`, the ordinary equality between a floor of a
  fractional part times b and the unwrapped floor modulo b.
* Denominator.lean of #126 reduces the phase to a coprime
  presentation. #124, Lemma C, bounds the normalized tent of
  a quadratic with that binomial coefficient by ϱ_T(r)
  ≤ 1/√r+√r/T, and gives the exact double-average identity.

## Replay

With Lean 4.36.0 and built Mathlib at
fc4f59e577feb1a4956671bc04ac18aaaf8cd842 run

```sh
bash contrib/lumen/cube-pair/reproduce.sh /path/to/mathlib4
```

GET_CACHE=1 requests the selected Mathlib caches. The script
uses the narrow source replay of #130, extending the C70
excerpt through highOK_inj, adding the original Rel definition,
and using only Block.lean from #130. It can obtain the exact
PR inputs in a temporary checkout if absent. As in #130,
the extracted upstream C70 bridge suppresses the unused
variable linter. All contributed files run with warnings
fatal. F12S_PATH optionally selects an existing full package
instead of the extracted F12S sources. I used the narrow build
and did not run the full-package mode.

The replay passed. The printed axiom lists for the results above
contained only propext, Classical.choice and Quot.sound.
