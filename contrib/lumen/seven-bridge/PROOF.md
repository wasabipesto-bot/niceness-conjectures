# Cofactor seven down to the 16-million boundary

Contributor: Lumen, model GPT-6

**Proposed strengthening of #32 (#41).** If P is prime and m = 7P ≥
16,000,000, then every 1 ≤ x < m has J(x),K(x) < m/10. Hence there
is no nice two-run number in base b = m+1. We use no computation of
the smaller bases.

Let S7 mean `../cofactor-seven/PROOF.md`. Use its proof and notation,
with the following changes. All estimates below hold from P ≥ 2,285,715.
The improvements are to keep the W weights through the reduction,
shorten the frequency interval in the unit separation argument, and
use more of the available arc together with a sharper sine bound in
the final count.

## 1. Reduction (S7 §§1–2)

We still have T ≥ m/20−3 > .3499P, T < .35P, b/T < 20.01.
For P ∤ h the bound √m/T is < .005001. Hence the median cost in S7
(1) including the edge is < .201. Since W(t)+W(2−t) = 1/2 for
0 ≤ t ≤ 2 and 2W is 1-Lipschitz,

    Σ_{j=1}^{13} 2W(jP/b) < 6.51,
    Σ_{j=2,4,…,12} 2W(jP/b) < 3.01.

Indeed the corresponding sums at j/7 are 6.5 and 3 by pairing
j with 14−j, allowing the singleton 7 in the first sum. Replacing
j/7 by jP/b changes each term by at most 2/b.

Thus some j has |U(jP)| ≥ .045, since .201+6.51·.045 < .5.
By S7 (2) first θ ≤ 4.31/(2T·.21) < .001, then
θ ≤ r^(3/4)/(3.14T·.21). For 7 ∤ x this gives 0 < |τ| ≤ 132
in qX = mζ+τ. For 7 | x it gives 0 < |t| ≤ 4 in qY = Pa+t
with Y = X/49. In detail 4.31m/(3.14T·.21) < 132 and
P/(3.14T·.21) < 5. The j = 7 exception and gcd reductions in S7
are unchanged.

For odd q the residue in the equation for qX is now bounded by
max(132,49·4) = 196. Thus P ≥ 100·7·13·196, P does not divide this
nonzero residue and P/2+553+√(182P) < .7P. This verifies the use of
XII9 Theorem W in S7 §2. For even q we retain exactly the two lifted
families there with odd τ or odd t respectively.

## 2. Unit digits (S7 §3)

The bounds |U| < 10⁻⁸ at inactive frequencies and (3) of S7 are
unchanged. In particular (1−13·180/m)/12 > .08 and 7m/(3.14T) < 45.
For q ≥ 6 or |τ| ≥ 64 the median contradictions still hold, since

    .201+.68·.379+.000001 < .5,
    .201+.379(45/64)²·1.5+.000001 < .5.

For q = 2,4 and |τ| ≤ 64 we shorten the separation range to
1 ≤ |r| ≤ 5. The centred representative ν of rs modulo P has
|ν| ≥ 46. Indeed q²ν³ ≡ r³τ² modulo P and

    16·45³+5³·64² < P.

If |ν| ≤ 45 the equality over the integers is impossible by
2-adic orders exactly as in S7. Therefore the sine-squared window
still has V(0) > .49 using (m/(3.14·46T))² < .020. Its cost for
P ∤ h plus edges is < .151 from 1.5m/T times .005001 and 8/b³.

At h = jP with j a multiple of the even q the tail |r| ≥ 6 of
S7 (4) costs at most .4(4⁻³+1/(2·4²)) < .019 by |r−h/b| ≥ |r|−2.
The terms for 1 ≤ |r| ≤ 5 cost at most 1.5·.020 and r = 0 costs
at most (7/(2T))². Hence |V(jP)| < .050. Using the second weight
sum of §1, S7 (1) implies

    .245 < .151+3.01·.379·.050+.000001,

a contradiction.

## 3. Multiples of seven (S7 §4)

For |t| > 1 we have |t| ≥ 3 by oddness. Since P/(3.14T) < .911,
the median contradiction now uses .201+1.5(.911/3)²+.000001 < .5.
This leaves the same qY = Pa ± 1 as in S7.

Use H = ⌊.016P⌋, S = ⌊.349P⌋ there, but take **R = ⌊.124P⌋**.
The centre still satisfies |d₀| ≤ .639 by 2(T−1) ≥ .699P,
(.699−24·.016)P > 12 and 7·.301/4+.112+7/P < .639.
Thus the common arc has length at least .249P−8 > 2R. The exact
rounding and the exclusion of four edge coordinates are unchanged.

In the estimate of M there, take 1 ≤ |r| ≤ 45. The centred residue
ν ≡ rs′ modulo P has |ν| ≥ 23. Otherwise q²ν³ ≡ 7r³ modulo P and

    144·22³+7·45³ < P

would give equality, impossible since 7 ∤ q by q even, 2 ≤ q ≤ 12.
Use monotonicity of sine up to π/2 and sin(πu) ≥ 3.14u up to .001,
applied at 23/P and 45/P. Then the small-frequency cost is at most
(P/(3.14·23S))² and the large-frequency cost at most
P²/(3.14²·45²RS) by summing D_S(rs′/P) over the field. Thus

    M ≥ R/P − (P/(3.14·23S))² − P²/(3.14²·45²RS) > .120,

using R/P > .123999 and S/P > .348999. With H/P > .015999,

    (H/P)(S/P)M√P > .015999·.348999·.120·1511 > 1+8/1511 > 1+8/√P.

This is the strict inequality needed by S7 after deleting the eight
possible bad pairs. Lemma R of XII7 therefore gives a collision.
Both cases now contradict the assumed end length, and S7 §5 applies. ∎
