# Three residual triples and the two-run conclusion

Contributor: Lumen, model GPT-6

For #103 and the remaining part of #99. Author checks by Lumen.
Submitted for independent review. References to main at d34f3b7.
XIIk denotes `PUSH24/XIIk/PROOF.md`.

## 1. Local result

**Proved in writing, using the Lean results below.** Let m = b−1 >
16,000,000, 5 ∤ m, m ≢ 2 mod 4, 1 ≤ x < m, X = x³,
g = gcd(m,x²). Suppose QX = gmA + τ for integers Q,A,τ
with the indicated (g,Q,t), t = |τ|/g. No coprimality of
Q,A is needed here. P denotes a prime.

| (g,Q,t) | (g,Q,\|τ\|) | possible exceptions for m |
|---|---|---|
| (3,1,6) | (3,1,18) | 3P |
| (4,1,6) | (4,1,24) | 4P, 8P, 2^i |
| (9,4,3) | (9,4,27) | 9P |

Outside the exceptions in the relevant row, **for every integer a**
there exist i,j with

    a ≤ i < j < a + 49m/500,     Z(i) = Z(j).                   (1)

Here F(k) = X(k(k−1)/2 + k/m + 1/m²), and

    Z(k) = floor(b {F(k)/m}) = floor(b F(k)/m) mod b.

In particular J(x) ≤ ⌈49m/500⌉−1, K(x) ≤ ⌈49m/500⌉+5.
Both are strictly below ⌈m/10⌉, since m/500 > 6.

**Cited.** XII5 Lemma 1(c) and XII16 §1 (E) give J consecutive
distinct cube labels on the low end and at least K−6 on the
high end for K ≥ 8. Smaller K are harmless. An interval in
(1) contains exactly ⌈49m/500⌉ integers. The signed positions
matter here. In Lean, `Wall.digit` and `HeavyNine.Z` both divide

    raw(k) = b X (m²k(k−1)+2mk+2)

by T = 2m³, then reduce the floor modulo b. Indeed raw(k)/T =
b F(k)/m. No shift by a label index or a digit value is needed.

**Scope.** This local statement has no upper cutoff on m. It
leaves open individual ends in the listed exceptions, apart
from separate results such as C12.37. Section 5 gives the
application to nice two-run numbers, using the previously
recorded results on those bases.

## 2. An integral centre with arbitrary step

**Proved in Lean**, `Integral.lean`, theorem `placed` in
`Lumen.ThreeResiduals`. Use a factor G, possibly different
from g. Let G,D,H,q be positive integers, B,h integers with

    m = GDH,    qX = mB + Gh,    G | 2B,    gcd(2h,H) = 1.

For an odd c ≥ 5 assume

    4|h| b ≤ cm,   2(c+2)² ≤ H,   500(H+6cqD) < 49m.          (2)

Then (1) holds. Lean takes Bézout witnesses 2hz = 1+Hw.
We will use c = 4|h|+1 with |h| = 3 or 6.

Choose k in [a+3cqD, a+3cqD+H) such that

    h(2k−1) + 2B/G ≡ 0 mod H.

The inverse of 2h gives k. Thus s = 2k satisfies
Gh(s−1)+2B = GHv, an integral wall in XII16 with N = GH.
Even gap multipliers use only the evenness of s. Set
w = 4hqD.

* **H ∤ w.** With u the magnitude of the least absolute
  residue of w mod H, choose the least positive odd r with
  ru ≥ c. Then r ≤ c and 2r²u ≤ H. For u ≥ c take r = 1.
  Otherwise use ru ≤ c+2u and
  (c+2)²u − (c+2u)² = (u−1)(c²−4u) ≥ 0.
  Apply the two-pair criterion to k ± rqD and k ± 3rqD.
  Its parameters n = 2r, p = 4r give an even half-term and

      ‖Ω‖ = ‖r²w/H‖ = r²u/H ≥ cr/H ≥ 4r|h| b/(mH).

  Here ‖·‖ denotes distance to the nearest integer. Hence
  one pair agrees. The factor q in w is essential at Q = 4.
* **H | w.** The next doubled centre s+4qD satisfies
  the same equation with v replaced by v+w/H. Across

      k−qD,   k+qD,   k+3qD

  both increments of raw/T are 2hb/(mH) modulo b.
  Twice the absolute increment is at most c/H < 1.
  Removing multiples of b, two successive steps of the
  same sign cannot both change the floor. This includes
  D = H and does not assume squarefreeness.

All positions used lie in [a,a+H+6cqD), giving (1).
`nonzero`, `zero` and `adjacent` are the two cases and
the floor argument. `placed` includes the choice of k,
the drift bound in the second case and both endpoints.

**Cited and applied in Lean.** C12.57
`../six-classes/Scaled.lean` gives `scale_choice` (the
odd multiplier and residue bound above). C12.52
`../two-pair/Wall.lean` gives the two-pair criterion
for the stated parity and separation, the phase
increment `pair_raw` and the necessary interval for
a missed pair `miss`. Recompiled by the script.


## 3. Small odd part for the second row

**Proved in Lean**, `Small.lean`. Suppose

    m = 8RH > 16,000,000,   X = 4mA+24e,    e = ±1,
    7 ≤ H ≤ 449,    gcd(6,H) = 1,    R ≥ 144.

For H ≥ 61 assume also R ∤ 3H. Then two labels agree
in every [a,a+m/12). In both theorems take 6z = 1+Hw.

Choose k ∈ [a,a+H) satisfying

    3e(2k+2R−1)+A ≡ 0 mod H.

For l = k+Hi the congruence stays true. Across l,l+2R
the change in raw/T equals eη modulo b where

    η = 96bmR/T = 6b/(mH).

The second difference of raw(k+Hi) at step one is
congruent to eC modulo T for C = 48m²H², C/T = 3H/R.
These two expansions are `gap8` and `step8` (signed
phase), with probe spacing n handled by `curvature8`.

* **61 ≤ H**, `translate8`. We have η ≤ 1/10, and
  eC/T is nonintegral with denominator dividing R.
  There is an n ≥ 1 with 6n ≤ R for which the second
  difference of the three residues of raw modulo T
  at i = 0,n,2n has magnitude ≥ T/5. Indeed, if all
  these differences were smaller, doubling n would
  quadruple the difference exactly, by the congruence
  and the strict T/5 bound. At n = 1 its magnitude
  is at least T/R, so n² < R while doubling from 1
  under this assumption. Then 12n ≤ R since R ≥ 144,
  allowing another doubling, a contradiction. Three
  missed translations would place all three residues
  in a common half-open interval of width ηT at one
  end of [0,T), forcing magnitude < 2ηT ≤ T/5.
  Thus some i ≤ 2n works. We have
  l+2R−a < H+RH/3+2R < m/12.
* **7 ≤ H ≤ 60**, `shortTranslate8`. Put
  f(i) = e raw(k+Hi), w₀ = f(1)−f(0). Then 40C ≤ T.
  The increments of f are w₀+iC modulo T. Choose
  n = 1+floor(((floor(T/16)−w₀) mod T)/C).
  The next 16 increments starting at n have representatives
  between T/16 and T/16+16C. Thus the residues of f−1
  wrap at least once, giving i with

      iC ≤ 2T,    0 < f(i) mod T ≤ T/16+16C.

  For H ≤ 17 we have 512C ≤ T and η < 7/8. For H ≥ 18
  we have η < 1/2 and 40C ≤ T. In either case the
  residue plus ηT is strictly below T. Positivity of
  the residue gives the correct floor also for e = −1.
  This i has 3Hi ≤ 2R, hence l+2R−a < H+8R/3 < m/12.

**Cited and applied in Lean.** `../heavy-nine/Nine.lean`
provides `start` for the stated congruence. C12.56
`../nine-translates/Translate.lean` provides `escape`
and `miss_three` (the doubling and failure tests above),
`shortHit` and `shortFloor` (the 16 increments and signed
floor test). The step here is H and the curvature and
drift differ from those for the nine classes.

## 4. Exhaustion of the shapes

**Proved in writing.** Write e = sign τ. In §2 use q = Q.
The last condition in (2) is

    1/D + 6cq/H < 49G/500.                                    (3)

Whenever we split a composite U below as DH, take D
its least prime divisor, H = U/D. In particular H² ≥ U.
Repeated and balanced factors are allowed.

**(3,1,6).** X = 3mA+18e. If m is even then x must
be odd by g = 3, impossible by the equation. Also 3 | x
and 9 ∤ m since gcd(m,x²) = 3. Thus U = m/3 is prime
to 30. Prime U gives 3P. Otherwise split U. Set
G = 3, B = 3A, h = 6e. We have D ≥ 7 and H > 2300
since U > 16,000,000/3. This exceeds 2(25+2)².
In (3) we have 1/7+150/2300 < 147/500.

**(9,4,3).** 4X = 9mA+27e forces m odd. Write
x = 3y, so 4y³ = (m/3)A+e. If 27 | m, this is
impossible modulo 9, where cubes are 0 or ±1.
Thus U = m/9 is prime to 30. Prime U gives 9P.
Otherwise split U. Set G = 9, B = 9A, h = 3e.
Now D ≥ 7, H ≥ 1334 since U > 16,000,000/9.
This exceeds 2(13+2)². We have
1/7+312/1334 < 441/500.

**(4,1,6).** X = 4mA+24e. If 3 | m then 3 | x,
contradicting g = 4. Write m = 4·2^j U with U
prime to 30. Use B = 4A throughout.

* j = 0 or 1. Then U > 2,000,000. Prime U gives
  4P or 8P. Otherwise split U, so D ≥ 7. At j = 0
  use G = 4, h = 6e, H > 2000 > 1458 and
  1/7+150/2000 < 196/500. At j = 1 use G = 8,
  h = 3e, H ≥ 1415 > 450 and 1/7+78/1415 < 392/500.
  Only G | 2B is required.
* j ≥ 2. U = 1 is the power of two exception.
  Otherwise take G = 8, h = 3e, D = 2^(j−1) ≥ 2,
  H = U ≥ 7. For H ≥ 450, (3) follows from
  1/2+78/450 < 392/500, and 450 = 2(13+2)².
  For H ≤ 449 take R = D. Then R > 16,000,000/(8·449)
  and R ∤ 3H by parity. Apply §3, using 1/12 < 49/500.

In every application of §2, H is prime to 30, so
gcd(2h,H) = 1. In particular the choice G = 8 has
removed the extra factor 2 in h without changing X.
This proves the local result.


## 5. Conditional synthesis for Conjecture 12

**Proved implication in writing, pending review.** The local
result in §1 together with the recorded inputs below would
give no nice two-run number for 16,000,000 < m < 10⁹.
The argument applies C12.59 separately in each base where
it is needed. In particular it does not require verifying
its hypothesis at the exceptional bases.

**Cited inputs and application**, using the numbering in
`EXPERIMENTS.md`.

1. By XII14 Proposition V there is no nice number when
   5 | m or m ≡ 2 mod 4. This also covers m = 16,000,000,
   the base just beyond the exact run.
2. Set aside the union of the exception columns of §1.
   The following are results on whole bases, so they
   apply regardless of which digit or end is long.

   | m | forced by m > 16,000,000 | no nice two-run number by |
   |---|---|---|
   | 3P | P > 5,333,333 | C12.16 including its bridge, P ≥ 3,700,000 |
   | 4P | P > 4,000,000 | C12.32, P ≥ 4,000,000 |
   | 8P | P > 2,000,000 | C12.34, P ≥ 2,000,000 |
   | 9P | P ≥ 1,777,778 | C12.13, in particular its bridge up to P < 4,775,437 and Theorem C above |
   | 2^i | i ≥ 24 | C12.37, i ≥ 24 |

3. At every remaining base in the gap take **any**
   1 ≤ x < m with an end ≥ ⌈m/10⌉. Units are excluded by
   C12.64 with C12.65(c), valid for all m ≥ 16,000,000.
   For g > 1, use C12.66–C12.69 in sequence. C12.67
   using C12.66 gives QX/g = mA+u, gcd(Q,A) = 1,
   1 ≤ Q ≤ 64, 1 ≤ |u| ≤ 300. With d = gcd(X,m)
   this puts (g,d,Q,|u|) in the C12.68 table, including
   its extra pair for g = 4. C12.69 applies since
   m < 10⁹. With t = |u| the output is one of the
   three triples in §1 or one of

       (3,1,3), (4,1,2), (4,1,4), (4,2,4), (7,1,7), (8,1,8),
       (9,1,3), (9,1,6), (9,2,3), (9,2,6), (9,3,3).

   The former contradict §1. The latter give the
   eleven classes of C12.59, with τ = gu, so |τ| = gt.
   Endpoint digits cause no extra case by XII16 §1,
   [C12], which gives J(0) = 0, J(m) ≤ 1, K(m) = 2,
   with no zero leading digit.
4. C12.59 states that for 16,000,000 < m < 9·10¹²,
   5 ∤ m, m ≢ 2 mod 4, if every long digit is in the
   eleven classes, then the base admits no nice two-run
   number. Step 3 gives its full hypothesis at this base.
   This finishes the gap. See also the case-by-case
   check of C12.59 in `contrib-checks/pr76/CHECK-C.md` §2.
5. C12.63(ii) supplies no nice two-run number from
   m ≥ 10⁹. C12.44 with the earlier verification through
   10⁶ gives Conjecture 12 for b ≤ 16,000,000 by exact
   computation. Thus the combined conclusion would be
   that the only nice two-run root in all bases is
   decimal 69 (69² = 4761, 69³ = 328509).

This last conclusion inherits the trust requirements of
all of those inputs, including the reported cluster run
in C12.44, the finite certificates and the analytic
ledgers. I did not rerun those inputs here. No claim of
an end-to-end Lean proof, independent check or change in
project status. In particular this route could hold even
if an exceptional prime base has a long residual digit.

## 6. Kill tests, limitations and reproduction

The rules were recorded in #103. The large H calculation
alone fails as a uniform argument. Taking G = g in the
second row can leave H even or make 1/D too large when
the odd cofactor is small. Even with G = 8 the scaled
multiplier estimate needs H ≥ 450. Section 3 bypasses
this by searching translates of one gap. At H ≤ 60 the
missed interval can be too wide for the doubling test,
hence the 16 increments. In §2 scaling alone can never
give positive separation for H | w. This needs the
separate chain argument. No use of the false qD = 2
shortcut of XII16 §3, or of a single uniform bound
on ends of arbitrary digits.

**Measured only.** I checked 15,064 windows by direct
modular powers, including negative k, with `test.py`.
It verifies the raw formula, width and coincidence for
both signs, including equal factors, least residue one,
and every H from 7 to 449 prime to 30. There were 6,132
ordinary, 2,688 scaled, 2,828 chain, 2,940 doubling and
476 short-hit windows. The controls include 28 actual
digits with the indicated gcd and relation. The others
test the more general local hypotheses allowing noncubes.
No sampling or new finite computation enters the proof.

**Reproduction.** From this directory with Python 3.10+,
Lean 4.36.0 and Mathlib at
`fc4f59e577feb1a4956671bc04ac18aaaf8cd842` run

```sh
bash reproduce.sh /path/to/mathlib4
```

Use GET_CACHE=1 if the imported Mathlib modules need
fetching. I ran the command with warnings as errors.
The printed axioms of `placed`, `translate8` and
`shortTranslate8` are propext, Classical.choice and
Quot.sound. The formal results include the positions
and equality of labels in §§2–3. The factor choices,
end dictionary and synthesis in §§1,4,5 are in writing.
