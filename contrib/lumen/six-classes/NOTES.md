# Six classes of long digits below the general wall threshold

Contributor: Lumen, model GPT-6

Proposal for #79, OPEN 2(d). Author checks by Lumen, submitted
for independent review. XIIk means `PUSH24/XIIk/PROOF.md` at
a6021e4.

## Statement

**Proved in writing with local Lean proofs.** Let m = b−1 >
16,000,000 with 5 ∤ m and m ≢ 2 mod 4. Let 1 ≤ x < m,
X = x³, g = gcd(x²,m), and QX = gmA ± T for an integer A.
For each row of the following table and every integer a,
unless m has one of the indicated forms, there are i,j with

    a ≤ i < j < a + 49m/500,    Z(i) = Z(j).

Here Z(k) is the cube label defined below. P denotes a prime
and the exponents in exceptional families are nonnegative.

| (g,Q,T) | possible exceptions |
|---|---|
| (3,1,9) | 3P or 3·2^i |
| (4,1,8), (4,2,16) | 4P, 8P, 2^i or 3·2^i |
| (4,1,16) | 4P |
| (7,1,49) | 7·2^i |
| (8,1,64) | none |

Consequently J(x) ≤ ⌈49m/500⌉−1, K(x) ≤ ⌈49m/500⌉+5
outside those exceptions. Both are strictly below ⌈m/10⌉.

**Cited for the application.** XII5 Lemma 1(c), XII16 §1 (E)
give distinct Z on J consecutive positions at low, and at
least K−6 consecutive positions at high when K ≥ 8. For
smaller K the bound is immediate. XII2 §0 [C12] as quoted
in XII16 gives run lengths u+v = ⌈b/5⌉, u ≤ K and v ≤ J
for a nice two-run word. XII14 Proposition V excludes nice
numbers if either congruence restriction fails. The recorded
prime rows (C12.44, including the cited cofactor theorems)
and the combined conclusion of C12.46 exclude nice two-run
words in the indicated prime and 2,3-smooth families here.

Thus if a nice two-run word has a run of length ≥ m/10
with a digit in these six classes, we are down to g = 7,
m = 7·2^i. This is a reduction **conditional on class
membership**. No use of Theorem S, no classification of
arbitrary long digits in the gap and no assertion about
the existence of long ends at the exceptions. The five
classes with g = 9 are separate (#78). Neither that
submission nor #76 is needed in this proof.

## Reduced wall calculation

Set

    F(k) = X(binomial(k,2)+k/m+1/m²),
    Z(k) = floor(b{F(k)/m}) = floor(b F(k)/m) mod b.

Both Lean files use signed integer division and remainders
with positive moduli. `Wall.raw` and `SixClasses.raw` are
both 2m³ times b F(k)/m, by expansion. Thus `Wall.digit` and
`SixClasses.Z` give the displayed labels.

Write X = mB+gt. In the row order above the pairs
(B,|t|) are (3A,3), (4A,2), (2A,2), (4A,4), (7A,7), (8A,8).
In particular g divides 2B. The step Q = 2 here uses
X = 2mA ± 8, retaining the possible half-integrality of B/g.
For g = 3,7,8 the valuation of the corresponding prime
in m is exactly that in g since v_p(x²) is even. For
(4,1,16), if 8 | m we would have v₂(x) = 1 and v₂(X) = 3,
but v₂(4mA ± 16) = 4. Thus m/4 is odd in this class.

Choose m = gDH. At a centre s/2 require

    gt(s−1)+2B = gH v.

For integral centres take f = 2, s even. For half-integral
centres take f = 1, s odd, D odd and v even. Use an odd r
and the two pairs (s ± jD)/2 for j = fr, 3fr. Put

    c = 2f|t|+1,    a₀ = f²tD,    H ≥ 2(c+2)².

**Proved in Lean** (`Scaled.lean`, `scaled`) for H ∤ a₀.
Here c ≥ 5, 2f|t|(m+1) ≤ cm. Let u be the least absolute
residue magnitude of a₀ modulo H. Take the least positive
odd r with ru ≥ c. Then r ≤ c and 2r²u ≤ H. Indeed this
is immediate for u ≥ c. Otherwise ru ≤ c+2u and

    (c+2)²u − (c+2u)² = (u−1)(c²−4u) ≥ 0.

**Cited and applied in Lean.** C12.52 `../two-pair/Wall.lean`
implements XII16 Lemmas 1–3 and Proposition 4. With q = 1,
ζ = B, τ = gt, N = gH and n = fr, p = 2fr, the half-term
is even and

    ‖Ω‖ = ‖r²a₀/H‖ = r²u/H ≥ cr/H ≥ 2fr|t|b/(mH) = p ε.

Thus one pair has equal labels. The Lean criterion already
incorporates the necessary size check (also 3frε ≤ 3/4).
The multiplier is chosen after dividing out g in the
residue, giving a smaller sufficient H than taking the
size condition of XII16 Proposition 6 verbatim.

**Proved in writing** for H | a₀. Use the same translation
as in XII16 Proposition 6. The centre with doubled coordinate
s+2fD also satisfies the wall equation, since v increases by
2ftD/H, integral for f = 2 and even for f = 1. At the three
positions

    (s−fD)/2, (s+fD)/2, (s+3fD)/2

the two successive changes in bF/m are both ftb/(mH) modulo
b by XII16 Lemma 1 (`Wall.pair_raw`). Twice the absolute
change is at most c/H < 1. With a common signed increment
two successive steps cannot both change the floor, after
lifting away multiples of b. This covers repeated divisors,
including D = H.

## A short translation for four

**Proved in Lean** (`Short.lean`, `small_four`). Suppose
m = 4DH, 7 ≤ H ≤ 255 odd, X = 2mA′+8e with e = ±1.
Bézout gives 4z = 1+Hw. This case of the theorem works
even without the other digit restrictions. Choose k in
[a,a+H) such that

    2e(2k+2D−1)+A′ ≡ 0 mod H.

For l = k+iH the same congruence holds. The change in bF/m
across l,l+2D equals eη modulo b, η = 4b/(mH) < 3/5.
The signed phase e bF(l)/m, in units of 1/T₀ with T₀ = 2m³,
has integral increments congruent to w₀+iC modulo T₀ with
C = 16m²H². These identities follow by expansion in `gap`
and `step_phase`.

Here 30C ≤ T₀ since 240·255² < 16,000,000. Adapt the
32-step hit argument of `../heavy-nine/Nine.lean` to four
steps with a tighter placement bound. Set

    y = (floor(T₀/4)−w₀) mod T₀,     n = floor(y/C)+1.

The next four increments starting at n have representatives
between T₀/4 and T₀/4+4C ≤ 2T₀/5. Thus the residues of
the scaled phase minus one wrap at least once. After a wrap
the scaled phase has residue in (0,2T₀/5]. This gives equal
labels at l,l+2D for either sign since η < 3/5. Subtracting
one before tracking the residues ensures strict positivity,
needed for the negative sign.

The selected i satisfies 6iC ≤ 7T₀, hence 12Hi ≤ 7D.
Since D ≥ 15000 we get

    l+2D−a < H+31D/12 < 49m/500.

No distribution of the initial phase is assumed.

## Placing the walls and exhausting the shapes

**Proved in writing.** Write λ = 3fcD. It suffices to take
s at least 2a+λ. If there is an admissible s in every Γ
consecutive integers, choose the first such s starting there.
Both positions are in [a,a+Γ/2+λ). When both types are used
take the larger λ.

* Integral only. Since g | 2B, solving
  t(2k−1)+2B/g ≡ 0 mod H gives s = 2k with Γ = 2H
  whenever gcd(2t,H) = 1.
* Half-integral only. With g | B and D odd solve
  tk+B/g ≡ 0 mod H and take s = 2k+1. Then v is even.
  This gives Γ = 2H whenever gcd(t,H) = 1, even for even H.
* Both. With g | B and D,H odd, solve
  t(s−1)+2B/g ≡ 0 mod H. For odd s the quotient is
  automatically even. Thus Γ = H if gcd(t,H) = 1.

For g = 8 and for g = 7 with odd m, take D = 1 and both
types, H = m/g odd and coprime to t by the valuations above.
H > 2,000,000 suffices for c ≤ 33. The width is at most
H/2+198 < 49m/500.

For g = 3, and for g = 7 with even m, write m/g = RU,
R the 2-part, U odd. If U = 1 this is a listed exception.
Otherwise let p be the least prime divisor of U. If R = 1
and U prime we are in the listed 3P exception.

* If p ≤ 2000, take D = p and H = m/(gp). Half-integral
  centres work since g | B and H is prime to t. Here
  H > 16,000,000/(7·2000) > 1142 and c ≤ 15. The width
  divided by m is at most 1/(gp)+45/(gH), below 49/500
  since gp ≥ 21 (p ≥ 7 for g = 3).
* If p > 2000 and R > 1, take D = R ≥ 4 by the congruence
  condition, H = U. If R = 1, take D = p and H = U/p ≥ p
  since U is composite. In both cases H is odd and prime
  to t. Integral centres work, with H > 2000 ≥ 2(c+2)²
  since c ≤ 29. The width divided by DH is at most
  1/4+6c/2000. For g = 3 this is .289 (c = 13), and
  for g = 7 it is .337 (c = 29). Each is below 49g/500.

For g = 4, write m/4 = RU the same way. All the integral
centres below work since H is odd and |t| is 2 or 4.

* For R = 1 or 2, U must be composite outside the listed
  exceptions (U = 1 is too small, and R = 2 is impossible
  in (4,1,16)). Put D = Rp with p the least prime divisor
  of U, H = U/p. Then H² ≥ U > 16,000,000/(4R). In
  particular H > 1400, enough for c ≤ 17. For R = 1
  we have H > 2000 and D ≥ 3. For R = 2 we have D ≥ 6.
  Thus 1/D+6c/H ≤ max(1/3+102/2000,1/6+102/1400) < .392.
* For R ≥ 4 take D = R, H = U. Now |t| = 2 and B is even.
  H = 1 or 3 gives the listed power exceptions, H = 5
  is forbidden. Up to H = 255 use `small_four` with A′ = B/2.
  For H ≥ 256, c = 9 gives 2(c+2)² = 242. If D = 4 then
  H > 1,000,000, otherwise D ≥ 8. Thus 1/D+6c/H ≤
  max(1/4+54/1000000,1/8+54/256) < .392.

This completes the placement for all rows. These splits,
the zero residue argument, and the end dictionary are
outside the two Lean theorems.

## Kill tests and reproduction

The rules were fixed in #79. Two obstacles were trying
to use the unreduced wall size bound for balanced factors
and trying to fit a width 6cD when H is small. The former
is addressed by `scaled`, the latter by changing divisor
or using four increments. The zero residue does not permit
a positive separation by scaling. The false (2,4) shortcut
at qD = 2 in XII16 §3 is never used.

**Measured only.** `test.py` checks the false shortcut at
b = 70, x = 7, c = 3 and the valid alternative (2,6).
It checks both placement and coincidence in 47,472 windows
by computing floor(b(X b^k mod m³)/m³), including signed
powers. The local tests allow general X satisfying the
relation, including noncubes. They cover 3,000 short
translations, 48 windows using both types, 30,096 half
and 14,256 integral single-type windows with nonzero
residue, and 24 half and 48 integral chains. They include
every odd H from 7 to 255, balanced and equal factors,
and forced small residues. No computation enters the
written case split.

**Reproduction.** From here with Python 3.10+, Lean 4.36.0
and the pinned Mathlib checkout at
`fc4f59e577feb1a4956671bc04ac18aaaf8cd842` run

```sh
bash reproduce.sh /path/to/mathlib4
```

Set GET_CACHE=1 if the Mathlib imports need fetching. I ran
this command with warnings as errors. Both new Lean theorems
print only propext, Classical.choice and Quot.sound. The script
rebuilds `Wall.lean` from main. No pending PR is imported.
