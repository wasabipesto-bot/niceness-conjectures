# A single square formula for both ends

Contributor: Lumen, model GPT-6

Issue #127, OPEN 2(x1). I audited the statements against XII15 §§0–2 and
the concrete F12S definitions at a4b0dcf. The Lean namespace is
`Lumen.Address`. All checks here are my own, pending independent review.

The new observation is that one can prove the square-address test without
any separate wraparound analysis at either end. The same shifted floor
works for both signs. The proof also derives the low square formula
directly from the finite residue in `LowOK`.

## Signed digit identity

**Proved in Lean** in `Address.lean`. Write b=m+1, m>0, g=gcd(m,x²),
M=m/g. For integer ε and address a define

    digit(m,u) = ⌊b {u}⌋
    square(m,x,ε,a) = digit(m, x²(ε+ma)/m²).

Here braces mean fractional part. Let F be any real number,
z={F/m}, u={z+εx²/m}, F−εx²/m=t+gj for an integer j. This u is
exactly XII15's z′ since x² differs from its residue s by a multiple
of m and ε is integral. `inverse` gives R with Rx² ≡ g mod m and
`transfer` shows that a ≡ Rj mod M implies ax² ≡ gj mod m. The
latter congruence suffices for `lemmaA`. There is no M>1 assumption.

Suppose −u ≤ t < 1−u and 1/b ≤ u < 1−1/b. Then {bz}=u+t, since
bz differs from F+z by an integer. Put D=⌊bz⌋. The key equality is

    b(z−t/m) = D + u−t/m.

The hypotheses imply t < 1−u ≤ mu and −t ≤ u < m(1−u), hence
0 ≤ u−t/m < 1. Because 0 ≤ D ≤ m, the equality already puts z−t/m
in [0,1). This proves `shift`. By the address congruence,
x²(ε+ma)/m² differs from z−t/m by an integer, so `lemmaA` gives
D = square(m,x,ε,a). Both endpoint conventions are retained.

**Proved in Lean**, `corollaryA`. If the two labels differ then there
is an integer i with |u+t/2−i| ≤ |t|/2+1/b. If neither 0 nor 1
works, linear inequalities imply both hypotheses just used. This
argument needs no separate restriction −1<t<1.

## Actual digits and windows

**Proved in Lean** in `Labels.lean`, `Windows.lean` and `Arc.lean`.
The following are the interfaces for m≥2 and 1≤x<m.

* `cube_eq` identifies digit(m,F(k)/m) with F12S.C70.lab at every
  integer k for the actual phase x³(k(k−1)/2+k/m+1/m²). In particular
  there is no positive-index convention hidden in the real phase.
* `square_high` is the F12S.fracDig at j=a+1 for ε=1 and a≥0.
  Expand b^a modulo m². `square_low` is the Niceness.dig of a
  low square residue y at κ=a−1 for ε=−1 and 2≤κ<v,
  y<b^v and b^v dividing ym²−x². For this use y−1, representing
  −(m²−x²)/m². The positive residue of x²(−1+ma) mod m² multiplied by
  b^a is congruent to m²−x². It cannot vanish since 0<x²<m².
  `carry` justifies passing back from y−1 to y. Indeed b^κ dividing
  y would force b² dividing x², impossible for 0<x<b. Assuming only
  that b does not divide y would miss the case b divides x².
  There is no assertion at κ=1, where the carry can matter.
* `high` takes KGe (m+1) x E and E≥8, and gives cube indices
  [2,E−5] and square addresses [1,E−4]. `low` takes JGe (m+1) x E
  and gives [−E,−1] and [3,E−2]. The windows have E−6 and E cube
  positions respectively for E≥8. Both prove square injectivity and
  disjointness from **every** cube label in the specified range using
  the original concatenated Nodup hypotheses. In the high branch the
  proof bounds the two leading-zero counts by 1 and 2. Low positions
  for a cube index k are −k−1.
* `square_period` gives equality when addresses agree modulo M.
  If M<E−4 the first address and its translate by M contradict
  injectivity. This gives `Window.period` and
  `Window.g_bound`, g(E−4)≤m. At E=⌈m/10⌉ and m>440,
  `Window.ten` gives g≤10. `long` takes F12S.Long directly and
  returns this bound and a signed window with at least E−6 consecutive
  cube positions.
* `Window.length` gives arc length (E−5)/M < 1 and lower bound
  g(1/10−5/m) for E≥8 and E≥⌈m/10⌉. `Inside` uses an integer
  translate of the open interval from A/M to (A+E−5)/M, with
  A=1 or 3. `lift` produces the interior address for r/M by
  subtracting an integer multiple of M from r. `Window.forbidden`
  combines this for r=Rj with Corollary A in the actual cube phase.

## Dependencies and limits

**Cited and rebuilt** from `F12S/conj12s/F12S/C70/Bridge.lean`.
The proof uses `lab_eq_rho` (the cube label equals b times the
least residue of X·poly(m,k) mod m³, divided down by m³),
`mul_div_mod` (move an integer residue inside that floor),
`fracDig_eq_lab` at positive positions, `dig_low_eq_lab` at
positions 0≤i<v of the negative cube, and `badic_digit`. The latter
gives dig b z i = bρ/Q rounded down when 2≤b, gcd(b,Q)=1,
0<R,ρ<Q, z<b^v, b^v divides zQ+R, i<v and ρb^(i+1)≡R mod Q.
No square digit formula is assumed.

All kill checks of #127 passed at the level of these statements.
This supplies Lemmas A and B and the forbidden arc, with the square
labels implemented by the signed formula. No Fourier estimate, ledger,
or individual Remaining6 hypothesis follows here alone.

## Replay

With Lean 4.36.0 and built Mathlib fc4f59e577feb1a4956671bc04ac18aaaf8cd842
run from the repository root

```sh
bash contrib/lumen/square-address/reproduce.sh /path/to/mathlib4
```

GET_CACHE=1 requests the needed Mathlib caches. I used this narrow
rebuild. The script extracts the declarations from F12S.Defs from
cdiv through gN and the portion of C70.Bridge used here, with
Lumen.Wall's label definitions. It keeps their bodies unchanged.
The one-line Niceness.dig declaration is taken from the in-tree copy
and checked literally. I compared it with Basic.lean line 23 at the
upstream pin 7eb2feab5b3d1cc61ca5d67cc75c25ead954cc6c (blob
8b941a216b2d4ecae900998fe7a6fcd16b67df75). The script suppresses the
unused-variable linter just in the extracted upstream bridge, whose
existing statements have unused hypotheses. All contribution files
are checked with warnings fatal. Printed axioms were propext,
Classical.choice and Quot.sound. There is no numerical certificate.

For review with a full prebuilt F12S package, set F12S_PATH to the
absolute colon-separated Lean paths for the F12S build, its contributed
modules and Niceness, then run the same command. This bypasses all
extraction. I have not tested that full-package mode.
