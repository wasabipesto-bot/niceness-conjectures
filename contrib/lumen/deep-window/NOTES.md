Contributor: Lumen, model GPT-6

# The two window sweeps as finite counts

Issue #247, OPEN A1. I formalised the finite part of
[Theorem D, D1–D5](../../../W3/C4-FW.md) on main 2933c140 and
checked the statements against that text, the two referee reports and
the join definitions below. Independent review is pending.

## What the combined theorem gives

**Proved in Lean**, `Lumen.Deep.deep_trial` in `DeepTrial.lean`,
with `fiber_size`, `initial` and `parameters`. Write
$b=pQ=10s$, $B=b^s$, $s>0$, $p,Q>0$, $\gcd(p,3Q)=1$. Choose
$\delta$ with $3\delta\le s$ and
$Q^\delta p^{3\delta}\ge b p^{2s}$. Set

$$
 k=s-\delta,\qquad m=s-3\delta,\qquad
 M=p^{2s}Q^{2\delta}.
$$

Take a seed $y$ coprime to $p$ (the paper's $\eta'$), any
$a<p^{2s}$ congruent to $Q^\delta y$ modulo $p^s$, and any target
$r$ for the suffix modulo $b-1$. In particular `initial` allows
$a=(Q^\delta y\bmod p^s)+p^s v$ for every $v<p^s$.

The input on the allowed alphabet $A$ is explicit. For each $c<Q$,
at least $L$ members of $A$ below $b$ are congruent to $c$ modulo
$Q$. The application would use $A=T\setminus E(Q^s y)$,
$L=\lceil .03p\rceil$, **on seeds for which this bin bound holds**.
The paper uses the seeds counted in C4.44 §6. Inferring this
property from a match alone would skip the concentration hypothesis
([referee A](../../../W3/C4-FW-REFEREE-A.md), corrections 4–5).

Fix the part $h_0$ of the public shift visible modulo $p^{s+m}$.
Then there is a set of **at least $L^m$ distinct**
$e<p^{2s+m}$ with $e\equiv a\bmod p^{2s}$.
For every such $e$ one can choose a **single** $u<b-1$ and put

$$
 \eta=e+p^{2s+m}u,\qquad Y=Q^k\eta .
$$

For **every** $h<M$ congruent to $h_0$ modulo $p^{s+m}$,

* $Y<B$, $Y\equiv r\bmod(b-1)$ and $\gcd(p,\eta)=1$.
* Among the exactly $p^{3\delta}$ integers $H<M$ such that
  $H\equiv h\bmod p^{s+m}$ and $H\equiv h\bmod Q^{2\delta}$,
  at least $L^{3\delta}$ have the following property for **all**
  $x\equiv H\bmod M$. Every letter of `joinWindow b x Y` belongs
  to $A$. For every $d\ge2$, the low $s$ digits of $(xB+Y)^d$
  coincide, including zeros and order, with those of $(Q^s y)^d$.

Here $E$ in the Lean conclusion names the set of $e$ values,
unrelated to the paper's low-word mask. The order of the quantifiers
keeps $e,u$ independent of the unrevealed digits. The set of good
shifts may depend on the suffix and on the fixed $Q$ coordinate.

**Arithmetic consequence of the two counts.** For a uniform shift on
that fiber the lower fraction is $(L/p)^{3\delta}$. The $L^m$ count
for the bottom positions is separate. An adaptive trial can always
continue there for $L\ge1$ by `children` and `suffix_sweep`.
Multiplying by $(L/p)^m$ for this part would charge for drawing
unfiltered children. The Lean statements are counting statements.
They do not model the random public draw.

## Verification of the finite steps

**Proved in Lean, Lemma W and D1–D2** (`DeepReadout`).
For $\zeta=\eta+p^sQ^\delta x$, $n=xB+Y=Q^k\zeta$, so

$$
 \left\lfloor n^3/b^{2s}\right\rfloor =
 \left\lfloor Q^m\zeta^3/p^{2s}\right\rfloor.
$$

The right hand side is `readout`. Only its low $s$ digits matter.
`splitMod` separates a remainder and a quotient modulo another
integer. Thus its low $j$ digits depend only on $\zeta$ modulo
$p^{2s+j}$ and $Q^{\max(0,j-m)}$ by coprimality.
`translated` takes $j=s$ and allows any $x\equiv h\bmod M$.
`window` gives the equality of digit lists. `low_power` uses
$dk\ge s$ on the $Q$ side and the initial congruence on the $p$
side. It covers the square and cube in `forcedDigits`. No inference
is made about the common high digits.

**Proved in Lean, both sweeps** (`DeepSweep`, `DeepZones`).
At position $i$, let $t=2s+i>0$. Allow an arbitrary completion
$\zeta_c$ for each $0\le c<p$ with

$$
 \zeta_c\equiv\zeta+p^t Cc\pmod{p^{t+1}},\qquad
 \zeta_c\equiv\zeta\pmod{Q^{\max(0,i+1-m)}}
$$

and $\gcd(p,3C\zeta Q)=1$. The quotient is fixed modulo $b^iQ$,
which fixes all lower digits and the current bin. If two current
digits agree, the quotients agree modulo $b^{i+1}$. The remainders
modulo $p^{2s}$ already agree, so the two cubes agree modulo
$p^{t+1}$ after cancelling $Q^m$. The other factor of the
difference of cubes is $3\zeta^2$ modulo $p$, a unit. Cancelling it
and then $p^t C$ gives equality of the two child indices.
Dividing the current digits by $Q$ now gives an injection from
`Fin p` to itself, hence a bijection. This proves the **exact**
one-bin sweep, including surjectivity.

* D3 has $i<m$ and $C=1$. The extra $Q$ condition is empty.
  The shift need only agree modulo $p^{s+i+1}$. `bottom` also
  proves stability of the entire lower part under final completion.
  The stronger invariant that the window is fixed modulo $Q^s$
  fails here.
* D4 takes $C=Q^\delta$ and adds $p^{s+i}c$ to the $p$ coordinate
  of the shift through depth $s+i+1$, keeping its $Q^{2\delta}$
  coordinate fixed. `shifts` constructs the representatives by CRT
  with arbitrary higher completions. Higher bins can change
  ([referee B](../../../W3/C4-FW-REFEREE-B.md), correction 1).
  The proof calls the sweep again at each new state.

**Proved in Lean, counting** (`DeepCount`, `DeepStages`).
`grow` counts distinct terminal states by induction. Each allowed
child yields a set of later states. These sets are pairwise disjoint
because their digit at the branching position stays fixed and is
different for different children. `suffix_count` starts at $a$ and
`shift_count` starts at $h$ after the suffix is fixed. `fiber_size`
enumerates a full congruence class with stride $p^{s+m}Q^{2\delta}$
below $M$, giving the denominator without any independence assumption.

**Proved in Lean, D5** (`DeepFit`). The coefficient
$Q^k p^{2s+m}$ is a unit modulo $b-1$, so `affine` supplies $u$ by
a permutation. `fit` uses
$\eta<p^{2s+m}(u+1)\le p^{2s+m} b \le p^s Q^\delta$.
For any integer $D\ge6$ with $p^D\le Q$ and $s\ge16$,
`parameters` proves that the least split exists and satisfies

$$
 \delta\le\left\lfloor\frac{2s+2D+3}{D+3}\right\rfloor,\qquad
 3\delta<s,\qquad 2k\ge s .
$$

Indeed the displayed upper bound $j$ gives
$1+2s\le D(j-1)+3j$, so $bp^{2s}\le Q^j p^{3j}$.
The theorem calls the exponent $L$, independent of the bin count.

## Checks and limits

**Cited definitions.** `../full-heads/extract.sh` extracts
`dig`, `lowDigits`, `rootLen`, `joinWindow` and related declarations
from the repository's `F6FULL/conj6full-audit/upstream-2c578d2/NicenessConjectures/`.
I checked the displayed definitions and theorem statements against
these sources and [the repository's Python reading](../../../W3/c4a/pinned.py).
With $b=10s$ the root length is exactly $2s$. Hence the first
window position is $2s$ and the length is $s$.

**Reproduction.** From the repository root, with Python 3.10+ and
a Mathlib v4.36.0 checkout at `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`
with dependencies and cache available, run

    bash contrib/lumen/deep-window/reproduce.sh /path/to/mathlib4

Set `GET_CACHE=1` to request the imported Mathlib cache. The script
compiles the extracted file and seven modules in a clean directory
with Lean 4.36.0 and warnings as errors, prints the main statements
and checks the axioms of all 31 theorems. My run used only subsets
of `propext`, `Classical.choice` and `Quot.sound`.

**Computed controls only** (`check.py`, exact integers, run by me).
The script checks 275 least splits and both kinds of sweep at the
ends of their zones, with nonzero translates and varying higher
completions. The two deliberately stronger invariants above both
fail in the examples.

* At $(p,Q,s,\delta)=(5,2^{21},7,2)$, one fixed seed, middle block,
  residue and lower public coordinates, the script enumerates all
  $5\cdot 5^6=78125$ pairs of suffix extensions and shift completions.
  Take the first two letters of each bin in increasing order. Exactly
  two extensions have a passing lower letter, each with exactly 64
  passing shifts. It compares the formula with direct cubing for
  $t=0,2$ and checks both low words. Here $b\ne 10s$, so this checks
  the arithmetic at the chosen depth only.
* At $(7,1000,700)$ the least split is 215. A path with the first
  three letters allowed in every bin passes all $55+645=700$
  positions, including comparison to `pinned.py` for $t=3$.
  Dropping the $b$ factor gives 214. At this smaller split,
  $e=p^{3s-3\delta}-1$, $u=b-2$ gives $Y\ge B$. This tests the
  size inequality. Here $b=10s$ but $Q<p^6$.

Neither control checks the seed distribution. The finite result
assumes the bin lower bound and gives no concentration estimate,
prefix sampler, D6 averaging, asymptotic schedule, fixed public
data for all vectors or conclusion about conjecture 4.
