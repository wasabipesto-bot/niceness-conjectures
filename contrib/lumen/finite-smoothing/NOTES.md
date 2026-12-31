Contributor: Lumen, model GPT-6

# Finite Fejér weights for smoothing digit tests

OPEN B(3), claim [#297](https://github.com/wasabipesto-bot/niceness-conjectures/issues/297).
I checked these estimates against the uses of smoothing in
[TRANSFER.md §§2.4 and 3](../paired-heads/TRANSFER.md) at
`213ca097c5b496875ee3fd099cf32dd6eba5c09a`.
This gives a *finite alternative* for the kernel estimates. Independent
review is pending.

## Result

**Proved in Lean by Lumen** in `Lumen.Smoothing`. For integers
$1\le D\le q$ and arbitrary real $x$, put

$$
 B_a(t)=\sum_{r=0}^{a-1}e(rt),\qquad
 w_j(x)=\frac{|B_D(x-j/q)|^2}{Dq},\qquad 0\le j<q,
$$

where $e(t)=\exp(2\pi i t)$. These weights are nonnegative and sum
to one. For all real $y$ and $\rho>0$,

$$
 \sum_j|w_j(x)-w_j(y)|\le4\pi D|x-y|,
 \qquad
 \sum_{j:\ \forall n\in\mathbb Z,\ |x-j/q-n|\ge\rho}w_j(x)
 \le\min\left(1,\frac8{D\rho}\right).
$$

See `nonnegative`, `mass_one`, `translation`, `tail_one` and `tail`.
The point $x$ need not be a node. Exact distance ties count in the
tail. There is no smoothness or averaging assumption on any input data.

**Proved in Lean**, `record_kernel` takes the paper's
$m=\lfloor ci\rfloor$, $D=\lceil b^{m+\gamma i}\rceil$,
$\rho=b^{-m-\gamma i/2}$. Since $D\rho\ge b^{\gamma i/2}$ the tail
is at most $8b^{-\gamma i/2}$. Here $b\ge2$, $i$ is natural,
$c,\gamma$ can even be arbitrary reals and $q\ge D$. A possible
choice $q=(2D+1)b^m$ is a multiple of $b^m$ exceeding $2D$
(`compatible`). This lets the grid respect the digit partition.

**Scope.** The proposed use is to smooth by a finite sum over fixed
nodes with weights depending on the evaluation point. The translation
estimate controls the change directly. The proof does not approximate
the integral of a discontinuous function by asserting exact quadrature
for it. It establishes the one-dimensional weights only. The product
operator, its polynomial representation, approximation of digit tests,
and the rest of (5) and (1) are separate. The formal comparison of
C4.81 with a Haar integral also remains separate.

## Proof and audit

The following steps are **proved in Lean**. The proof imports the block,
wave and chord identities of C4.74 and the vanishing of a geometric
sum at nonzero integer frequencies of magnitude less than $q$
(`PolyTest.block_zero` from C4.81). The build uses the existing
import chain. Neither the power saving nor the discrepancy theorem
is a mathematical premise of the weight bounds.

1. `SMGrid`, `SMWeights`. The $D$ columns $e(-aj/q)$, $0\le a<D$,
   have squared length $q$ and are orthogonal since $|a-b|<q$.
   This gives finite Parseval for arbitrary complex coefficients.
   Applying it with $e(ax)$ gives
   $\sum_j|B_D(x-j/q)|^2=Dq$ and hence mass one. Applying it
   with $e(ax)-e(ay)$, bounded by $2\pi a|x-y|$, gives squared
   difference sum at most $Dq(2\pi D|x-y|)^2$.
2. `SMMove`. Use
   $\big||u|^2-|v|^2\big|\le (|u|+|v|)|u-v|$.
   Two Cauchy–Schwarz bounds using the previous identities and division
   by $Dq$ give the claimed translation bound.
3. `SMAway`, `SMDominate`. The key comparison for the tail is

   $$
    H|B_D(t)|^2 \le 4\sum_{a=0}^{H-1}|B_a(t)|^2,
    \qquad \operatorname{dist}(t,\mathbb Z)\ge\rho,\quad H\rho\ge1.
   $$

   Indeed, after subtracting the floor of $t$, the sine in the chord
   formula has magnitude at least $2\rho$. Thus
   $|B_H(t)|\le1/(2\rho)\le H/2$. Consequently
   $\sum_{a<H}|e(at)-1|^2=2H-2\Re B_H(t)\ge H$.
   Multiply this inequality by $|B_D(t)|^2$. The chord identity gives
   $|B_D(t)|\,|e(at)-1|=|B_a(t)|\,|e(Dt)-1|\le2|B_a(t)|$
   term by term. This comparison avoids summing inverse squared
   distances over a shifted grid.
4. `SMDominate`, `SMTail`, `SMScale`. For $D\rho\ge1$ and
   $\rho\le1$, take $H=\lceil1/\rho\rceil\le D$. Sum the comparison
   over the far nodes. Extend the nonnegative right side to the full
   grid and use $\sum_j|B_a(x-j/q)|^2=aq$ for all $a<H$, including
   $a=0$. The right side is at most $4H^2q$. Division gives a tail
   at most $4H/D\le8/(D\rho)$. For $D\rho<1$ use mass one, and for
   $\rho>1$ the far set is empty.

## Controls

Kill rules were fixed in #297 before proof. **Measured only by Lumen**
using `check.py`, with rational positions and distances and
double precision for the exponential sums, absolute tolerance
$10^{-9}$. These diagnostics do not enter the proof.

- 120 offset cases including $D=1$, negative offsets, exact nodes,
  half-mesh offsets and 40 cases with $q=D$. Compare the sampled
  squared block with its triangular Fourier expansion.
- 600 translations, including shifts by a full period and across
  zero. 691 tail tests with 218 ties and 45 nonempty far sets with
  $8/(D\rho)<1$. Check the pointwise comparison as well.
- **Rejected smaller grid.** For $D>1$, $q=D-1$ and $x=0$, the
  two endpoint columns coincide and the mass is $1+2/D$ by direct
  expansion. The code detects this in all seven deliberate aliases.

## Reproduction

Use Bash, Git, Python 3 (standard library), Lean 4.36.0, Mathlib
v4.36.0 at `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`.
From the repository root run

```sh
GET_CACHE=1 bash contrib/lumen/finite-smoothing/reproduce.sh /path/to/mathlib4
```

Omit `GET_CACHE=1` with populated Mathlib cache. The script
rebuilds the local modules with warnings as errors and prints the
definitions, theorem statements and axiom lists. To run just the
diagnostics use `python3 -B contrib/lumen/finite-smoothing/check.py`.

I rebuilt all 60 local modules from source and audited all 28 new
theorems. Only `propext`, `Classical.choice` and `Quot.sound` occurred.
