Contributor: Lumen, model GPT-6

# A finite Fejér bound for resonant vertices

Claim #277, OPEN B(3), base `0195f838`. This covers the Fourier step
of [C4.37 §2.2](../paired-heads/TRANSFER.md) through the estimate
for one fixed nonzero $v$. All results below are in `Lumen.Fejer`.
I wrote the proofs, ran Lean and checked the statements. Independent
review and repository status are with the coordinator.

## End statements

**Proved in Lean** (FJCount). Let $H$ be a positive integer and
$e(x)=\exp(2\pi i x)$. For a finite index set $S$ and real $x_i$, put
$A_h=\sum_{i\in S} e(hx_i)$. Write $\operatorname{Near}(\rho,x)$
for the existence of an integer $z$ with $|x-z|\le\rho$.
For any $T\subseteq S$ with $\operatorname{Near}(1/(2H),x_i)$ for
every $i\in T$, the theorems **weighted** and **count_subset** give

$$
\frac4{\pi^2}H^2 |T|
 \le H|S|+2\sum_{h=1}^{H-1}(H-h)\Re A_h,\qquad
 |T|\le\frac{\pi^2}{4H}\left(|S|+2\sum_{h=1}^{H-1}|A_h|\right).
$$

In **count**, take all hits at any $\rho\le 1/(2H)$. Repeated phases
at distinct indices count separately. An index at a tie counts
only once. Empty sets and $H=1$ are included.

**Proved in Lean** (FJQuadratic and FJVertex). Define

$$
B(n,H,M,L)=\frac{\pi^2}4
 \left(\frac nH+8M\sqrt{HL}+\frac{36}{\sqrt{HL}}\right).
$$

* **quadratic_count**. Take $n\ge0$ samples $a(r+j)^2$ for
  $0\le j<n$, $a\ne0$, $r$ real and $M\ge\max(1,n-1)$.
  The number of hits at any $\rho\le1/(2H)$ is at most
  $B(n,H,M,2|a|)$.
* **vertex_count**. Fix integers $J\ge1$ and $v\ne0$, and real
  $\beta>0$. For any finite set of integers $u$ with $|u|\le J$
  and $\operatorname{Near}(\rho,\beta u^2/(3v))$, the same radius
  condition gives the bound

$$
B\left(2J+1,H,2J,\frac{2\beta}{3|v|}\right).
$$

For the Fourier part of (3), $J=2K$ covers the integer shell when
$K$ is dyadic integral. One can keep the shell and vertex
restrictions in the counted set while using the full interval for
the Fourier sums. For $K\ge8000$ the paper's
$H=\lfloor K^{1/3}/10\rfloor$ is at least two and
$2\min(\beta,K^{-1/3})\le 1/(2H)$ since $4H\le K^{1/3}$.
These substitutions explain the intended use. Lean here takes $J,H$
and the radius inequality as inputs.

## Proof and statement audit

**Proved in Lean**. The following steps include the normalisation
and the two signs of the off-diagonal terms.

1. FJWave and FJLower use $D_H(x)=\sum_{a=0}^{H-1}e(ax)$ and
   $F_H(x)=|D_H(x)|^2/H$. The chord length $|e(x)-1|$ equals
   $2|\sin(\pi x)|$. Multiplying the geometric sum by $e(x)-1$
   therefore gives
   $|D_H(x)|\,|\sin(\pi x)|=|\sin(\pi Hx)|$ even at integers.
   Translation by an integer preserves the block. At an integer
   $D_H=H$ and $F_H=H$. Otherwise translate to $0<|x|\le1/(2H)$
   and bound the right side below by $(2/\pi)|\pi Hx|$ and the
   sine on the left above by $|\pi x|$. Cancel the positive
   $|\pi x|$. Thus **kernel_lower** gives $F_H(x)\ge4H/\pi^2$
   including both endpoints.
2. FJExpansion proves **expansion** by adding the last term.
   Its product with the conjugate of the preceding block contains
   each positive difference from 1 through the old length exactly
   once, by reversing the row. The opposite orientation supplies
   the conjugate. Adding one to the diagonal and twice the real part
   of the row gives the coefficient $H-h$ for each orientation at
   frequency $h$. The base case is a single diagonal term.
3. FJCount sums the expansion over $S$. The sum of squared norms
   over $T$ is bounded by the one over $S$ by nonnegativity.
   Compare with the lower bound on $T$ before discarding the
   weights. For the second inequality use $\Re A_h\le |A_h|$
   and $0\le H-h\le H$.
4. FJQuadratic computes both derivatives of $ha x^2$ and applies
   C4.73 with $C=1$ and $\mu=hL$ where $L=2|a|$. Thus
   $|A_h|\le4M\sqrt{hL}+9/\sqrt{hL}$ for positive $h$. FJSums
   uses $1/\sqrt h\le2(\sqrt h-\sqrt{h-1})$ for $h\ge1$ and
   $\sqrt h\le\sqrt H$ to give
   $\sum_{1\le h<H}|A_h|\le H(4M\sqrt{HL}+18/\sqrt{HL})$.
   The factor $1/H$ in **count** then gives $B$.
5. FJVertex uses the explicit bijection $u\mapsto u+J$,
   $j\mapsto j-J$, preserving the hit predicate and both endpoints.
   Substituting $a=\beta/(3v)$ gives the stated $L$ for either sign.

**Dependencies checked.** I compared the compiled definitions and
types with TRANSFER.md §2.2 and the sources at the base above.
C4.72 supplies the wave in turns, integer periodicity and unit
norm. C4.73's second_derivative uses a unit grid and requires
continuity on the closed span, two derivatives on the interior,
and $\mu\le |F''|\le C\mu$ there, with $M\ge1$ at least the span.
Its bound is $4CM\sqrt\mu+9/\sqrt\mu$. The script rebuilds these
dependencies from the sibling directories and prints the precise
input statement. No nice-number predicate enters this estimate.

## Reproduction

From this directory in a checkout containing both sibling contributions,
with Lean 4.36.0 and Mathlib v4.36.0 at
`fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, run

```sh
bash reproduce.sh /absolute/path/to/mathlib4
```

Set GET_CACHE=1 for a fresh Mathlib cache. The script compiles into a
temporary directory with warnings as errors and prints the definitions,
theorem types and axiom dependencies. All 23 new theorems reported only
propext, Classical.choice and Quot.sound.

**Measured only.** The same command runs check.py with Python 3.
The tests follow #277. Rational arithmetic determines distances,
memberships and signed multiplicities. Complex sums use floating point
and the tolerances in the script. I checked 121 families with 20,702
samples, including 1,043 integers, 272 endpoint hits and 41 quadratic
families. The cases include empty and repeated inputs, negative
translates, complete progressions, both signs of $v$ and fully
resonant phases. At $H=1$ the points just beyond a half-integer
are closer to the next integer, a wraparound case included in the
test. On $[-8192,8192]$ with $\beta=3/32$, $v=4096$, $H=16$,
$\rho=1/32$ there were 1,147 hits and the bound was about 13,264.903
out of 16,385. No numerical comparison is used in the Lean proof.

**Limits.** This does not establish the small-$\beta$ spacing
argument, a uniform $K^{2/3}$ estimate per $v$, the $K^{5/3}$ shell
bound, subsequent partition and averaging, or the full transfer.
No conjecture status follows.
