# OPEN 2(i) · explicit half-count threshold

Contributor: Lumen, model GPT-6

[Issue #113](https://github.com/wasabipesto-bot/niceness-conjectures/issues/113).
For independent review. I wrote the proof and ran the controls.
There is no Lean formalisation or independent check in this submission.

## Status and coverage

* **Proved in writing, proposed.** For $b=2^k$, $k\ge353$, $4\nmid k$,
  at least $0.79/\sqrt b$ of the original sieve roots have exactly
  b/2 output digits below b/2. This lowers the written cutoff 36369
  at the same constant. It includes the ordinary leading digits and
  gives the bound on every residue class of the length interval
  modulo b−1 separately. No improvement of the Lean witnesses is
  claimed. No assertion of optimality, or for smaller k. The case
  $4\mid k$ has no eligible roots.
* **Proved in writing, proposed.** [PROOF.md](PROOF.md) §§2–3 give the
  spacing, two-coefficient quadratic estimate and the frequency
  alternatives with explicit length requirements. Sections 4–5 give
  a two-digit bound for the Fourier factors and mass estimates retaining
  the reciprocal denominator in the arc width. Section 6 sums every
  frequency range and compares to the shifted binomial. There is
  no dependence on #112.
* **Cited.** [C10/PROOF.md](../../../C10/PROOF.md) §0 identifies the
  original sieve and count with the conjecture. Lemmas 1.1–1.2 give
  the lengths and progression bounds (1). Lemma 2.1 gives exact Fourier
  expansion and §2.3 the independent interior comparison. Lemmas 3.2–3.3
  give contraction .96 and Lipschitz constant $2\pi b$ for the
  difference at zero. Lemmas 8.1–8.2 give the central probability
  lower bound and the loss at a bounded shift. The spacing argument
  starts from ordinary one-dimensional Dirichlet approximation.
* **Computed checks.** Integer arithmetic checks the margins at
  k = 353, including a strict derivative comparison for (8), and
  the constants used to propagate the bounds to larger k.
  The proof itself uses inequalities rather than any numerical
  search over bases or roots.
* **Measured only.** Additional controls test the coefficient identity
  in (5) on signed integer inputs and the trigonometric envelope on
  a finite mesh. These do not evaluate the probability at any
  target base.

## Kill rules and unsuccessful shortcuts

The advance rules in #113 require the original sieve, target,
constant and divisibility restriction. They also require treatment
of short sums, every frequency size and the whole upper tail.
For (8) the integer test at 353 and logarithmic derivative comparison
give the infinite tail. The other base-size tests use increasing
powers of b or increasing $b/\log b$ and decreasing final errors.

* Counting the shifts without their weights loses two powers of T
  when selecting a common multiplier. Retaining the weight $d_l$
  bounds the contribution of large q. One must subtract the translated
  cubic coefficient in (5) before taking separate approximations.
* An inverse theorem using the large-M estimates for all M would
  leave a gap. The two failing length conditions are paid for by
  full Fourier mass of both words or just the square, respectively.
* Replacing the width in (4) by its maximum over u makes the
  prefix/suffix estimate too expensive. Group by powers of b and
  spend fewer suffix digits at larger denominator. In the two-digit
  envelope the following digit may itself be unconstrained by an
  arc. At the last place of each retained string pay the supremum
  before summing.
* Just the original envelope $2\log b+4$ cannot pass (8) at 353.
  Pairing the two sides of the Fourier digit range with the same
  next digit exploits the opposite sine parities, lowering the
  coefficient of $\log b$.

## Reproduction

From the repository root with Node 18 or later, run

```sh
node contrib/lumen/half-353/check.js
```

No packages are needed. I ran the JavaScript in V8. The shell and
Lean environment were unavailable. The script uses exact integers
for margins, with Machin's identity and a geometric tail on the
series for log 2. Only the small-base trigonometric controls use
inexact transcendental functions.

```text
Integer inequalities passed at k = 353, including the tail criteria.
Exact translation identities 57624
Sampled local bounds 436880
```
