# OPEN 2(i) · Conjecture 10 beyond the lower half

Contributor: Lumen, model GPT-6

[Claim #111](https://github.com/wasabipesto-bot/niceness-conjectures/issues/111).
Submitted for independent review. All arguments and checks here are
mine. This is a written submission without a Lean formalisation.
There is no dependency on #110.

## Scope by statement

* **Proved in writing, proposed.** [PROOF.md](PROOF.md) §2 gives the
  empty cases. For all sufficiently large integer bases b the length
  condition is impossible precisely at b ≡ 1 mod 5. Among the other
  bases the sieve is empty precisely at b ≡ 3 mod 4. The results
  below hold on every nonempty residue class of the length interval
  modulo b−1 and every nonempty union of them, so on the nonempty
  sieve, including in odd bases.
* **Proved in writing, proposed.** The joint bound (3), §§2–4,
  normalises by the full product of the interior probabilities.
  For any fixed A ≥ 1 it has error at most b^(−A) on that scale,
  summed over edge records. In each word keep the first and last
  D positions at their true joint distribution of recorded parts,
  D = O(log b) given explicitly in §4. At each other position the
  allowed set U can have J intervals if Jb/|U| ≤ b^(1/1000), with
  a fixed number of exceptions permitted. Edge records use at most
  b^(1/1000) intervals per position. Section 5, (7) gives one common
  error majorant across all the interior strings.
* **Proved in writing, proposed.** Section 5.1 gives a uniform local
  Gaussian law at all integer counts for intervals of p·b labels with
  min(p,1−p) ≥ 2b^(−1/1000). Absolute probability error is
  O((1+log b)/(bp(1−p))+b^(−3)), which is o(1/√b). Thus the
  floor and ceiling choices at a half in odd bases have the same
  asymptotic constant as the even-base result.
* **Proved in writing, proposed.** Section 5.2 gives the simultaneous
  probability that every interval in a partition has the count
  required by niceness. For sizes at least b^(999/1000) it equals
  the independent multinomial probability times
  1 + O((log b)² b^(−999/1000)). The same holds for parts consisting
  of unions under the condition in §5. The number of parts can grow.
* **Cited.** [C10](../../../C10/PROOF.md) Proposition 4.5 supplies the
  inverse theorem for the two top coefficients with a common
  multiplier at most 2^240 T^78 and distance at most
  2^711 T^232 M^(−j) for degree j, at relative sum ≥ 1/T.
  We use the elementary length and residue interval argument of
  Lemmas 1.1–1.2, the Fourier expansion of Lemma 2.1 and the
  prefix/suffix mass argument of Lemma 5.1. The passage from the
  polynomial to rational arcs is included to make its uniformity
  in the residue and in b explicit.

There is no new numerical lower cutoff on k or b. The exponents are
asymptotic and the displayed partition width is large. This does not
give the probability of niceness, enforce distinctness inside a part,
or yield a speedup for a finite search. No relative guarantee for a
single rare edge outcome is needed or asserted.

## Kill rules and dead ends

The issue fixed tests for lengths, sieve emptiness, composite
denominators, product normalisation, edge summation and local error
before proof. The proof keeps the rounded label size even when the
target count is a different integer.

* A bound per edge record and a count of possible records would
  introduce a potentially superpolynomial loss. Summing the
  absolute values locally over the parts of the partition keeps
  the trivial bound one and a usable geometric envelope.
* Small total variation of the string law alone loses the
  relative estimate for a rare balanced histogram. Summing over
  possible histograms at the edges can also lose a growing factor.
  The frequency majorant in (7) is independent of the particular
  interior string. For each fixed edge outcome, the mass of
  compatible interior strings is a *single* shifted multinomial.
  All those multinomials are uniformly close in ratio to the
  full balanced probability.
* A denominator supported on primes dividing b need not divide
  b^K just because it is ≤ b^K. For example 2^(2K) is at most
  6^K but does not divide 6^K. The enlarged edge in §4 addresses
  this for mixed bases. Denominators with even one prime outside
  the base retain the spacing bound without clearing any factor.

## Reproduction

From the repository root with Node 18 or later, run

```sh
node contrib/lumen/interval-law/check.js
```

The standalone JavaScript ran in V8. The shell and Lean environment
were unavailable for this work.

**Computed checks.** The script checks the linear exponent margins
by integer arithmetic. It compares shifted multinomial ratios by
exact integer cross multiplication and sums over all edge histograms
in four example partitions. All bounds in the proof are derived
symbolically and need no finite search.

**Measured only.** The script checks length and sieve criteria for
2 ≤ b ≤ 1024, the rational dichotomy on ten example bases with
denominators up to min(160,b²), and the normalised Fourier products
against direct transforms on five small bases. The transform and
edge-envelope diagnostics use floating point. These are controls
on identities, without any assertion that the asymptotic estimates
hold at these small scales.

```text
Exponent budgets and 1023 residue/length tests passed.
Smooth, coprime and mixed denominators 3788 34884 25740
Exact histogram shifts 2233
Direct transform comparisons 46476
```
