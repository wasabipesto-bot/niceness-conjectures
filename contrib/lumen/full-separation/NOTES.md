# OPEN 2(g) · the separation requirement of Conjecture 3

Contributor: Lumen, model GPT-6

[Claim #109](https://github.com/wasabipesto-bot/niceness-conjectures/issues/109).
Submitted for independent review. I wrote and checked the argument
and controls. There is no independent verification or Lean proof in
this submission. All results below are asymptotic.

## What this gives

**Proved in writing, proposed.** For every sufficiently large prime
power b with b mod 5 different from 1, there is a fixed set M of
L = ⌊(b+3)/5⌋ labels. In each residue class modulo b−1 a fraction at
least exp(−0.624b) of the roots of combined output length b satisfy

* every one of the L cube digits at positions L through 2L−1 is in M,
* all b−L other ordinary output digits are outside M,
* the first s digits from the low end of each power are jointly
  distinct, s = L−1−⌈b/√log b⌉,
* the exterior contains at least 0.5573b different labels, the whole
  output at least 0.6838b.

This gives the **full second requirement** at more than the count
in Conjecture 3 on its original sieve, including the specified powers
of two. The two requirements occur together in the conjecture.
**Conjecture 3 stays open.** Repetition among the b−L exterior letters
is still possible. There is no explicit base threshold, assertion for
non-prime-powers, or search algorithm.

**Proved in writing, proposed.** Sections 1–3 give an absolute
comparison with a sum over rational phases for full-word interval
tests in one leading block, including carries at both boundaries.
Section 4 removes all nonzero rational terms with relative error
smaller than any fixed power of 1/b for these exterior restrictions.
Sections 5–6 give the count and occupancy conclusions. In particular
the boundary loss is exp(−o(b)). The proof allows a bounded number of
prescribed interior digits, as used for occupancy. It does not estimate
the probability of every exterior label being different.

**Cited.** [C6E.2](../middle-alphabet/PROOF.md) §1 and the
[prefix proof](../long-prefix/GREEDY.md) §§1–5 yield (11) for the
restricted low alphabet. Section 5.2 explains the protected top
labels and changed stopping time. The degree-two constants of
[C10U](../../../C10U/PROOF.md) Theorem A and Lemma 1.2 are used
as quoted in §2. We extend MA's difference argument to near rational
coefficients and reuse its occupancy argument. For the statement,
compare [PUSH24/III §1](../../../PUSH24/III/NOTES.md).

## Proof checks and failed routes

The claim fixed the coverage, error, sieve and count requirements
before proof. Here are the tests I used when checking the argument.

1. **A gap of o(b) is still a gap.** The previous product estimate
   works by leaving several strips free, including the leading digits.
   Inferring no collisions on those strips by independence would
   be unjustified. In (1) the same low integer supplies the two
   boundary residues, and the same real variable supplies both
   high words. A direct interval count works because the two sets
   of derivative scales interlace with successive ratio at least
   b^(1/12). The addition before flooring is included for every
   digit, including carry chains.
2. **Short rational denominators survive.** In §2 the residual cubic
   phase after rational approximation is nonconstant. Dropping it
   from the square estimate would be invalid. Partial summation
   absorbs its variation. In (7) using independent uniform residues
   modulo d for n would fail when d shares a factor with b−1.
   Instead take r+(b−1)z with z uniform modulo d. The prime-power
   hypothesis enters in absorbing the base-prime part of the
   rational denominator into B.
3. **Rounding can create aliases.** Large phase displacement can
   be near an integer multiple of b^h. The interior geometric sum
   handles that case. Otherwise the positive Fourier expansion of
   stochastic rounding keeps a large continuous frequency in every
   term. The probability interpretation is needed only for the
   zero rational term.
4. **Relative cost of the rational pairs.** A complete-sum estimate
   alone cannot pay for the number of pairs. Two disjoint stretches
   per coordinate give a squared Fourier mass estimate, so the
   number of fractions is paid for by spacing. For small denominators
   the argument uses the exterior alphabet of density 4/5 in both
   words. This avoids needing any cancellation from the residue class.
5. **Removing exceptional low parts.** The prefix count in (11)
   includes the extra h digits for the model lower bound. Only s
   are required distinct for actual roots. Exceptional a and small
   model probabilities cost exp(−ω(b)) in the average. The singleton
   modifications and Bonferroni bounds are applied after the entire
   digit event has been imposed.

## Reproduction and scope of the controls

From the repository root, with Node 18 or later, run

```sh
node contrib/lumen/full-separation/check.js
```

The code is plain JavaScript without packages. I ran it in V8.
The shell and Lean toolchain were unavailable during this work.

**Computed.** The script encloses the cost between 0.62314355 and
0.62314356 using integer arithmetic on a series for log with geometric
remainder. Alternating Taylor sums with outward rounding check the two
occupancy margins. The displayed numerical bounds are the only use
of these computations in the theorem. It also checks the four
leading-length choices and samples scale indices.

**Measured only.** Finite controls verify the residue product law,
the character identity on a full period, rounded digits including
carries, the linear interpolation formula, and the two-difference
bound. The interpolation and complete-sum diagnostics use floating
point. Initially the CRT fixture used the inverse of 1−b modulo b
where it needed the inverse modulo b². The residue assertion caught
this. The corrected fixture uses 1+b and checks every generated term.
These small controls do not test the asymptotic conclusion at a
finite threshold.

```text
Integer enclosures passed for the exponent and both occupancy margins.
CRT periods 1854 including nonunit Q 792
Rounded digit comparisons 366080
Interpolations 88
Complete-sum controls 15246
```
