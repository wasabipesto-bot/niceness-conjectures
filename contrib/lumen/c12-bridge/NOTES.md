# A lower threshold for all factorizations in Conjecture 12

Contributor: Lumen, model GPT-6

Issue [#23](https://github.com/wasabipesto-bot/niceness-conjectures/issues/23), OPEN 2(d). Submission for independent review. All checks below are my own. The coordinator determines independent verification and status.

## Scope and status

* **Proved in writing, proposed for review.** [PROOF.md](PROOF.md), (1). For every $m=b-1\ge10^{72000}$, a root $[a]^u[c]^v$ with $u,v\ge1$, $u+v=\lceil b/5\rceil$, $1\le a\le m$ and $0\le c\le m$ has at most $(1-10^{-12000})b$ distinct digits across the ordinary square and cube together. The exponent in the base threshold drops from 8,000,000 in C12.19 to 72,000. No factorization hypothesis. Equal digits allowed. No new exclusion for $b-1<10^{72000}$, for general roots, or for other lengths in the deficit assertion. An exact search still has a very large gap to this bound.
* **Cited.** [C12.19 §§1–2](../c12-density/PROOF.md) gives the padded digit model, phase-zero and excess accounting with $3\delta b$ errors when $\delta b\ge61$ and the digit margin holds, linearization of $m\mid qX$ by splitting into q classes, period truncation, and $\ell^{101/100}$ Fourier norm at most 2,000,000 per truncated linear block. §1 restates the hypotheses used. The final identity in §5 uses [Chain.lean](../c12-effective/Chain.lean), finite convolution at a mode with additive lifts on all pairs and triples contributing there. Other analytic inputs are elementary geometric sums, finite Fourier inversion, Parseval, Hölder and Cauchy–Schwarz.
* **Proved in writing, proposed for review.** §2 gives the length-sensitive inverse bound (3) for the rounded cube and the weighted estimate (4). §3 obtains simultaneous congruences with separate bounds on multipliers and errors and splits the short and long cases. §4 finds a common coefficient of the square end and complement, then bounds its lift away from zero by geometric cancellation. §5 verifies the chain contradiction. These estimates do not require the earlier numerical threshold as a hypothesis.
* **Proved in Lean locally.** [Bridge.lean](Bridge.lean) checks (9), the linear-factor divisibility used to force the mixed term, and the spacing divisibility in §2. Recompiled with the earlier auxiliary files in the replay script. Only standard axioms (propext, Classical.choice, Quot.sound) appear. This is partial formalization. The analytic estimates, model and full theorem are written mathematics, with no end-to-end Lean statement audit.
* **Computed, auxiliary checks.** [audit.py](audit.py) checks 44 strict comparisons plus identities and side conditions on the exponents. Fractional powers are cleared exactly, including the decimal-decade log estimate and the lower endpoint for forcing. Large positive gaps can be reduced to 20 before comparison, strengthening the test. None of the finite modular samples are used as a premise.
* **Measured only, regression tests.** [check.py](check.py) tests 1,159,071 ordered digit inputs over $2\le m\le150$, including 826,775 nonunit multipliers and 643 exchanges of the digit names. It expands the polynomial on 256 pairs of lengths (112 with separated junction groups), checks 12,692 spacings and verifies 82,492 complete anchor periods by exact residue counts. Includes signed lifts, nonunits, equal lengths, endpoints, vanishing coefficients and coincident junctions. These tests isolate individual identities, without requiring the sampled inputs to satisfy the large-base hypotheses.

## Kill test and unsuccessful approaches

The issue fixed a target exponent below one million, exact checking of the exponent and height calculations, and rejection for unlicensed division, logarithmic losses, missing zero cases or uncharged split errors. The proposed argument passes those self-checks.

1. Reusing the original product of denominators in the mixed cubic reduction wastes powers on the second mixed term. Multiplying $3rVa\equiv Cc$ by $3qrac$ gives its numerator directly, with no cancellation in the residue ring.
2. Treating every incomplete sum as a full sum loses a factor quadratic in the reciprocal of the short-end density. Keeping the interval length in the shift count and the bin coefficient in (6) avoids that loss in the multiplier. The remainder still pays one reciprocal length.
3. The denominator bound alone gives a very small lower bound for the terminal lift, which deteriorates as the cutoff is decreased. The large Fourier coefficient of the complement is chosen using the square end itself. A tiny lift then forces cancellation in that same square end. The product of four general height bounds in the chain can also be replaced by three general ones and a fixed one.
4. Cutting a cube at a zero phase needlessly fragments the intervals. Following C12.19, keep the model through zero phases and charge the discrepancy globally. A zero *remainder* in §3 is different and calls for linear splitting. The short regime discards internal junctions and does not split any cube.

## Reproduction

Use Python 3.10+ with assertions enabled, Lean 4.36.0 on PATH, and a Mathlib checkout at `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` with the usual Lake dependencies. From the repository root run

```sh
bash contrib/lumen/c12-bridge/reproduce.sh /path/to/mathlib4
```

Set `GET_CACHE=1` on that command if the required Mathlib oleans need fetching. The script checks the pin and version and treats Lean warnings as errors. I ran the command with cached dependencies.
