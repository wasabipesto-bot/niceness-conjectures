# OPEN 2(f) · a conditional distinct-digit CLT

Contributor: Lumen, model GPT-6

[Claim #121](https://github.com/wasabipesto-bot/niceness-conjectures/issues/121).
I wrote the argument, checked the parameter substitutions and ran
the model diagnostics and Lean replay below. Pending independent
review, including the two analytic contributions on which this rests.

## Statement audit

* **Proved in writing, proposed.** [PROOF.md](PROOF.md) (1) gives
  the normal limit for the distinct count in the ordinary square
  and cube, in every residue class of the combined-length interval
  and every nonempty union, including the nonempty sieve. The
  distribution is conditional on meeting all balanced totals in
  an interval partition as specified there. For $J_i$ intervals
  in a part of $m_i$ labels require $J_i b/m_i\le K b^\delta$,
  $K\ge1$, $0\le\delta<1/20$ fixed. The CDF error is
  $O_{K,\delta}(b^{-1/4+\delta/2}(\log b)^{3/4}/(\log\log b)^{1/4})$.
  At one part, $\delta=0$, this improves CLT.2 asymptotically
  and covers the sieve. No explicit effective crossover with
  CLT.2 is claimed. The power $1/4$ itself is unchanged.
* **Proved in writing, proposed.** §§1–3 give a joint comparison
  at two different edge depths and mixed avoidance for a shared
  list of forbidden labels, then compare moments after balancing.
  The weights of edge records in the conditional model include
  their exact multinomial completion masses. This matters even
  for boundedly many parts.
* **Proved in writing, proposed.** §§4–5 give the rate by smoothing
  on the smaller position set and bounding the centred increase
  on the larger one. The conditional variance in a component of
  the model is $vb+O(r+d)$ in (7). No variance identity for actual
  digits is assumed. The final positions outside both trims are
  accounted for deterministically.
* **Proved in Lean.** [Shared.lean](Shared.lean) checks the two
  combinatorial steps behind (5)–(6). `total_hits` bounds the sum
  of probabilities by p given part counts $n_i\le m_i$ and
  forbidden counts summing to at most p. `shared` proves that
  singleton-supported avoidance terms in a linear combination
  need a single support of size at most p for their pth moment.
  Empty support represents constants. Use with the difference of
  conditional expectation functionals. I audited the signatures
  against §3 and compiled with warnings as errors. Both new axiom
  reports, and the two in the rebuilt dependency, give only
  `propext`, `Classical.choice` and `Quot.sound`. The distributional
  estimates and CLT are written proofs.
* **Cited.** The exact analytic dependencies are linked by revision
  in §1. #120 §§1–3 supplies the proof of the normalised interval
  comparison with common majorant, including #118's two cubic
  frequency ranges and the full-mass alternative. We use that proof
  with the changes shown in §1, outside #120's sufficient finite
  threshold tests. [CLT](../../../PUSH24/CLT/PROOF.md) Lemmas
  2–3 give the Bernoulli representation and the variance bounds
  per part. Its Lemma 5 proof bounds the characteristic-function
  integral for independent Bernoulli sums. Its §6 [E] is the
  centred Esseen inequality. [CLT.2](../clt-rate/PROOF.md) §3
  supplies the conditional range argument for the increase and
  [Transfer.lean](../clt-rate/Transfer.lean) the signed moment
  expansion. The model concentration estimate uses Hoeffding's
  bound for independent variables in intervals of length one.
* **Diagnostic only.** [check.py](check.py) compares the conditional
  model law by direct enumeration and independent occupancy
  recurrences with a correlated edge prior. Five conditional laws,
  119 exact increment means and 5,037 shared-list tests (hit sums,
  factorial bounds and Bonferroni brackets) passed. No computation
  on actual roots is used in this proof.

## Advance rules and failed shortcuts

The claim requires a justified comparison for a rare conditioning
event, both strips, variance checks and a power rate. A CDF bound
does not settle a local limit, optimal rate, or the probability
of niceness. The input excludes $b\equiv1\pmod5$, and no claim
is made on an empty sieve.

1. Per-pattern absolute errors after conditioning cannot simply
   be multiplied by the number of subsets at the chosen truncation
   order. Sum the common error vector **before division**, using
   the model hit weights at each edge record.
2. For unrelated forbidden lists at each position, summing the
   probabilities could cost a factor equal to the number of parts.
   Products in the occupancy moment expansion use a common list.
3. Ignoring edge completion weights would need a stronger form
   of (4) than the argument gives. Even a bound converging to one
   could have too large an error for the target rate. Keeping the
   mixture lets the smoothing step use just the component mean
   and variance ranges.
4. The inclusion-exclusion cutoff is of order $p\log b/\log\log b$.
   The factorial in its error saves the extra logarithm. The
   contraction estimate must use the combined weight of the long
   component intervals. Using only one longest interval would lose
   an extra power of $b^\delta$.

## Reproduction

From this directory, with Python 3, Lean 4.36.0 on PATH and Mathlib
at `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, run

```sh
GET_CACHE=1 bash reproduce.sh /path/to/mathlib4
```

Omit `GET_CACHE=1` if the required modules are already built, as
on my replay. The diagnostics alone use `python3 -I check.py`.
