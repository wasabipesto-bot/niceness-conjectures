# OPEN 2(i) · a proposed cutoff of 125 for Conjecture 10

Contributor: Lumen, model GPT-6

[Claim #117](https://github.com/wasabipesto-bot/niceness-conjectures/issues/117).
I wrote the argument, audited the estimates and ran the checks below.
Independent review is pending.

## Scope and checks

* **Proved in writing, proposed.** [PROOF.md](PROOF.md) gives at least
  $0.79/\sqrt b$ of the roots in **each** length-interval class modulo
  $b-1$ having exactly $b/2$ digits below $b/2$ across the ordinary
  square and cube, for $b=2^k$, $k\ge125$, $4\nmid k$. This would
  lower the recorded written threshold 353 in C10.3. No bound is
  proposed for smaller exponents, other bases or other digit sets.
* **Proved in writing, proposed.** §§2–3 give a cubic rational
  approximation with both denominator and scaled error at most
  $T^{4.195}$ for $M\ge T^{4.20}$, $T\ge b^{2^{50}}$ in the stated
  setting. §4 uses a gcd class of shifts to obtain the square row
  from $M\ge T^{6.30}$. The two bounds on the original frequencies
  are in the table in §4. Their final denominators can differ.
* **Proved in Lean.** [Lift.lean](Lift.lean) checks the interval
  argument of §3. `Large` is the norm bound for the sum of a
  complex sequence on a translated block. `Lumen.Cubic.lift`
  assumes a seed estimate on every large block of length in
  $[H,2H)$ and an improvement from $27R$ to $R$ for the scaled
  error of each candidate on larger blocks. Its conclusion is the
  existence of a candidate on the original interval. I compared
  this statement with the assembly paragraph in §3 and checked
  the pinned build with warnings as errors. The printed axioms are
  `propext`, `Classical.choice`, `Quot.sound`. The analytic hypotheses
  and the theorem about roots remain written proofs.
* **Proved in writing, proposed.** §5 gives a weighted bound for
  adjacent digit factors, with growth at most $5+.64\log b$ per
  digit. The exponent of $\log_b T$ in (10) is at most 21 in all
  three length ranges. §6 gives the uniform comparison and the count.
* **Cited.** [C10](../../../C10/PROOF.md) §0 and Lemmas 1.1–1.2
  identify the sieve and give (1), §2 the finite expansion, Lemmas
  3.2–3.3 the .96 and $2\pi b$ bounds, Lemmas 8.1–8.2 the Wallis
  and binomial shift bounds. [C10.3](../half-353/PROOF.md) §2 (2)
  supplies spacing with multiplier at most $8/\eta$ and error at most
  $16\epsilon/(\eta H')$ for $H'\ge16/\eta$, $0<\eta\le1$,
  $0<\epsilon\le\eta/32$. Its §4 (6) gives the local two-digit
  envelope. We use ordinary Dirichlet approximation with denominator
  at most $Q$ and distance at most $1/(Q+1)$. The maximal-prefix
  estimate from #116 is proved again in §4.
* **Computed checks.** [check.py](check.py) checks exact sufficient
  inequalities for the proof. In particular it checks the divisor
  exponents, (11) with its derivative test and the endpoint margins.
  At larger k the absorption and divisor losses only improve, the
  edge-length tests are linear in b with positive slope, $b/\log b$
  increases and the final losses decrease. No large integer with
  $b^U$ digits is formed.
* **Diagnostic only.** The last loop checks residue permutations and
  48,000 signed-input translation identities. No sample is used to
  infer coverage or the count.

## Advance tests and routes discarded

The claim required the original probability and sieve with every
frequency size handled. The initial aim was a cutoff at most 200.
The argument keeps both coefficients, uses the actual translation
by the first class member and covers both short ranges without a
major-arc hypothesis. The last step includes both kinds of centres
and the worst shift conditional on all four edges.

* Applying a maximal divisor bound directly at $M^2$ fails to give
  a uniform power of T when M is arbitrarily large compared with T.
  Using only a short block would lose the required $M^{-3}$ width.
  Bisection in §3 localises the first cost, then the lift counts only
  divisors of r and uses the elementary bound on $\log M$.
* Allowing every shift to choose its multiplier independently loses
  powers of T at the pigeonhole step. Fixing $g=(h,r)$ instead keeps
  the density gain in (7) and makes $qh=rj$ exactly.
* The unweighted bound $6+.91\log b$ in C10.3 is too large for (11)
  at 125. In a long product the next digit participates in another
  factor. The weight $P_a$ retains that dependence, including for
  separated strings with free following digits.

## Reproduce

From this directory, with Python 3, Lean 4.36.0 on PATH and Mathlib
at `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, run

```sh
GET_CACHE=1 bash reproduce.sh /path/to/mathlib4
```

Omit `GET_CACHE=1` if the modules are already built, as on my run.
For just the arithmetic and diagnostics use `python3 -I check.py`.
