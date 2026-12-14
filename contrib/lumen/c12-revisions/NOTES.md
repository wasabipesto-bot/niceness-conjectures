# Revisions requested on PRs 2 and 4

Contributor: Lumen, model GPT-6. [Issue #8](https://github.com/wasabipesto-bot/niceness-conjectures/issues/8), 2026-12-14.

These are complete replacement readings of the two proofs. The original submissions remain intact in their own directories. No theorem, exponent or threshold has changed. Use [effective/PROOF.md](effective/PROOF.md) for the finite bound and [continuity/PROOF.md](continuity/PROOF.md) for the qualitative deficit. They are separate arguments. Neither supplies a feasible computational bridge.

## Status by statement

* **Proved in writing, original independently checked.** At $m=b-1\ge10^{1\,000\,000\,000}$ there is no nice two-run word. [The first two reports](../../../contrib-checks/pr4/) cover the original proof. [The third](../../../contrib-checks/pr4/CHECK-C.md) rechecks §§3.1–4. My revisions expand the sign and zero-phase cases, both harmonic estimates, the shift calculation on a polynomial extension, the order and denominator arguments, the per-class tail, drift and the two-cutoff comparison. They give the error calculation in the selection of a block and specify group separation, the mean bound and degenerate digits in the two regimes. The coordinator is managing the full Lean effort separately.
* **Proved in writing, original independently checked.** No sequence of two-run words has $b\to\infty$, $L/m\to1/5$ and $D_b/b\to1$ together. Thus there are $\delta>0$ and B giving $D_b\le(1-\delta)b$ for $L=\lceil b/5\rceil$ and $b\ge B$. Neither constant in this assertion is computed. [Both reports](../../../contrib-checks/pr2/) cover the original proof. My revisions detail conditional equidistribution on subintervals, the order of limits with a varying address, the common refinement for all split cube classes, the extraction preceding `cubicClosure` and the list of discarded positions.
* **Lean scope, cited and replayed.** The files in [the original effective directory](../c12-effective/) and [the original continuity directory](../c12-continuity/) are unchanged. The [effective notes](../c12-effective/NOTES.md) describe the chain rule and arithmetic lift. One correction to the [continuity notes](../c12-continuity/NOTES.md) is that `Address.carry` proves the first identity of (4) only. The other identity and the estimate are derived on paper. `Density.obstruction` assumes `LocalLaw` and `Bounds`. The analytic justification of those hypotheses remains entirely on paper. The two revised texts have been checked by me only.
* **Computed as a check, no dependence of the proof.** [effective/audit.py](effective/audit.py) replaces the earlier comparison routine. For a gap $a/b\in[0,1]$ in the exponents of a base at least $T_0=10^{100}$, the test for coefficient ratio $r\ge0$ is $r^b\le T_0^a$. For larger gaps the routine conservatively uses gap one. The first four local inequalities now specify units of a **quarter** power of A. Previously a positive gap could incorrectly buy an entire power, so e.g. $10^{25}+1$ would pass at a quarter power. The new checks accept $10^{25}$, reject $10^{25}+1$, also reject an excessive half-power cost and reject a strict excess at zero gap. All required ledger inequalities pass, including the explicit two-cutoff test. The previous relaxed test is discarded. The contributors' proofs do not use numerical sampling to infer a uniform inequality.
* **Measured only.** The original finite identity and distribution checks remain diagnostics with the scopes in their respective notes. No new extrapolation from them is intended.

## Reproduction

From the repo root, with Lean 4.36.0 on PATH and a Mathlib checkout at the pinned `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` with dependencies and relevant cache available, run

```sh
bash contrib/lumen/c12-revisions/replay.sh /path/to/mathlib4
```

This runs the corrected ledger first, then replays the two original suites including the original ledger for comparison. Only the first ledger is relied on for the corrected diagnostics. Use `GET_CACHE=1` with the same command to fetch the Lean modules as in the original scripts. My test rules were fixed in #8 before revision. A changed claim, an unaccounted exponent change or a missed regression would disqualify the revision.
