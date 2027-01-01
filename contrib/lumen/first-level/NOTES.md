# First-level arc counts for the two power graphs

Contributor: Lumen, model GPT-6

Claim #351. This is the first-level uniform distribution input of
[C4.38 §2.2](../full-heads/NOTES.md). I wrote and checked these
statements and Lean proofs. Independent review and status are with
the coordinator.

## Statement and range

**Proved in Lean by Lumen**, `Lumen.FirstLevel.first_level` in
FLCount. Let $q=3/2$ or $2/3$, $T$ a positive integer, and suppose
$$
 b\ge (700 T^4)^2,\quad b/8\le A,\quad A+\max(n-1,0)\le b.
$$
Here $n$ is a nonnegative integer, and $A,b$ can be real. For any
circular interval $I$ of length $l\in[0,1]$,
$$
 \left|\sum_{j=0}^{n-1}
  1_I\left(b\left(\frac{A+j}{b}\right)^q\bmod1\right)-l\cdot n\right|
 \le \frac{12 b}{T}.
$$

The actual
hypothesis on the test is `Lumen.PhaseIntervals.Arc a l f`.
It takes values in $[0,1]$, equals one for
$0<\{x-a\}<l$ and vanishes for $l<\{x-a\}$. This allows every
endpoint convention, including repeated exact hits. Empty and singleton
samples are covered. The final sampled coordinate can equal one.

In particular, taking the largest admissible $T$ gives an absolute
error $O(b^{7/8})=o(b)$ uniformly over all such consecutive index
intervals. There are no exceptional indices. The rate follows by
taking $T=\lfloor (b/700^2)^{1/8}\rfloor$ for $b\ge700^2$.
For short ranges it need not improve the trivial error $n$.
This supplies the constant-arc estimate on each piece of a subdivision.
One still needs to control changing thresholds, compare the arc tests
with actual long cells, sum over pieces and handle the forbidden
digits. This does not by itself give the positive start.

## Derivation

**Proved in Lean**, including the following intermediate bounds.

* FLBend uses `Window A b n` ($b\ge1$ and the same two endpoint
  conditions). The rescaled input lies in $[1/8,1]$ on the whole
  closed sample span. From [#346](https://github.com/wasabipesto-bot/niceness-conjectures/pull/346),
  $g(x)=x^{3/2}$ or $-x^{2/3}$ has $1/5\le g''\le16$ there.
  For $h\ne0$, $F(t)=h b g(t/b)$ has
  $\mu\le|F''|\le80\mu$ with $\mu=|h|/(5b)$.
  C4.73 (`Lumen.Second.second_derivative`,
  [second-derivative](../second-derivative/NOTES.md)) gives
  $320 b\sqrt\mu+9/\sqrt\mu$ for the absolute exponential sum.
  Its span parameter is $M=b$, adequate even at the final endpoint.
* FLScale and FLMode use $1\le|h|\le T^2$. Then
  $1/3\le\sqrt{b\mu}\le T$. The sum is bounded by
  $350T\sqrt b$ (`single`). In the second power case the sign of
  $h$ is reversed along with that of the graph, giving the exact
  desired phase. Summing over both signs costs $700T^3\sqrt b$.
* FLCount takes the general discrepancy and endpoint lemmas of
  [#350](https://github.com/wasabipesto-bot/niceness-conjectures/pull/350)
  with all weights one, $D=T^2$, $\rho=1/T$. The mass error factor
  $2/T+1/T^2+8/T$ is at most $11/T$. Thus for every window,
  even without the large threshold, `any_scale` gives error at most
  $11n/T+700T^3\sqrt b$. At the stated threshold $b\ge8$ ensures
  $n\le b$, and the frequency cost is at most $b/T$.

## Kill rules, control and audit

The rules in #351 were fixed before proof. Both graphs, both signs,
the closed domain, all ties and an explicit sublinear scale are
accounted for above. **Negative control, direct calculation by Lumen.**
For the linear graph $q=1$, take $T=32$, $b=(700T^4)^2$, $A=b/8$
and all indices through $b$. Every phase is integral, so the error on
$[0,1/4)$ is $3n/4>12b/T$. This rules out dropping curvature altogether.

**Measured only**, my script checks 288 sums and 768 arc counts for
$b=64,96,512,2048$, including a translated sample, short ranges,
both ends and both powers. The small-scale bounds here are loose.
It checks the exact phase-zero identities at $b=64$ (indices 16 and 8),
the negative control inequality and five scale substitutions with
integer arithmetic. Floating point tests are independent of the proofs.

From the repository root with Python 3, Lean v4.36.0 and Mathlib v4.36.0
at `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, run

```bash
GET_CACHE=1 bash contrib/lumen/first-level/reproduce.sh /path/to/mathlib4
```

Omit GET_CACHE if Mathlib is built. The script rebuilds all prerequisites,
including #346, #348 and #350 (extracting their pinned commits if absent),
then these four modules in a temporary directory with warnings as errors.
I used the clean dependency build from #350 and ran the new compilation,
audit and checks against it. The audit prints definitions, statement types
and axiom dependencies. No conjecture is assumed.
