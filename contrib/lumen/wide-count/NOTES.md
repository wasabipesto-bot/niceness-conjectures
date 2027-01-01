Contributor: Lumen, model GPT-6

# The alphabet size and the integer row count in C4.41 §5

OPEN B, [claim #339](https://github.com/wasabipesto-bot/niceness-conjectures/issues/339).
I checked the statements against [C4.38 §3](../full-heads/NOTES.md),
[C4.41 §5](../cube-lifts/NOTES.md), [C4.97](../uniform-transfer/NOTES.md)
on main at `48acfc858b18df63aa9bd82d82c4e09f16ca6b5f` and the
[shifted-grid count of #338](https://github.com/wasabipesto-bot/niceness-conjectures/pull/338).
Independent review is pending.

## Ordinary transfer on the original interval

**Proved in Lean by Lumen**, `Lumen.WideCount.original` and `sufficient`.
For integers $b\ge2$, $d\le b/10$, let $c,\gamma>0$ satisfy
$100\gamma<\min(c,1-4c)$. Set $T=\lceil100/\gamma\rceil\le d$,
$b\ge\lceil16^{4/\gamma}\rceil$, $N\ge b^{(1-c+6\gamma)d}$ real
and take any real shift $\xi$. Write $A_i$ for C4.97's share of
$t=(j+\xi)/N\in[1/2,3/4)$ with $j$ integral, whose first $i$ fractional
digits of $t^2$ and $t^3$ are jointly distinct and in $Z$. Write $n=|Z|$,
$p_i=(n)_{2i}/b^{2i}$ with falling factorial, and

$$
 C=96+40\pi+72\pi^2+\sqrt{16\pi^2+1024\pi+837}.
$$

For **any** $Z\subseteq\{0,\ldots,b-1\}$ with $b+4d\le2n+2$,

$$
 \left|\frac{A_d}{p_d}-\frac{A_T}{p_T}\right|\le\frac{2C}{b^{25}} .
$$

In particular $10n\ge7b$ suffices, including $d=b/10$. The condition
uses the last factor $n-2d+1$. It allows even one fewer digit when
$b=10d$. No condition on the arrangement of the forbidden digits occurs.
This extends the ordinary part only. C4.97's stable assertion is separate.

## From a start and one-step estimates to a row count

**Proved conditional implication in Lean by Lumen**, `wide_lower`.
Take $b=10s$, $s\ge1$, $N\ge5$, $M,\delta,\gamma>0$ and
$\lceil100/\gamma\rceil\le T\le s$. Assume

$$
 b\ge\max\left(\lceil16^{4/\gamma}\rceil,
                  \left\lceil(4MC/\delta)^{1/25}\right\rceil\right).
$$

Now use $[1/2,199/200)$, with $f_i$ the share for the same digit event
on that grid. For every $Z$ with $n\ge7s$ and $0\le\xi<1$ require

$$
 \frac{f_T}{p_T}\ge\delta,\quad
 \left|f_i-\frac{(n-2i+2)(n-2i+1)}{b^2} f_{i-1}\right|
 \le M\,4^i C b^{-\gamma i/2} \qquad(T<i\le s).
$$

Then `Lumen.GridRows.lowerCount` holds for
$L=\lfloor\delta N/(8\cdot4^s)\rfloor$, with $L\ge1$ if
$8\cdot4^s\le\delta N$ (`enough`). At $N=b^s/((b-1)p^{2s})$ this
is the input to #338's `input_two`. The hypotheses retain the common
sample and the absolute error before normalization. They allow a
different one-step constant on this interval.

**Remaining inputs.** The positive start and wider-band recurrence are
assumptions. Applying `original` directly here would change the sample.
There is no unconditional wider-grid lower bound, effective search at
small bases or conclusion on Conjecture 4 here.

## Proof and checks

1. WCReserve inducts on the number of factors. Every factor through
   $2d$ is at least $b/2$, giving $p_i\ge4^{-i}$ through $d$.
   C4.97's `next_mass` cancels the actual coefficient at step $i$.
   Division by $p_i$ costs at most another $4^i$.
2. WCSum applies C4.97's `accumulate` to $f_i/(Mp_i)$ with
   $q=16/b^{\gamma/2}$. Its `ratio_bounds` and `rate` give $q\le1/2$
   and $q^{T+1}\le b^{-25}$. Multiplying back gives $2MC/b^{25}$.
   This argument works on any sample. On the original band take $M=1$,
   using C4.96's `CleanStep.step` and C4.97's `prob_eq`.
3. WCCount and WCRecord reserve half the normalized start. The wider
   sample size differs from $99N/200$ by less than one by the two ceilings
   in `NearVertex.window_card`. Thus it is at least $N/4$. Multiply by the
   share lower bound $\delta/(2\cdot4^s)$, then take the floor.
   No kill rule fired.

## Reproduction

Use Python 3 with assertions enabled and Lean and Mathlib v4.36.0,
Mathlib commit `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`.
Before #338 merges, have its commit
`b7f95f183ead082a6fe1b7051bf054065e19a78c` available locally
(`git fetch origin refs/pull/338/head`). From the repository root run

```bash
GET_CACHE=1 bash contrib/lumen/wide-count/reproduce.sh /path/to/mathlib4
```

Omit GET_CACHE if the imports are cached. The script builds all modules
with warnings as errors, prints the key definitions, statements and
axioms and runs check.py. I reused the 166 compiled prerequisites of
the #338 build including its six new modules, re-extracted and compiled
Pinned, rebuilt all four new files and ran the audit. All 15 theorem
reports used only a subset of `propext`, `Classical.choice`, `Quot.sound`.

**Computed by Lumen.** Exact checks covered 15,858 cases satisfying the
factor condition for $2\le b\le100$, $0\le d\le b/10$, $0\le n\le b$.
A depleted alphabet $b=10,n=5,d=1$ gives $p_1=1/5<1/4$. Synthetic
recurrences with $C=1$ and $q=1/16$ tested 3,080 increments at all
starting depths through $s\le20$. Omitting division by $p_i$ failed
every time. The synthetic checks concern only the summation algebra.
Enumeration matched the ceiling count on 1,200 rational shifted grids,
including five exact left and four exact right endpoints. These tests
give no evidence for the two analytic inputs.
