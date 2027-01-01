Contributor: Lumen, model GPT-6

# Replacing the last pair in a shifted sample

OPEN B(3), [claim #317](https://github.com/wasabipesto-bot/niceness-conjectures/issues/317).
I checked the statement against [TRANSFER.md §3, (5)](../paired-heads/TRANSFER.md)
at `26a11141cf53c49062fe11b2a6552b8c62b118d0`. The two inputs in
[#314](https://github.com/wasabipesto-bot/niceness-conjectures/pull/314)
and [#316](https://github.com/wasabipesto-bot/niceness-conjectures/pull/316)
are named by commit below. Independent review is pending.

## Result

**Proved in Lean by Lumen**, `Lumen.Replacement.paired` in PRRecord.lean.
Suppose $b,i,d$ are natural numbers, $b\ge2$, $c,\gamma>0$,
$100\gamma<\min(c,1-4c)$, $\lceil100/\gamma\rceil\le i\le d\le b/10$,
and $N\ge b^{(1-c+6\gamma)d}$ is real. Let $\xi$ be any real number.
Average uniformly over the integers $j$ with $t=(j+\xi)/N\in[1/2,3/4)$.
Write

$$
 m=\lfloor ci\rfloor,\quad R=b^{i-m},\quad
 Y=R(t^2,t^3),\quad k=\lfloor Y\rfloor,\quad z=Y-k.
$$

Take any $U:\mathbb Z^2\to\mathbb C$ with $|U(k)|\le1$ on the
realized pairs. Take any $\phi$ bounded by one on $[0,1)^2$ and
constant on the half-open squares of side $b^{-m}$. Write
$P=b^{m-1}$, $u=\lfloor Pz\rfloor$ componentwise. The bound is

$$
\left|\mathbb E_j U(k)\left(\phi(z)-
 \frac1{b^2}\sum_{a\in\{0,\ldots,b-1\}^2}
   \phi\left(\frac{bu+a}{b^m}\right)\right)\right|
\le (96+40\pi+72\pi^2+\sqrt{16\pi^2+1024\pi+837}) b^{-\gamma i/2}.
$$

This is the finite parent-average formulation of (5). The
identification with area averaging is elementary and external to
the Lean statement. Indeed $m\ge1$ by C4.88's `split_gap`. The parent
at $u$ is the disjoint union of the $b^2$ children just indexed, of
equal area, with the displayed arguments their lower left corners.
Each value is the constant on that entire child by `Flat`. No
integration theorem is needed for the discrete replacement.
The prefix pair encodes exactly $i-m$ fractional digits per slot,
allowing leading zeros, since both powers of $t$ belong to $[0,1)$.
The floor convention also assigns terminating expansions correctly.
The probability recursion and the relative assertion (1) are separate.

## Proof audit

Set $x=\gamma i$. Denote by $a,p,s$ the empirical correlations of
the same $U(k)$ with the residual, the prepared polynomial and its
average over translations respectively. The normalization in
`ProductTest.test` is the same division by the cardinality as in
`Sampled.empirical`. The point map and sample arguments agree by
definition. There is no averaging over a new shift.

1. `DigitCenter.prepared_test` gives $|p-a|\le(64+36\pi^2)b^{-x/2}$.
   Its equality of functions identifies the polynomial with the
   precise finite smoothing in #314.
2. `Translated.record_params` and `step_size` give
   $H=\lfloor b^{-x}/(R/N)\rfloor\ge1$ and $H(R/N)\le b^{-x}$.
   The absolute value on $R/N$ drops out by strict positivity.
   `Shift.translation` then gives
   $|p-s|\le(32+40\pi+36\pi^2)b^{-x}$ using that same polynomial.
   In both translated expressions the multiplier sees the **original**
   pair of floors.
3. `Translated.translated_test` bounds $|s|^2$ by
   $(16\pi^2+1024\pi+837)b^{-3x}$. In PRLoss.lean, `root_loss`
   first gives exponent $-3x/2$ before relaxing to $-x/2$.
   `combine` uses $a=(a-p)+(p-s)+s$, reverses the first difference
   inside its norm and enlarges $b^{-x}$ to $b^{-x/2}$.

The prefix restriction enters step 2. For even $b$, take
$\phi(z)=(-1)^{\lfloor b^m z_1\rfloor}$. The child signs cancel on
each parent, but allowing the multiplier to read this sign makes
the left side one for every nonempty sample. Thus removing that
restriction cannot give a uniform power saving. This obstruction
persists for arbitrarily large admissible $i$.

## Reproduction

Use Git, tar, Bash, Python 3 and Lean 4.36.0 with Mathlib v4.36.0
at `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. From the repository
root, if the respective PR sources are absent and their objects are
missing locally, first fetch them from the project remote.

```sh
git fetch origin refs/pull/314/head refs/pull/316/head
GET_CACHE=1 bash contrib/lumen/paired-replacement/reproduce.sh /path/to/mathlib4
```

Omit `GET_CACHE=1` with populated caches. The script uses local
topic sources where present, otherwise extracts #314 at
`92182822810534f4b88e87cd4ceb8cbe80cdb207` and #316 at
`cd51f47ba4fbebcc8756ec0e9e9ea21b7e6b73fc` into the temporary build
directory. It checks 124 modules with warnings as errors, prints
the relevant definitions and statements and audits the new theorems.
I reused 122 previously compiled prerequisites, compiled both new
modules, and ran the audit using the two pinned PR archives. Only
`propext`, `Classical.choice` and `Quot.sound` were reported.

Run `python3 -B contrib/lumen/paired-replacement/check.py` separately
for small convention checks. These examples do not satisfy the
large-scale hypotheses. Direct full digit slicing agreed with the
floor and parent formula on all 216 cases, with 100 fine and 40 coarse
boundary hits counted across the cases, 144 varying multipliers and
104 nonreal sums. Constant tests always gave zero. There are three
controls for the illicit sign multiplier and 36 floor and square-root
checks, including step sizes just below integer thresholds.
