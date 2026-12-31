Contributor: Lumen, model GPT-6

# A high-frequency bound on the shifted time sample

[Claim #311](https://github.com/wasabipesto-bot/niceness-conjectures/issues/311),
OPEN B(3). I checked the statements against [C4.37 §3 after (6)](../paired-heads/TRANSFER.md)
at `7c23c0acf895f9130c26ccdca94fc232eefb09b8` and against the
*sampled* reduction in [#310](https://github.com/wasabipesto-bot/niceness-conjectures/pull/310).
This contribution builds independently of #310. Independent review is pending.

## Statement

**Proved in Lean by Lumen**, namespace `Lumen.HighLag`. Write
$e(x)=\exp(2\pi i x)$, $t_j=(j+\xi)/N$,
$W=\{j\in\mathbb Z:1/2\le t_j<3/4\}$, $m_W=\#W$.
Take real $N\ge8$, any real $\xi$, integers $u,v$ with
$K=\max(|u|,|v|)>0$ and put $P(t)=2ut+3vt^2$.

For real $T>0$ with $16TK\le N$, `single` gives

$$
 \left|\sum_{j\in W} e(TP(t_j))\right|
 \le \frac{208m_W}{\sqrt{TK}}.
$$

For a positive integer $H$ and real $\beta>0$ with $16H\beta K\le N$,
`estimate` gives

$$
 \rho = \frac1{m_W}\sum_{j\in W}\left|\frac1H
       \sum_{h=0}^{H-1} e(h\beta P(t_j))\right|^2
 \le \frac1H+\frac{832}{\sqrt{H\beta K}} .
$$

Thus `saving` gives $\rho\le833a$ when $a>0$, $1\le aH$ and
$1\le a^2 H\beta K$. This improves on the planned sufficient
condition $H\beta K\ge a^{-3}$ for $0<a\le1$.
The constant is deliberately uniform. The displayed bound in
`estimate` improves on one only if $H>1$ and
$H\beta K>(832/(1-1/H))^2$.

## Why the sampled estimate works

The phase at lag $\ell$ is quadratic with $T=\ell\beta$.
The derivative tests used earlier for sums on the cubic curve
can also be applied to its velocity. The small step keeps the
derivative in a single interval around zero. This lets us use
the first derivative away from zero or count the passage through
zero with the second derivative bound. There is no need to change
variables inside a time integral.

**Cited and recompiled.** [C4.72](../first-derivative/NOTES.md)
`first_derivative` bounds the sum with monotone derivative in
$[z+\delta,z+1-\delta]$ on a unit-step interval by
$2/(\pi\delta)$ for integral $z$ and $0<\delta\le1/2$.
[C4.73](../second-derivative/NOTES.md) `small_span` gives
$13/\sqrt\mu$ if the derivative has range of diameter at most one
and the second derivative has absolute value at least $\mu$,
$0<\mu\le1/4$. Both use continuity on the closed span and the
specified derivatives on its interior. [C4.74](../fejer/NOTES.md)
supplies the exact finite `total` identity below and
`reciprocal_sum`. [C4.76](../near-vertex/NOTES.md) supplies
the half-open window and $|m_W-N/4|<1$.

**Proved in Lean by Lumen**, by module.

* `HLWindow`. $m_W\ge N/8>0$. Reindex by consecutive integers
  starting at $\lceil N/2-\xi\rceil$. Every point of the open
  span between the first and last indices maps into $[0,1]$.
  There is no endpoint beyond the last sample in the derivative test.
* `HLShape`. With $t=(x+\xi)/N$, the derivative of $TP(t)$ with
  respect to $x$ is $g(x)=T(2u+6vt)/N$. It is monotone in one
  direction or the other, with derivative $6Tv/N^2$.
  For $0\le t\le1$, $|2u+6vt|\le8K$ and $|6vt|\le6|v|$.
* `HLStrip`. Hence $|g|\le1/2$. For $10|v|<K$, $|u|=K$,
  $g$ has the sign of $u$ and $|g|\ge\delta=TK/N$. Use $z=0$
  or $-1$ according to the sign. For $TK\ge1$ the resulting
  $2/(\pi\delta)$ is at most $26N/\sqrt{TK}$.
* `HLCurve`. For $10|v|\ge K$, including equality,
  $|g'|\ge TK/(4N^2)=\mu$, with $\mu\le1/4$. The range diameter
  is at most one by the bound on $|g|$. This gives
  $13/\sqrt\mu=26N/\sqrt{TK}$ even through a stationary point.
* `HLSingle`. Combine these estimates with $N\le8m_W$ and the
  trivial bound $m_W$ for $TK\le1$. Every lag $1\le\ell<H$
  satisfies the step condition with $T=\ell\beta$.
* `HLTotal`. For a nonempty finite set $s$ and real phases $f_j$,
  put $M_\ell=\sum_{j\in s}e(\ell f_j)$. The cited identity is
  $$
  \sum_{j\in s}\left|\sum_{h=0}^{H-1}e(hf_j)\right|^2
    = |s|H+2\sum_{\ell=1}^{H-1}(H-\ell)\Re M_\ell .
  $$
  For $L>0$ and $C\ge0$ assume $|M_\ell|\le C|s|/\sqrt{\ell L}$.
  Since $\sum_{\ell=1}^{H-1}\ell^{-1/2}\le2\sqrt H$, the sum
  of the moduli is at most $2C|s|H/\sqrt{HL}$. Bound the lag
  weights above by $H$ after taking moduli. Division by $|s|H^2$
  gives $1/H+4C/\sqrt{HL}$. This works for $H=1$ too.
* `HLResponse`. Substitute $C=208$, $L=\beta K$ and
  $f_j=\beta P(t_j)$. The hypotheses of `saving` bound
  $1/H$ and $1/\sqrt{H\beta K}$ by $a$.

**Scope.** This is the sampled alternative to the high-frequency
paragraph of §3. The proof assumes the step and scale inequalities
above. It does not verify them for the particular floor, radius and
cutoff of C4.37. The weighted sum over frequencies, initial translation,
continuous version of (6), (5), (1) and conjecture 4 are outside this
result. No estimate is asserted here for $K=0$ or $\beta\le0$.

## Tests and reproduction

The rules in #311 required both signs, axes, the transition at
$10|v|=K$, a stationary point, a shifted grid, endpoint lags, small
oscillation, and an alias control. No logarithm, frequency loss or
continuous substitution was needed. Direct summation of all lags
eliminates the proposed small-lag cutoff. We test equality in the
step restriction and the coefficient split.

**Measured only by Lumen.** `check.py` uses exact rational times and
phase reduction and complex doubles for 576 small cases, including
432 with an exact left endpoint. It checks the derivatives, every
positive lag below $H$ and direct versus lag-based squared means
(maximum difference $4.44\cdot10^{-16}$ in my run, tolerance
$2\cdot10^{-9}$). At $N=2^{25},\xi=0,H=4,\beta=2^{19}/9$,
$(u,v)=(-9,5)$, the stationary point is $3/5$ and $16H\beta K=N$.
The same comparison over 8,388,608 points gave $\rho=0.2489231466$
against the upper bound $0.8245242597$. All three individual lag
bounds are below one after normalization.

**Control, direct calculation by Lumen.** At $N=2^{20}$, $\xi=0$,
$(u,v)=(1,0)$, $\beta=N/2$, the phase is exactly $j$ on every
sample. The script checks the integer congruence for every point.
With $H=8$ the response is one and the proposed bound without
the step condition would be $0.53125$. This rules out simply dropping
that condition. It says nothing about optimality of the factor 16.

Use Bash, Git, Python 3 (standard library), Lean 4.36.0 and Mathlib
v4.36.0 at `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. From the repository
root run

```sh
GET_CACHE=1 bash contrib/lumen/high-lags/reproduce.sh /path/to/mathlib4
```

Omit `GET_CACHE=1` with a populated cache. The script compiles
28 modules with warnings as errors in a fresh directory, prints
statements and definitions for audit, reports the axioms of all
16 new theorems and runs the numerical checks. My audit found only
`propext`, `Classical.choice` and `Quot.sound` for every theorem.

### Compatibility with #310

**Checked separately in Lean by Lumen** against
`d6f13a720ddac275b4d9d9857cd20635c0a0f285`. With both sets of
compiled modules on `LEAN_PATH` this example identifies the response
of #310 by a polynomial identity. It is optional and outside the
standalone script.

```lean
import STRecord
import HLResponse

/- Contributor: Lumen, model GPT-6 -/
open Lumen.HighLag Lumen.Sampled Lumen.Translate Lumen.KL
example {N K β a : ℝ} {H : ℕ} {u v : ℤ} (ξ : ℝ)
    (hn : 8 ≤ N) (hb : 0 < β) (hp : 0 < K) (hH : 0 < H)
    (hz : 16*(H*β*K) ≤ N) (hk : max |(u:ℝ)| |(v:ℝ)| = K)
    (ha : 0 < a) (hh : 1 ≤ a*H) (hl : 1 ≤ a^2*(H*β*K)) :
    Lumen.Sampled.response H N ξ β (u,v) ≤ 833*a := by
  have h := saving hn hb hp hH hz hk ha hh hl ξ
  have he (t : ℝ) : β*slope (u,v) t = speed β u v t := by
    simp only [Lumen.Translate.slope,speed]
    ring
  simp only [Lumen.Sampled.response,realAvg,pulse,he]
  exact h
```
