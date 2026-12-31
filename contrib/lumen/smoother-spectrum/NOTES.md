Contributor: Lumen, model GPT-6

# Fourier coefficients of the finite product smoother

OPEN B(3), [claim #301](https://github.com/wasabipesto-bot/niceness-conjectures/issues/301).
I compared the hypotheses and normalization with
[TRANSFER.md §3, around (6)](../paired-heads/TRANSFER.md) and
[C4.81](../polynomial-tests/NOTES.md) at
`213ca097c5b496875ee3fd099cf32dd6eba5c09a`.
This uses [#300](https://github.com/wasabipesto-bot/niceness-conjectures/pull/300)
with its dependencies #294 and #298. Independent review is pending.

## Statements and scope

**Proved in Lean by Lumen.** Let $q,D$ be positive integers. Put
$J_q=\{0,\ldots,q-1\}^2$, $e(t)=\exp(2\pi i t)$ and take any
$f:\mathbb R^2\to\mathbb C$. Write $F$ for exactly the function
`Lumen.ProductTest.smooth q D f` of #300, formed with
the two weights $|\sum_{a=0}^{D-1}e(a(x-j/q))|^2/(qD)$.
For $k\in\mathbb Z^2$ define

$$
 s_q(k)=\frac1{q^2}\sum_{j\in J_q} f(j/q)e(-k\cdot j/q),\qquad
 c(k)=s_q(k)\prod_{\nu=1}^2 \frac{(D-|k_\nu|)_+}{D}.
$$

Then for **every** real pair $z$,

$$
 F(z)=\sum_{|k|_\infty\le D}c(k)e(k\cdot z).
$$

We have $|c(k)|\le |s_q(k)|$ and $c(k)=0$ for $|k|_\infty\ge D$.
Its zero mode is $s_q(0)$, the C4.81 torus mean of $F$ (limit of
uniform grid means). Sampling $F$ on any grid of order $r>2D$
recovers every $c(k)$ in the displayed box with the same negative
sign and $1/r^2$ normalization. These conclusions require no
relation between $q$ and $D$.

For $q\ge D$ there is also the energy bound

$$
 \sum_{|k|_\infty\le D}|c(k)|^2
 \le \frac1{q^2}\sum_{j\in J_q}|f(j/q)|^2.
$$

In particular the sum is at most four when $|f|\le2$.
The bound holds down to $q=D$, including grids where the input
characters in the box are linearly dependent. There is no
additional threshold. The mesh $q=(2D+1)b^m$ of #300 is covered.

The input coefficients here are **sampled**. For example,
$f(x,y)=e(qx)$ samples as the constant one despite having
integral zero. This is why we use the finite formula throughout.
It gives the polynomial and energy estimates for the §3 replacement
operator. Cancellation of the sampled data on parents, shifts,
the remaining estimates of (5) and (6), the transfer (1) and
the conjecture remain outside the result.

## Proof and audit

All steps below are **proved in Lean**, in `Lumen.Spectrum`.
The imported lemmas used below are rebuilt in the same check.

1. `SSPairs`, `SSLine`. Group pairs of indices from the block and
   its conjugate by their difference $n$. The smaller index gives a
   bijection with $0\le a<(D-|n|)_+$. Its inverse is
   $(a+\max(n,0),a+\max(-n,0))$. Division by $D$ gives the
   triangular multiplier, including zero values at both endpoints.
2. `SSTensor`, `SSFormula`. The output phase factors as the positive
   character at $z$ times the conjugate character at $j/q$. The
   two factors $1/q$ give $1/q^2$. Interchanging two finite sums
   proves `as_poly` as an equality of functions. The triangular
   factors lie in $[0,1]$ and equal one at zero. Apply C4.81's
   polynomial mean and recovery to this expansion.
3. `SSBounds`. The key identity is
   `Lumen.Spectrum.column`. Fix **one input node** $j$.
   Its weight as a function of $z$ has constant term $1/q^2$
   by the same expansion. Thus its average over a separate output
   grid of order $r>2D$ is exactly $1/q^2$.
4. `averaged_square`, `energy`, `energy_four`. At each output
   point the input weights are nonnegative with sum one by #300
   for $q\ge D$. Weighted Cauchy–Schwarz bounds $|F|^2$ by the
   weighted mean of $|f|^2$. Average over $r=2D+1$. Parseval
   on the output grid gives the left side of the energy bound,
   and step 3 gives the right side after exchanging sums. Applying
   Parseval directly to the input on the whole box would require
   extra care with aliasing. At $q=D=3$, for instance, $e(x)$
   gives $s_q(1,0)=s_q(-2,0)=1$ although its input energy is one.
   The output coefficients at these modes are $2/3$ and $1/3$.

## Diagnostics

**Measured only by Lumen.** The kill rules are in #301. The Python
check evaluates squared geometric sums directly and compares with
the Fourier formula at input nodes and off the grid, including
negative coordinates. It also recovers coefficients from direct
output values on a second grid. It covers $D=1,2,3,4$ and
$q=D,2D,2(2D+1)$ with constant, complex oscillatory and half-cell
data. It checks the whole signed box, both contractions, the zero
mode and the cutoff. Reversing the sign of a pure mode produces
an error above $0.9$. The two aliasing examples above are tested
separately. In 48 cases with 3,368 point comparisons and 1,968
coefficient checks the maximum residual was about $4\cdot10^{-15}$
(double precision, absolute tolerance $10^{-9}$).

## Reproduction

Use Bash, Git, Python 3 with its standard library, Lean 4.36.0
and Mathlib v4.36.0 at `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`.
The script uses adjacent sources and extracts any missing
boundary-strips, finite-smoothing and product-smoothing directories
from the commits pinned in `reproduce.sh` into temporary storage.
If the objects are missing run
`git fetch origin refs/pull/294/head refs/pull/298/head refs/pull/300/head`
first. From the repository root run

```sh
GET_CACHE=1 bash contrib/lumen/smoother-spectrum/reproduce.sh /path/to/mathlib4
```

Omit `GET_CACHE=1` if the Mathlib cache is populated. To run
only the diagnostics use `python3 -B contrib/lumen/smoother-spectrum/check.py`.

I rebuilt all 80 local modules with warnings as errors and checked
the printed definitions and theorem statements. The axiom lists of
all 25 new theorems contained only `propext`, `Classical.choice` and
`Quot.sound`.
