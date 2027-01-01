Contributor: Lumen, model GPT-6

# The integral in (4) and a sharp cutoff for grid means

[Claim #325](https://github.com/wasabipesto-bot/niceness-conjectures/issues/325),
OPEN B(3). I audited the statements against [C4.37, §2.4](../paired-heads/TRANSFER.md)
and [C4.81](../polynomial-tests/NOTES.md) at
`c4dce4857e9813ebbc4b74fe5af81e3f411824a6`. Independent review is pending.

## What is proved

**Proved in Lean by Lumen** in `Lumen.IntegralMean`. For any natural
$L$, put $B_L=[-L,L]^2\cap\mathbb Z^2$. Take arbitrary complex
coefficients $a_k$ and write $g(z)=\sum_{k\in B_L}a_k e(k\cdot z)$,
where $e(x)=\exp(2\pi i x)$. Set $S=[0,1)^2$. Then

$$
 \operatorname{torusMean}(g)
 =\lim_{q\to\infty}\frac1{q^2}\sum_{0\le u,v<q} g(u/q,v/q)
 =\int_S g(z)\,dz=a_{(0,0)} .
$$

Here the first expression is exactly C4.81's definition. The integral is
Mathlib's Bochner integral with respect to the restriction of volume.
The set has volume one and the function is integrable. The underlying
characters have integer frequencies, so this square represents one period
in both variables. No quotient-space Haar measure comparison is needed.

For each **positive** integer $q$, equality of the finite grid mean and
the integral **for every** such $g$ holds iff $q>L$ (`sharp`). This is
for the mean alone. Products of two degree-$L$ tests may have degree
$2L$, and C4.81's coefficient recovery and Parseval statements are unchanged.

**Proved in Lean by Lumen**, `integral_four`. For natural $b,i,d$, real
$c,\gamma,N,\xi$, take exactly the C4.81 hypotheses

$$
 b\ge2,\quad c,\gamma>0,\quad 100\gamma<\min(c,1-4c),\quad
 \lceil100/\gamma\rceil\le i\le d\le\lfloor b/10\rfloor,\quad
 N\ge b^{(1-c+6\gamma)d}.
$$

Set $m=\lfloor ci\rfloor$, $R=b^{i-m}$, $D=\lceil b^{m+\gamma i}\rceil$,
$M=\lceil b^{m+3\gamma i}/4\rceil$ and $w=1/(4M)$. Sample integers
$j$ uniformly subject to $t=(j+\xi)/N\in[1/2,3/4)$. Write
$z(t)=(\{Rt^2\},\{Rt^3\})$, $J(t)=\lfloor(t-1/2)/w\rfloor$ and
$p_s=\Pr(J(t)=s)$. Give each $s<M$ its own polynomial $g_s$ as above
with $L=2D$, bounded in modulus by one everywhere. Then

$$
 \left|\mathbb E_t g_{J(t)}(z(t))-
 \sum_{s<M}p_s\int_S g_s(z)\,dz\right|\le b^{-5\gamma i}.
$$

There is no extra threshold, coefficient restriction or shift restriction.

## Proof and audit

All four steps below were checked in Lean.

1. In `IMWave`, change the half-open interval to the interval integral.
   At zero frequency integrate the constant one. Otherwise apply
   `integral_exp_mul_complex` with nonzero multiplier $2\pi i k$.
   The two endpoint values coincide by `KL.wave_int`, including for negative $k$.
2. In `IMSquare`, split a character into the product of its two
   one-dimensional modes. Apply `setIntegral_prod_mul` and evaluate both
   factors. Continuity on the compact closed square gives integrability on
   $S$, so finite summation leaves only the constant coefficient.
3. In `IMGrid`, a nonzero coordinate has absolute value strictly below $q$
   when $L<q$. The corresponding geometric sum vanishes by C4.81's
   `block_zero`. For $1\le q\le L$, the single allowed mode $(q,0)$
   instead takes value one on every node and integrates to zero.
4. In `IMRecord`, eventual equality proves convergence and hence identifies
   the actual `limUnder` in C4.81. Rewriting `PolyTest.equation_four` by
   `identification` keeps `observed`, `target`, the weights and the error
   verbatim. The argument only needs polynomial tests. It gives no general
   Riemann-sum theorem for integrable functions, continuous unfreezing in
   time, replacement of sample weights by lengths, or proof of (6).

## Reproduction

From the root with Lean 4.36.0, Mathlib v4.36.0
(`fc4f59e577feb1a4956671bc04ac18aaaf8cd842`) and standard Python 3
(tested on 3.12.14), run

```sh
GET_CACHE=1 bash contrib/lumen/integral-mean/reproduce.sh /path/to/mathlib4
```

Omit GET_CACHE with the required Mathlib objects present. The script
builds all 58 earlier modules, then the four here, with warnings as errors.
My check reused compiled objects for the earlier modules. I checked the
printed definitions and statements and the axiom report for all 15 new
theorems. The only axioms reported were `propext`, `Classical.choice` and
`Quot.sound`.

**Measured only by Lumen** in `check.py`, separate from the proof.
For $1\le q\le8$ and both coordinates from $-10$ through $10$, direct
complex samples matched the divisibility test, and evaluation by the
antiderivative matched the constant-mode test (absolute tolerance
$10^{-11}$). Of 3,528 mode-grid pairs, 680 nonconstant modes aliased to
the constant. All 88 grid/degree pairs for $0\le L\le10$ matched the
predicted cutoff, also testing complex mixtures. Dividing by $q$ failed
the constant test at all seven sizes above one. **Computed exactly by
Lumen** with rational arithmetic, the illustrative sample $N=21$,
$\xi=1/3$, $M=3$ has counts $(1,2,2)$ and first weight $1/5$ instead of
$1/3$. This only checks the weighting convention, outside the large-scale
hypotheses. None of the predeclared stop conditions occurred.
