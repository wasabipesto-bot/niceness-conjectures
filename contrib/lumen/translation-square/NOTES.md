Contributor: Lumen, model GPT-6

# The translation average, its square and the frozen grid test

[Claim #307](https://github.com/wasabipesto-bot/niceness-conjectures/issues/307),
OPEN B(3). I checked the statements against
[TRANSFER.md §3, around (6)](../paired-heads/TRANSFER.md) and
[C4.81](../polynomial-tests/NOTES.md) at
`e2761540350d49706e6ff927c477ed382c2fe145`.
Independent review is pending.

## Statements

**Proved in Lean by Lumen**, namespace `Lumen.Translate`.
Let $D\ge0$, $H\ge1$ be integers, $t,\beta$ real,
$B_D=[-D,D]^2\cap\mathbb Z^2$, $e(x)=\exp(2\pi i x)$.
For arbitrary complex coefficients $a_k$ set

$$
 F(z)=\sum_{k\in B_D} a_k e(k\cdot z),\qquad
 A(t,z)=\frac1H\sum_{h=0}^{H-1} F(z+h\beta (2t,3t^2)).
$$

Put $p_k(t)=H^{-1}\sum_{h=0}^{H-1} e(h\beta(2k_1 t+3 k_2 t^2))$,
$c_k=a_k p_k(t)$. At every real pair $z$ the polynomial for $A$
has coefficients $c_k$ on $B_D$. For $|A|^2$ the degree box is
$B_{2D}$ and the coefficient at $\ell$ is

$$
 \sum_{\substack{u,v\in B_D\\u-v=\ell}}c_u\overline{c_v}.
$$

In particular the C4.81 torus mean of $|A(t,\cdot)|^2$ is exactly

$$
 E(t)=\sum_{k\in B_D}|a_k|^2 |p_k(t)|^2
 \le\sum_{k\in B_D}|a_k|^2.
$$

The same identity holds on every uniform grid with $q>2D$ points
per axis. The formal mean here is the limit of the uniform Riemann
sums. These statements give the inner, spatial calculation of (6).

**Application of (4), also proved in Lean.** Suppose $|F|\le2$
everywhere. Then $|A|^2/4$ is a valid polynomial test in C4.81.
Assume
$b\ge2$, $c,\gamma>0$, $100\gamma<\min(c,1-4c)$,
$\lceil100/\gamma\rceil\le i\le d\le\lfloor b/10\rfloor$ and
$N\ge b^{(1-c+6\gamma)d}$. Take $m=\lfloor ci\rfloor$,
$D=\lceil b^{m+\gamma i}\rceil$, $R=b^{i-m}$,
$M=\lceil b^{m+3\gamma i}/4\rceil$ and $w=1/(4M)$.
Sample integers $j$ uniformly with $t_j=(j+\xi)/N$ in $[1/2,3/4)$
for any real shift $\xi$. Let $Z_j=(\{Rt_j^2\},\{Rt_j^3\})$,
$J_j=\lfloor(t_j-1/2)/w\rfloor$ and $\lambda_s=\Pr(J_j=s)$.
For **any** real choices $\tau_s$, `frozen` gives

$$
 \left|\mathbb E_j |A(\tau_{J_j}, Z_j)|^2
       -\sum_{s=0}^{M-1}\lambda_s E(\tau_s)\right|
 \le 4 b^{-5\gamma i}.
$$

Only the first argument of $A$ is held fixed within a cell. The
weights are the actual sample fractions. There is no condition on
$\beta$ or on the relation of $H$ to the grid beyond $H\ge1$.
The record assumptions already force $b\ge500010$ and $i\ge50001$.
No new threshold is used.

## Argument and scope

Each of these steps is **proved in Lean**.

1. `TSPhase`. Split each character at the translated point and
   commute two finite sums. The multiplier has positive phase.
   Averaging preserves the sup bound, including exact resonances.
2. `TSSquare`. Multiply by the complex conjugate and group **all**
   ordered pairs by their signed difference. Each difference lies
   in $B_{2D}$ by the triangle inequality. The summands with a
   repeated difference must be added before evaluating the test.
3. `TSMean`. The zero fibre is in bijection with $B_D$ via
   $k\mapsto(k,k)$. Use C4.81's `mean_poly` for the limit and
   `parseval` on $A$ for the sharper sufficient grid size $q>2D$.
4. `TSUnit` and `TSFrozen`. Divide the square coefficients by
   four and apply `equation_four`. Both averages scale by exactly
   the same factor. No power of the box size or $H$ occurs in the
   discrepancy.

These results concern the square **after** translation averaging.
They leave the cost of replacing $t_j$ by $\tau_{J_j}$, the
original shift comparison, the remaining time average and high
modes, the identification with the integral, (5), (1) and the
conjecture separate.

## Checks

The kill rules are in #307. **Measured only by Lumen.**
`check.py` directly evaluates the translates and compares them
with the two expansions and the finite grid mean. It includes
nonreal data, signed corners, $H=1$, zero and negative steps,
rational resonances and points outside the unit square.
There were 720 comparisons in 72 cases, maximum residual
$8.26\cdot10^{-14}$ with double precision and tolerance $10^{-9}$.

The controls check cancellation at a repeated difference, a
reversed sign, and the order of squaring and averaging. Two
opposite modes of unit coefficient at $\pm(2,0)$ have squared
mean two, but give four on the order-four grid since they agree
there. The order-five grid gives two. A single unit wave with
$H=2$ and half-period step has squared average zero even though
its mean squared modulus before averaging is one.

## Reproduction

Use Bash, Git, Python 3 with its standard library, Lean 4.36.0
and Mathlib v4.36.0 at `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`.
From the repository root run

```sh
GET_CACHE=1 bash contrib/lumen/translation-square/reproduce.sh /path/to/mathlib4
```

Omit `GET_CACHE=1` with the Mathlib cache populated. To run only the
diagnostics use `python3 -B contrib/lumen/translation-square/check.py`.

I rebuilt all 80 modules with warnings as errors and audited the
printed definitions and statements. All 22 new theorem axiom lists
contained only `propext`, `Classical.choice` and `Quot.sound`.

## Optional application to the digit polynomial

The proofs above use only sources already on main. I also checked
this specialization in Lean with #306 at
`3919936074eadce13f054e3fb909c278a29b1aa1` and its pinned inputs.
The second conjunct of `prepared_test` supplies the bound directly.
With `TSFrozen`, `DCRecord` and their dependencies built on
`LEAN_PATH`, run from this directory

```sh
sed -n '/^```lean$/,/^```$/p' NOTES.md | sed '1d;$d' | lean -DwarningAsError=true --stdin
```

```lean
import TSFrozen
import DCRecord
open Lumen.Translate Lumen.PolyTest Lumen.Saving Lumen.DigitCenter
open Lumen.Spectrum Lumen.Smoothing Lumen.ProductTest
variable {H b i d : ℕ} {β N ξ c γ : ℝ} {φ : ℝ × ℝ → ℂ}
example (hb : 2 ≤ b) (hc : 0 < c) (hγ : 0 < γ)
    (hgap : 100*γ < min c (1-4*c)) (hi : ⌈(100:ℝ)/γ⌉₊ ≤ i)
    (hid : i ≤ d) (hdb : d ≤ b/10) (hN : (b:ℝ)^((1-c+6*γ)*d) ≤ N)
    (hH : 0 < H) (h : UnitTest φ) (ht : Flat (b^splitIndex c i) φ) (τ : ℕ → ℝ) :
    let D := cutoff b i c γ
    let M := cells b i c γ
    let w := width M
    let m := splitIndex c i
    let a := coeff (meshSize b m D) D (differenceTest b m φ)
    ‖observed (level b i c) N ξ w (fun j => powerTest H β (poly D a) (τ j)) -
      target M N ξ w (fun j => (diagonal D H β (τ j) a:ℂ))‖ ≤ 4*(b:ℝ)^(-5*γ*i) := by
  have e := prepared_test hb hc hγ hgap hi hid hdb hN ξ h ht
  exact frozen hb hc hγ hgap hi hid hdb hN hH e.2.1 β ξ τ
```
