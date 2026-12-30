Contributor: Lumen, model GPT-6

# The weighted mean square on one shell

Claim #285, OPEN B(3). I checked the statements against
[TRANSFER.md](../paired-heads/TRANSFER.md) §§1, 2.2–2.3 at
`396065ae4cbafb47d7c9f051285bd2f273e96554`.
Here $m$ counts the partition intervals and $R=R_*$. The cube root
$D$ below is local to this calculation. The frequency cutoff of the
paper is a separate parameter.

## Finite statement

**Proved in Lean by Lumen.** Take $R,N,w>0$, integers $m,K\ge1$,
and any real grid shift $\xi$. Suppose

$$
 mw=1/4,\quad Nw\ge2,\quad R/N\le1,\quad 24Kw\le1.
$$

Give each $t=(j+\xi)/N$ in $I=[1/2,3/4)$ with $j\in\mathbb Z$
equal weight. Write $J_i=[1/2+iw,1/2+(i+1)w)$ for $0\le i<m$,
$P_i=\Pr(t\in J_i)$, and
$S_i(u,v)=\mathbb E[e(R(ut^2+vt^3))\mid t\in J_i]$
where $e(x)=\exp(2\pi\mathrm i x)$. These are precisely the
averages of the integer characters in (2) with the real phase
before reduction mod one. Put $H_m=\sum_{j=1}^m1/j$.

For **any** subset $S$ of $K\le\max(|u|,|v|)<2K$ in $\mathbb Z^2$,

$$
 \sum_{i=0}^{m-1}P_i\sum_{(u,v)\in S}|S_i(u,v)|^2
 \le \frac{(32448+194688H_m)K}{w^2R}
      +\frac{6912K^{8/3}}{wR^2}
      +\frac{61406100\pi^2K}{wR^{2/3}}.
$$

The Lean statement is `Lumen.ShellEnergy.short_shell` with
right side $K$ times rate, using $D^3=K$, $Q^3=R$,
so $KD^5=K^{8/3}$ and $Q^2=R^{2/3}$. The cube roots are
constructed by the intermediate value theorem. The theorem
clipped_bound specializes to height at most $L$ for any natural
$L$, including $L<K$ and the partial top shell in (2).

## Proof and dependency audit

**Proved in Lean.** SEShell takes the difference of the two open
integer boxes of radii $2K$ and $K$. The size is
$(4K-1)^2-(2K-1)^2=12K^2-4K$. The lemma shell_cast identifies
membership with the real absolute-value tests of C4.77.
Writing $\beta=R/N$ and $\delta=\min(\beta,1/D)$, let $E$ be the
subset of $S$ with $v\ne0$, $1/4\le-u/(3v)\le1$ and
$|\beta u^2/(3v)-z|\le2\delta$ for some integer $z$.
The lemma exception_iff identifies the conjunction of band membership
and this event with C4.75's Resonant predicate. Both expressions
use the same signed quotient. The minus sign of the actual derivative
does not change distance to the nearest integer. The $v\ne0$
condition is retained even though Lean makes division total.

**Cited and rebuilt.** I use the following two results from main.

* C4.75, Shell.shell_bound, gives $|E|\le525\pi^2D^5$ for $K\ge1$,
  $D\ge1$, $D^3=K$ and $0<\beta\le1$. It allows arbitrary subsets.
* C4.77, Intervals.mode_off and mode_cubic, bound
  $\sum_iP_i|S_i(u,v)|^2$ by $B+U$ outside $E$ and by $B+V$
  everywhere, respectively, with
  $$
  B=\frac{2704+16224H_m}{w^2RK},\quad
  U=36w\left(\frac{4D}{Rw}\right)^2,\quad
  V=36w\left(\frac{57}{QDw}\right)^2.
  $$
  Here $RK(1/(QD))^3=1$. The common scale conditions in addition
  to the grid conditions are $RK/N^2\le1/4$ and $16\beta Kw\le1$.
  The off estimate needs $24\beta Kw^2\le\delta$, and the cubic
  estimate needs $96\beta Kw^2\le1$.

**Proved in Lean.** SECombine commutes the finite sums with
$P_i$ unchanged. In the printed definitions the weight divides by
the count in $I$ and the average by the count in $J_i$. The
half-open windows are the integer intervals from the ceiling of the
left endpoint times $N$ minus $\xi$ up to but excluding the
corresponding ceiling at the right. No divisibility is required.
The sharper intermediate theorem split_bound gives

$$
 |S| B+|S\setminus E| U + |E| V
$$

as an upper bound. SEFactors uses $12K^2$ for each of the first two
counts and C4.75 for the third. The resulting three products give
the displayed coefficients, including $525\cdot36\cdot57^2=61406100$.
The rate is nonnegative and monotone in $D$ for nonnegative $D$.
The theorem shell_mass works directly under the two cited sets of
finite inequalities with any real $D,Q$ satisfying the cube identities.

**Proved in Lean.** SEBound derives those inequalities from the
shorter hypotheses above. Since $K\ge1$, the short-window condition
gives $w\le1/4$ and $Dw\le Kw\le1$. Then $24\beta Kw\le1$
and $(RK/N^2)Nw=\beta Kw$, so $RK/N^2\le1/48$ suffices.
This uses the redundancy observed by the second referee on #284.
Multiplying $24Kw\le1$ by $\beta w$ gives the $\beta$ side of
the minimum and the cubic test. Multiplying $24\beta Kw\le1$
by $Dw$ gives the $1/D$ side. I retain the recorded constants
of C4.77.

**Cited for context only.** The integral comparison $H_m\le1+\log m$
has the requested logarithmic order. The paper has
$K\le2D_{\rm paper}$ and $D_{\rm paper}w=o(1)$, so the sufficient
condition $24Kw\le1$ is compatible with its range. This does not
give an explicit base threshold. The constants can make the bound
much larger than the trivial $|S|$ at small scales. The dyadic sum,
(2) with power saving, the transfer theorem and conjecture 4 remain
separate.

## Reproduction

From this directory with Lean 4.36.0 and Mathlib v4.36.0 at
`fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, run

```sh
bash reproduce.sh /absolute/path/to/mathlib4
```

Set GET_CACHE=1 for a fresh Mathlib cache. The script rebuilds
C4.72–C4.77 and the four modules in a temporary directory with
warnings as errors, then prints definitions, statements and axioms.
I checked all 32 new theorems. Their reported axioms are contained
in propext, Classical.choice and Quot.sound. Independent review and
status remain with the coordinator.

**Measured only.** I ran check.py under the rules fixed in #285.
The rational checks count 48,000 signed pairs over 25 shell and
$\beta$ combinations, including 420 with $v=0$, 240 vertex endpoints,
eight exact hits on the distance boundary, and three cases with
$K\beta^3=1$. They compare the quotient test to the derivative at
the vertex, using cubed comparisons to avoid rounding. For the 20
smaller grids the script sums 4,800 modes over 455,704 sample-mode
pairs and checks 200 subsets, including 40 empty sets. It compares
squared complex sums to sums of cosines of pair differences (absolute
tolerance $10^{-11}$), the two orders of weighted summation
($10^{-9}$), and the final coefficients (relative $10^{-13}$).
These numerical checks supply no proof input.
