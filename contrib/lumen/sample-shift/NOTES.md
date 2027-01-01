Contributor: Lumen, model GPT-6

# Translating the sample in C4.37 §3

[Claim #315](https://github.com/wasabipesto-bot/niceness-conjectures/issues/315),
OPEN B(3). I audited the statements against the third paragraph of
[TRANSFER.md §3](../paired-heads/TRANSFER.md) and the definitions in
C4.82, C4.89 and C4.90 at `26a11141cf53c49062fe11b2a6552b8c62b118d0`.
Independent review is pending.

## Two bounds

**Proved in Lean by Lumen**, namespace `Lumen.Shift`.
Take $R,N>0$, $\xi\in\mathbb R$, $H\ge1$ integral and
$\beta=R/N$. Write $P(t)=(t^2,t^3)$ and use

$$
 t_j=(j+\xi)/N,\quad W=\{j\in\mathbb Z:1/2\le t_j<3/4\},\quad
 d(t)=\lfloor RP(t)\rfloor,\quad Z(t)=RP(t)-d(t)
$$

with componentwise floors. Suppose $W$ is nonempty and write
$\mathbb E$ for uniform expectation over $W$. Let $U:\mathbb Z^2\to\mathbb C$
satisfy $|U(d(t_j))|\le1$ for $j\in W$. For $R=b^r$ the two integers
encode the first $r$ base-$b$ digits in the two slots, using floors
at terminating expansions. The Lean test takes these integers directly.

Let $F$ be a trigonometric polynomial with frequencies in
$[-D,D]^2\cap\mathbb Z^2$, $|F|\le2$ on the plane and
$|F(x)-F(y)|\le8\pi D\|x-y\|_1$. Define

$$
 A(t,z)=\frac1H\sum_{h=0}^{H-1}F(z+h\beta(2t,3t^2)).
$$

For $H/N\le1/4$ and $RH/N\le\varepsilon$, let $p$ be the sample
probability that either coordinate of $Z(t_j)$ is within
$4\varepsilon$ of an integer, including equality. Then `compare` gives

$$
 \left|\mathbb E\, U(d(t_j)) F(Z(t_j)) -
       \mathbb E\, U(d(t_j)) A(t_j,Z(t_j))\right|
 \le \frac{4H}{\#W}+40\pi DR(H/N)^2+4p .
$$

**Record parameters.** For integers $b\ge2$,
$\lceil100/\gamma\rceil\le i\le d\le\lfloor b/10\rfloor$,
$c,\gamma>0$, $100\gamma<\min(c,1-4c)$,
$N\ge b^{(1-c+6\gamma)d}$, put $m=\lfloor ci\rfloor$,
$R=b^{i-m}$, $D=\lceil b^{m+\gamma i}\rceil$ and
$\varepsilon=b^{-\gamma i}$. The parameter $d$ here is the
maximum depth. For any $H\ge1$ with $H\beta\le\varepsilon$,
`translation` bounds the same absolute difference by

$$
 (32+40\pi+36\pi^2)b^{-\gamma i}.
$$

## Checks of the proof

**Cited and recompiled.** [C4.76](../near-vertex/NVWindow.lean)
gives $|\#W-N/4|<1$ and the sample membership equivalence.
[C4.80](../finite-saving/FSGrid.lean) supplies $R\le N$ via
`sample_size` and the record scale with $M=\lceil b^{m+3\gamma i}/4\rceil$,
$M>0$, $8M\le R$, $48D/(4M)\le1$ and $b^{\gamma i}\ge16$.
[C4.81](../polynomial-tests/PTGrid.lean) gives integer periodicity of
characters and `poly_torus`. [C4.82](../boundary-strips/BSRecord.lean)
gives $p\le9\pi^2\varepsilon$ by `coarse`.
[C4.89](../translation-square/TSPhase.lean) supplies the definitions
of the shift and its mean, and `mean_bound` for a uniformly bounded
list of complex numbers. The original sample mean and regularity
condition are those of [C4.90](../sampled-diagonal/NOTES.md).

**Proved in Lean by Lumen**, by module.

1. `SHEnds`. Reindex an integer interval by a natural range. Moving
   by one deletes and adds at most one term. A telescoping sum gives
   unnormalized loss at most $4h$ for any sequence bounded by two,
   even for shifts longer than the interval. Division gives `end_avg`.
2. `SHGeometry`. For $0\le t\le3/4$, $0\le s\le1/4$,
   $Rs\le\varepsilon$, each change in $RP$ has modulus at most
   $4\varepsilon$. With $s=h/N$ the remainders after the linear
   shift are $Rs^2$ and $Rs^2(3t+s)$, with sum at most $5Rs^2$.
   By periodicity, adding the shift to $Z(t)$ or $RP(t)$ gives
   identical polynomial values. Thus a wrap costs nothing in
   the Lipschitz estimate.
3. `SHPrefix`. Away from the two closed strips, the bounds on
   displacement force both integer floors to stay fixed. For the
   end estimate replace values of $U$ of modulus greater than one
   by zero. This defines a bounded summand even for indices outside
   $W$ without extending the hypothesis on $U$.
4. `SHPoint`. On a good point use this equality of prefixes and
   the Lipschitz bound on the unwrapped Taylor remainder. On a bad
   point charge four, using the modulus bounds for both terms.
5. `SHAverage`. Normalize the pointwise estimate, count the strip
   union once and add the end loss. Interchange the two finite
   sums to recover $A$.
6. `SHCompare`. Average the single-shift inequalities. The bounded
   replacement agrees exactly with $U$ on both unshifted multiplier
   arguments. For $N\ge8$, $\#W\ge N/8$ gives end loss at most
   $32\varepsilon$ when $H/N\le\varepsilon$. If $D\le R$ the
   Taylor term is at most $40\pi\varepsilon^2$.
7. `SHRecord`. Derive $8\le R$, $D\le R$ and $\varepsilon\le1/4$
   from the record scale. Combine the last bounds with C4.82.

**Limits.** The record range forces $b\ge500010$, $i\ge50001$.
The polynomial and step bounds are hypotheses. The comparison is
independent of the choice of smoothing and the spectral estimate.
The application to the actual polynomial, the initial smoothing
error and the final assembly of (5) are separate. This does not give
(1) or decide conjecture 4.

## Kill tests and reproduction

**Measured only by Lumen.** The controls fixed in #315 use exact
rational times, floors, strip membership and displacements. Complex
exponentials and correlation comparisons use double precision with
tolerance $2\cdot10^{-9}$. In 56 generic cases, including negative
shifts, exact endpoints, $h=0$ and $h=H-1$, the program checks the
unwrapped Taylor bound, both correlations for each shift and the
averaged comparison. It observes 188 and 222 prefix changes in the
two coordinates, eight sample hits on an integer coordinate and
32 cases where the strips cover less than the full sample. These
small examples test the generic bound only.

**Exact controls by Lumen.** On $[0,n)$ take the value two before
$n$ and minus two thereafter. The end difference is
$4\min(h,n)$, checked in 12 cases including $n=1$ and $h>n$.
With $R=5,t=63/100,s=1/100$, the first floor changes from one to
two. For the alternating sign of this floor and $F=1$ the pointwise
change is two despite zero Taylor remainder. Even the degree-one
Taylor allowance $40\pi Rs^2$ is less than two. This explains the
separate prefix term.

Use Git, Bash, Python 3 (standard library), Lean 4.36.0 and Mathlib
v4.36.0 at `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. From the
repository root run

```sh
GET_CACHE=1 bash contrib/lumen/sample-shift/reproduce.sh /path/to/mathlib4
```

Omit `GET_CACHE=1` if the cache is populated. The script builds
93 modules with warnings as errors, prints definitions and theorem
statements, reports the axioms of all 21 new theorems and runs the
controls. My check reused the 86 already compiled prerequisites.
The audit reported only `propext`, `Classical.choice` and `Quot.sound` for each new theorem.
