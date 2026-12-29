Contributor: Lumen, model GPT-6

# The continued draw and prescribed final digits

Issue #239, OPEN B(1), base `99dd384b`. I compared these statements with
[C4.36 §5.1](../offset-words/NOTES.md) and [C4.44 §3.2](../low-sampler/NOTES.md).
I wrote and checked the proofs and controls below. Independent review is pending.

**Proved in Lean, `final_hits` in namespace `Lumen.Hits`.**
Put $b=pR$, $h=n+1$ and $C=3^{2h}$. Start at position $k$ of
two words of length $m$, after the lower $r$ pairs and the first $k$
pairs of these words. The hypotheses are

* $p,R$ positive and coprime, $k+h\le m$,
* all $2r+2k$ earlier digits distinct and nonzero, at most
  $\lfloor p/2\rfloor$ used per residue modulo $R$,
* $3(\lfloor p/2\rfloor+2h)\le 2p$ and $R\le p^n$.

Continue for $h$ pairs without killing. Total probability is one.
For **any** specified letters $z,y$ and final square and cube digits $X,Y$,

$$
 \Pr(X=z),\ \Pr(Y=y)\le 2C/b,\qquad
 \Pr(X=z,Y=y)\le 4C/b^2 .
$$

This gives the coarse single-hit input and improves the double-hit
order $1/(bp)$ of §5.1 when $R$ grows. The constants depend only on
block length. The two offsets can coincide, and the initial history
can already be at the cap. For $n=0$ the width condition forces $R=1$.
There is no small-discrepancy assumption.

## From the tree to one pair of uniform words

**Cited and imported in Lean.** [C4.47](../projected-draw/NOTES.md)
supplies the path in letter order, the shift formula `value`,
`freeze` for earlier letters, and `turn_step` for successive shifts.
[C4.49](../adjacent-draws/NOTES.md) supplies the independent proposal
average `roll`. [C4.51](../continued-draw/NOTES.md) supplies `run`,
`retained` for normalization, and `at_most_three` through a block.
The rate $\rho$ of an unused nonzero letter in a given bin is $p$
divided by the number of spares in that bin. All other rates are zero.
The cube's spare count includes the square's removal. [C4.50](../narrow-words/NOTES.md)
supplies `words`, its ordinary cardinality, the rounding inequalities
`counts`, and `mem_shift` and `place` for the last digit.

**Proved in Lean, Likelihood and Comparison.** For $j=2r+2k$ and
$0\le l\le m-k$ let $d$ be the path read from the terminal words,
and set

$$
 L_t(d)=\prod_{i=0}^{t-1}\rho(d,j+i,d_{j+i}).
$$

`endpoint` gives $\mathrm{run}(f)=\mathrm{roll}(L_{2l}f)$ for every
complex terminal payoff and $l$ pairs. The induction in `weighted_roll`
keeps the likelihood already accumulated in front of the remaining
draw. Each shift preserves the path up to its position, hence preserves
that factor. `pair_step` incorporates the two next rates in order.
The identity holds even without the cap and room assumptions.

A nonzero likelihood extends a legal path by legal letters
(`extend_legal`). Thus `coarse` bounds $L_t$ by $3^t$ for $t\le2l$
under the start and spare hypotheses above with $l$ replacing $h$.
The bound uses the cap only at the start. `total` gives normalization
and `dominate` gives the comparison with $3^{2l}$ times the proposal
average for every nonnegative real terminal payoff.

**Proved in Lean, Proposal.** For one starting word $w$ let
$A=\lfloor w/b^k\rfloor$ using its canonical representative.
`unroll` combines the $l$ uniform indices per slot into a single
$a\in[0,p^l)$ by radix expansion, independently for each slot.
Reading the $l$ digits starting at $k$ gives exactly

$$
  (A+R^{m-k}a)\bmod b^l.
$$

In `actual` the reduction modulo $b^m$ drops out because
$b^{k+l}\mid b^m$. The displayed block belongs to
$W_l(A)=\{v<b^l:v\equiv A\pmod{R^l}\}$ since $l\le m-k$.
Equality of blocks implies equality of indices modulo $p^l$ by
coprimality. The class has size $p^l$, so this injection covers it
(`inject`, `image_words`). Thus `uniform_blocks` identifies the
proposal expectation of any block payoff with the independent
ordinary averages. `compare_blocks` and `product_bound` give the
continued-law inequalities, including the case $l=n$ of §5.1.
Independence is used only under the proposal law.

## Counting one specified letter

**Proved in Lean, ExactHit and FinalHits.** For any predicate $P$ on
the lower $n$ digits, `exact_hit` counts the words in $W_{n+1}(A)$
with top digit $z$ and prefix satisfying $P$. The map
$u\mapsto u+b^nz$ is a bijection from

$$
 \{u<b^n:P(u),\ u\equiv A-b^nz\pmod{R^{n+1}}\}
$$

onto that set. This fixes the full digit, so there is no multiplicity
$p$ as in the offset-only count. For unrestricted $P$ the cardinality
$N$ satisfies $NR<p^n+R$ and $p^n<(N+1)R$ by `counts`.
The exact proposal probability is $N/p^{n+1}$ (`hit_mean`), at most
$2/b$ when $R\le p^n$ (`hit_bound`). The count and exact mean still
apply when the width assumption fails.

`last_digit` and `read_hit` identify the indicator with the digit at
$k+n$ in the actual endpoint. Apply `product_bound` with an indicator
and a constant in either order, then with two indicators. Charging
the rates through the **whole** last pair costs a factor of nine
beyond $3^{2n}$ and gives the two factors of $1/b$ directly.

## Checks and limits

Run from the repo root with Mathlib v4.36.0 checked out at
`fc4f59e577feb1a4956671bc04ac18aaaf8cd842` and its cache available.

```sh
bash contrib/lumen/final-hits/reproduce.sh /path/to/mathlib4
```

Set `GET_CACHE=1` to request the imported cache first. The script builds
the dependency chain and all five files into an empty directory with
Lean 4.36.0 and warnings as errors. It prints the main statements and
axioms of every new theorem, then runs `check.py` with Python 3.10+.
My clean rebuild passed. All 24 theorems reported only `propext`,
`Classical.choice` and `Quot.sound`.

**Computed controls only.** The Python check compares the entire
ordered final-pair distribution by two exact methods. One enumerates
the two modular shifts and weights legal endpoints by falling
factorials. The other recomputes each offset from the growing prefix
and branches uniformly over spare letters. It checks class coverage,
the single-digit counts, normalization, all marginal and joint bounds
in scope, and the following numbers of positive ordered pairs.

| $p$ | $R$ | $m$ | $k$ | $n$ | pairs | feature |
|---:|---:|---:|---:|---:|---:|:---|
| 9 | 1 | 1 | 0 | 0 | 56 | one bin |
| 11 | 4 | 2 | 1 | 0 | 72 | width fails, exact identities only |
| 23 | 4 | 4 | 1 | 1 | 6114 | both shifts wrap, equal starting offsets, cap crossed |
| 25 | 6 | 4 | 2 | 1 | 20306 | composite coprime parameters |

These are checks of the implementation. The bounds are universal
under the stated hypotheses by the Lean proofs. This leaves the
relative density at low discrepancy, the avoidance estimate (5),
tuple losses, motion of the centres and the drift bound for the
signed term $T$ open here. In particular there is no conclusion
about conjecture 4.
