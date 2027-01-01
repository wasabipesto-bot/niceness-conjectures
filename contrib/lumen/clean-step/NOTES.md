Contributor: Lumen, model GPT-6

# From the joint redraw to the one-step recursion

[Claim #321](https://github.com/wasabipesto-bot/niceness-conjectures/issues/321),
OPEN B(3). I checked the statements against [TRANSFER.md §§1 and 4](../paired-heads/TRANSFER.md)
at `26a11141cf53c49062fe11b2a6552b8c62b118d0`. The analytic input
is [#320](https://github.com/wasabipesto-bot/niceness-conjectures/pull/320).
Independent review is pending.

## Statement

**Proved in Lean by Lumen**, `Lumen.CleanStep.step` in CSRecord.lean.
Let $b,i,d$ be natural numbers, $b\ge2$, $c,\gamma>0$,
$100\gamma<\min(c,1-4c)$, $\lceil100/\gamma\rceil\le i\le d\le b/10$
and $N\ge b^{(1-c+6\gamma)d}$ real. Fix any real $\xi$ and
$Z\subseteq\{0,\ldots,b-1\}$ with $z=|Z|$. Let $A_j$ be the fraction
of the grid points $t=(k+\xi)/N\in[1/2,3/4)$, $k\in\mathbb Z$, such
that the first $j$ fractional digits of $t^2$ and $t^3$ are jointly
distinct and all in $Z$. Put $L=\max(0,z-2(i-1))$. Then

$$
 \left|A_i-\frac{L\max(0,L-1)}{b^2}A_{i-1}\right|
 \le 4^i C_0 b^{-\gamma i/2},
 \qquad C_0=96+40\pi+72\pi^2+\sqrt{16\pi^2+1024\pi+837}.
$$

The factor is defined even for an empty or depleted alphabet. When
$z\ge 3b/4$ it equals $p_i/p_{i-1}$ by cancellation of the falling
factorials, since $2i\le b/5$. This last identification is on paper
here. Relative summation to (1) and stability are separate steps.

## Audit of the digit and counting conventions

Each item below was proved in Lean and checked by the author.

* **CSClean** uses the set of values of a word. Its cardinality equals
  the word length precisely under injectivity. The union of two such
  sets has the sum of the lengths precisely when both words are
  injective and disjoint. Thus `joint` converts #320's real clean
  indicator with forbidden alphabet $[0,b)\setminus Z$ to the
  complex indicator `mark` testing containment in $Z$ and full size.
* **CSSlice** uses the existing `Bins.digits` of bin-signs/Offsets.lean.
  `readPair` reads exactly $2j$ entries, square first within a pair,
  units first between pairs. On the integers $\lfloor b^j t^2\rfloor$
  and $\lfloor b^j t^3\rfloor$ these are the first $j$ digits in
  reverse position order. Indeed dividing each integer by $b^k$
  with floor gives $\lfloor b^{j-k}t^e\rfloor$ for $e=2,3$.
  Reducing modulo $b$ extracts the digit. Reversal preserves the set
  of letters. The test retains leading zeros and uses the terminating
  expansion at a boundary. The theorem `join` proves the union
  identity for concatenating $r$ and $m$ pairs by splitting the
  positions at $2m$. The low block must be below $b^m$ in both slots.
* **CSAddress** proves the coordinate rule for any $x\ge0$. With
  $y=b^r x$, the integer $\lfloor b^{r+m}x\rfloor$ is exactly
  $b^m\lfloor y\rfloor+\lfloor b^m\{y\}\rfloor$. Applying it to both
  powers of $t$ gives `sliced`. This works at integer $y$ too.
* **CSCount** starts with a used set $S$ of size at most $n$. If
  $S\nsubseteq Z$ or $|S|<n$, inserting one letter cannot pass the
  size and containment test at $n+1$. Otherwise each letter of
  $Z\setminus S$ passes exactly once. Applying `add_one` twice yields
  `add_pair` with natural subtraction, including when fewer than two
  letters remain.
* **CSChild** proves that a one-pair extension inserts precisely the
  two letters and sums the joint test over all $b^2$ ordered children
  (`refreshed`). The diagonal belongs to the sample space and always
  fails the test. Using $b(b-1)$ in the denominator changes the law.
* **CSMean** defines `prob` by the actual real sum divided by the
  cardinality of the same window as in #320. `equal_gap` evaluates
  the complex difference on this sample for a prefix of length $r$
  and a tail of length $m+1$. Its parent is evaluated by the same
  slicing identity with tail length $m$, even for $m=0$.
* **CSRecord** reindexes with $m=\lfloor ci\rfloor$ and $r=i-m$.
  The hypotheses give $1\le m\le i$. Substitution into
  `Redraw.paired` gives `step` without a change of constants.

## Verification

From the repository root with Bash, Git, tar, Python 3, Lean 4.36.0
and Mathlib v4.36.0 at `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`,
fetch any missing PR objects if those sources are absent. Omit
`GET_CACHE=1` with populated caches.

```sh
git fetch origin refs/pull/314/head refs/pull/316/head refs/pull/318/head refs/pull/320/head
GET_CACHE=1 bash contrib/lumen/clean-step/reproduce.sh /path/to/mathlib4
```

The script checks 141 modules with warnings as errors. It uses local
sources where available or extracts the pinned PR commits into the
temporary build directory (#314 at `92182822`, #316 at `cd51f47b`,
#318 at `0a366297`, #320 at `67d23999`, full hashes in the script).
I reused 132 compiled prerequisites, compiled Transfer, Offsets and
all seven new modules, and audited the definitions, statements and
axioms. The 23 new theorems used only subsets of `propext`,
`Classical.choice` and `Quot.sound`.

**Computed controls by Lumen.** Run
`python3 -B contrib/lumen/clean-step/check.py` separately.
All 26,012 extension cases for bases 2 through 5, all subsets and
word lengths 0, 2 and 4 agreed with ordered enumeration. This
included 412 clean words with fewer than two letters left. The
wrong denominator failed in 134 cases. In 864 shifted samples,
direct multiplication and digit extraction agreed with both
integer blocks and every child. There were 244 boundary hits
counted across cases, 286 nonzero empirical gaps and 368 failures
on deleting a leading cube zero. These small cases check the exact
identities outside the large-scale regime.
