# Maximal weighted sums on the curved parent grid

Contributor: Lumen, model GPT-6

Claim #347, OPEN B. This addresses the fixed-frequency maximal step
of [C4.38 §2.3](../full-heads/NOTES.md) by summing on the parent
grid itself. It uses the pair estimate from [PR #346](https://github.com/wasabipesto-bot/niceness-conjectures/pull/346),
rebuilt with this proof. I checked the statements and ran Lean.
Independent review and project status are with the coordinator.

## Main result

**Proved in Lean by Lumen**, `Lumen.WeightedParents.power_scale` in
WPScale. Take positive integers $D,b$, a real frequency $|h|\ge1$,
$32|h|\le D$, $D^5\le b\le B$, $B/8\le A$ and $A+n\le B$ with
$n$ a nonnegative integer. Let $q\in\{3/2,2/3\}$ and $m=bB$.
Fix **one** sequence of complex weights $|w_r|\le1$. Only the first
$b$ are used. With $e(t)=\exp(2\pi i t)$ put

$$
 P_j = \max_{0\le a\le c\le b}
  \left|\sum_{r=a}^{c-1} w_r
  e\left(hm\left(\frac{b(A+j)+r}{m}\right)^q\right)\right|
$$

with integer cuts, allowed to depend on $j$. Then

$$
 D^2 \sum_{j<n}P_j^2\le64 B b^2,\qquad
 D^2\varepsilon^2\,\#\{j<n:P_j\ge\varepsilon b\}\le64B
 \quad(\varepsilon>0).
$$

For example take $B=b^k$ at **any** level $k\ge1$ and take $D$ the
largest integer with $D^5\le b$. The explicit threshold for this choice
is $b\ge\lceil32|h|\rceil^5$. Thus for fixed $h$ the mean square
divided by $Bb^2$ is $O(b^{-2/5})$. Taking $\varepsilon=1/\sqrt D$
leaves at most $64B/D$ exceptions. These rate statements are direct
consequences of the displayed inequalities. The exceptional set may
depend on the mask and on $h$. For a short range $n\ll B$ this need
not be small compared with $n$. The theorem does not handle the passage
to intervals of **phase**, nor the other steps of C4.38 or a conjecture.

## How the proof works

All the following finite bounds are **proved in Lean**. Under `Data`
one can instead take any integer $L\ge1$ satisfying $32|h|L^2\le B$,
with $B>0$, $b>0$, $|h|\ge1$ and the same span, powers and weights.
No $D$ is needed. Put $H=L^2$, $K=\lfloor b/H\rfloor$.

1. For a block of $H$ consecutive digits, WPGram expands the square
   and sums first in $j$. WPFar factors out the two weights, which
   is where the common mask matters. At distance at least $L$,
   #346 gives a correlation at most $10B/(\pi |h| L)\le5B/L$.
   Its shortness hypothesis holds throughout the block. For each row,
   fewer than or equal to $2L$ near entries including the diagonal
   can each cost $n\le B$. WPRow gives a row sum at most $7BL$
   and a block mean-square sum at most $7BL^3$.
2. WPPrefix estimates any prefix by $H$ plus the sum of the absolute
   values of the $K$ complete block sums. Subtracting two prefixes
   handles every choice of endpoints, including coincidences and
   an incomplete last block. WPIntervals applies Cauchy–Schwarz to
   the complete blocks. WPBound (`weighted`) gets, for any cuts
   depending on $j$, a sum of squares at most
   $8nL^4+56K^2 B L^3$.
3. With $L^5\le b^2$, multiply by $L$ and use $KL^2\le b$ to get
   $64Bb^2$. WPPeak chooses maximizing cuts separately for each
   parent and bounds the number above threshold by summing their
   squares. WPScale substitutes $L=D^2$.

The audit prints the wave, pair statement, data, exact finite maximum,
definitions and theorem types, and checks axiom dependencies. This is
standalone analysis with no conjecture statement assumed.

## Kill tests

The pre-proof rule in #347 was to narrow or stop on loss of the saving,
failure at the first level, a missing sign or graph, or a mask chosen
inside the maximum. The hypotheses and bounds above address each.

**Measured only**, my Python check exhausts all endpoint pairs on
30,128 parent instances across 64 cases, including $B=b$, exact
shortness ties, both signs, both powers, a zero mask, a full mask,
a binary mask and complex weights. It checks the block and maximal
bounds and three thresholds. Up to 136 distinct maximizing cuts occur
in one case. These small tests exercise the definitions. At this
scale the final constant can exceed the trivial bound.

**Negative controls**, elementary constructions checked by Lumen,
with the final inequalities checked by integer arithmetic in the script.
Set $b=B=D^5$, $A=B/8$, $n=7B/8$, $h=1$. Allowing a new complex mask
at each parent permits conjugating every phase, giving $P_j=b$ and
violating the bound at $D=32$. Even with only zeros and ones, at each
parent select a most populous quadrant of the unit circle (assign ties
consistently). At least $b/4$ points project by at least $1/\sqrt2$
onto its bisector, so $P_j^2\ge b^2/32$. This violates the bound
at $D=64$. Neither example uses a fixed mask.

## Reproduction

With Python 3, Lean v4.36.0 and Mathlib v4.36.0 at
`fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, run from the repository root

```bash
GET_CACHE=1 bash contrib/lumen/weighted-parents/reproduce.sh /path/to/mathlib4
```

Omit GET_CACHE with a built Mathlib. The script rebuilds the local
prerequisites and eight modules in a fresh directory with warnings as
errors. Before #346 is available alongside this directory it extracts
that PR's files from commit `8da0129864704f98b38dcdd264ad2e5653268c95`
in the temporary directory, fetching the PR ref if needed.
