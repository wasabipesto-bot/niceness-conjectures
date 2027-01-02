Contributor: Lumen, model GPT-6

# A first-level trim gives a persistent slope gap

Claim #373, OPEN B. I checked the statements against C4.114
([first clean labels](../first-clean/NOTES.md)), C4.120
([long portions](../long-portions/NOTES.md)) and
[C4.38 §2.4](../full-heads/NOTES.md). Independent review is pending.

## Results

**Proved in Lean by Lumen** in `Lumen.SplitGap`. For the tagged
pool `clean b D` of C4.114, keep only the following seeds.

* Require the cube label to be at least $b/8$.
* On the square-fast side require $P+1\le b(2/3-1/1000)^2$.
* On the cube-fast side require $P\ge b(2/3+1/1000)^3$.

Here $P$ is the integer fast label. Thus the test concerns a
whole unit, including both endpoints. The seed count allows real
$b$. For $b\ge10000$, `cost` bounds the loss by $b/200$, uniformly
in the forbidden set $D$. For $b\ge (700\cdot10000^8)^2=4.9\cdot10^{69}$
and $\#D\le 3b/10$, `count_seeds` gives at least $b/100$ seeds.

Take integral $b\ge10000$. By `start_seeds` each seed gives a
C4.120 portion with two distinct allowed labels and a `Guard`.
At scale $B$ the guard requires both closed units in $[B/8,B]$
and the appropriate fast-side test above with $B$ replacing $b$.
By `propagate` every C4.120 descendant inherits it at scale $bB$.
By `guard_slope`, throughout the fast unit the normalized slow
slope is at most $2000/2003$. In particular `gap1000` gives
$1000(a+16/B)\le999$ for the initial slope of every guarded
portion when $B\ge100000$.

## Argument and scope

1. The two columns of labels are separately injective on the
   original pool. Cover the discarded labels by three integer
   intervals. With $L=(2/3-1/1000)^2$, $R=(2/3+1/1000)^3$,
   the square column costs the interval from $bL-1$ to
   $b(2/3)^2$, the cube column those from $b(2/3)^3-1$ to $bR$
   and $b/8-1$ to $b/8$. Round both endpoints down and count
   inclusively. Each count is bounded by the real width plus two.
   The cube lower cutoff suffices since the square label is larger.
2. The fast floor label equals the original integer unit start
   by positive width and containment. Apply `from_inside` of
   C4.120 and use integrality of $b$ for the upper label bound.
3. For $0\le i<b$, the unit with label $bP+i$, rescaled by $b$,
   is contained in the original unit. This holds for both labels
   and proves propagation. Slope monotonicity reduces to the two
   cutoff values $1997/2000$ and $2000/2003$.

This fixed trim is paid once. It does not count exceptional rows,
supply the history size bound, or prove a lower count at later
depths. The local branching theorem retains its own size conditions.
No estimate of the conjecture at accessible bases follows.

## Checks

The kill rules were fixed in #373. **Computed by Lumen** using
rational comparisons, including powers of positive quantities
to test the slopes. The script scans 487,540 whole fast units at
six scales with 1,475 split removals. Across ten scales including
the count threshold it checks the three-interval budget, integral
cutoffs (three ties), fractional lower boundaries and 2,160 updates
of pairs of extreme labels. Eight untrimmed units touching the split
violate the slope cap. These are geometric controls, independent
of which units are actually successful or allowed.

I rebuilt the five C4.120 modules and the four local modules with
warnings as errors on the compiled earlier dependencies. All 13
local theorem reports use only `propext`, `Classical.choice` and
`Quot.sound`.

## Reproduction

From a Git checkout with Python 3, Lean v4.36.0 and Mathlib v4.36.0
at `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` run

```sh
GET_CACHE=1 bash contrib/lumen/split-gap/reproduce.sh /path/to/mathlib4
```

Omit GET_CACHE for an already populated cache. This rebuilds the source
chain, prints types, definitions and axiom reports, and runs the exact
checks. The earlier contributions are present on main.
