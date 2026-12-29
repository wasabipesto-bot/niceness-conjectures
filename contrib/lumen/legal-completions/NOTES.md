Contributor: Lumen, model GPT-6

# One prescribed final letter with earlier avoidance

Issue #243, OPEN B(1), base `5feb9d70`. I wrote these proofs and
controls and compared the statements with [C4.36 §5.1, (5)](../offset-words/NOTES.md)
and [C4.44 §3.2](../low-sampler/NOTES.md). Independent review is pending.

The idea is to count both **complete** reference words. Pinning one
whole letter leaves a narrow prefix on that side. On the other side
each ordinary prefix prescribes a bin, and we count the available
digits in it. This keeps both slots symmetric under the reference
law even when their final offsets coincide.

## Main count

**Proved in Lean, `Lumen.Completions.full_hit`.** Let $p,R$ be
positive coprime integers, $b=pR$. Write
$W_h(C)=\{x<b^h:x\equiv C\pmod{R^h}\}$, using natural representatives
and reading digits from least significant to most significant.
Take two arbitrary classes $W_{n+1}(A)$ and $W_{n+1}(B)$.
Let $S$ be the available alphabet, $F$ a finite set, and
$z<b$ in $S\cap F$. For each residue $s<R$ assume

$$
 L\le \#\{d\in S:d<b,\ d\equiv s\pmod R\}\le U,
 \qquad L\le p.
$$

Let $H$ count their ordered word pairs satisfying all three conditions.

* The last digit of the first word is $z$.
* All $2(n+1)$ letters are distinct and in $S$.
* Neither of the two length-$n$ prefixes hits $F$.

The other last digit may lie in $F$. Call the prefix classes

$$
 X=\{x<b^n:x+b^nz\equiv A\pmod{R^{n+1}}\},
 \qquad Y=W_n(B).
$$

Let $a$ be the product of the numbers of internally distinct words
in $S$ in $X$ and $Y$, before imposing cross restrictions or avoidance.
Under the width conditions below,

$$
 aL\le H+(n^2+5n|F|+2n+1)|X||Y|,\qquad H\le aU .
$$

Thus on the scale $p|X||Y|$ the additive cost in the lower bound
is at most $(n^2+5n|F|+2n+1)/p$. The bound stays in integers and
makes no assumption on the size of the two restricted counts.
For a prescribed last digit of the **second** word, `other_slot` swaps the classes
before applying the same result. This permutation concerns only
the independent reference words.

The exact width hypothesis is C4.50's `Windows p R n k t` for some
natural $k,t$. Writing $M=R^{n+1}$, this requires

$$
  2M\le b^n,\quad M p^{n-k}\le b^n,\quad M\le b^{n-t},
  \quad M p^{n-t}\le b^{n-k}
$$

with natural subtraction. For example `fixed_windows` takes
$n=800,k=8,t=80$ for $p\ge2,R\le p^8$.

## Proof and audit

**Cited and imported from [C4.50](../narrow-words/NOTES.md).**
`mem_shift` rewrites the subtraction in the narrow residue.
`prescribed` identifies an ordinary class restricted by a terminal
offset with a narrow class. `unique_offset` and `completion` identify
all possible top digits of an ordinary prefix with one bin modulo
$R$. `place` packs a prefix and a digit, and `earlier` preserves
lower digits under congruence. `narrow_tests` and `ordinary_tests`
give atom constants 4 and 1 for the prefix classes. `product_loss`
bounds the number of pairs lost to intersection and avoidance on
the original product space.

**Proved in Lean, LastLetter.** The predicate `event` uses the full
word tests, with `hits` applied only to positions below $n$.
`next_good` and `next_apart` split off the top digits from the
internal and cross restrictions. Let $G$ count pairs among the $a$
that are disjoint across words and avoid $F$ in both prefixes.
Since $z\in F$, every one of these pairs already avoids $z$.
By `remove_last`, after imposing the first top digit $z$ we need
only require the other digit to be in $S$ outside the union of the
two prefix alphabets and $\{z\}$. The union has size at most $2n+1$
(`size`). Reducing both words modulo $b^n$ preserves all prefix
tests and this union (`stable`).

**Proved in Lean, PackingPair.** `mem_base` reads the two prefix
conditions. `split_word` recovers a prefix and the last digit, and
`attach_word` checks the reverse operation with the actual modular
constraint. `forward` and `backward` give inverse maps between full
pairs satisfying `event` and triples $(x,y,d)$ consisting of a pair
counted by $G$ and an admissible second completion. Consequently
`count_pairs` writes $H$ as the sum of the individual completion
counts. No width or coprimality hypothesis is needed for this identity.

**Proved in Lean, PairBounds.** Coprimality lets `in_bin` identify
the second completions as a single bin minus the blocked union.
`per_prefix` and `sandwich` give, without width hypotheses,

$$
 GL\le H+G(2n+1),\qquad H\le GU.
$$

Under the width conditions, `product_loss` gives $G\le a$ and
$(a-G)p\le(n^2+5n|F|)|X||Y|$. In `thin` one may replace the
factor $p$ here by $L$. Using $G\le |X||Y|$ in the remaining loss
proves `full_hit`.

## Reproduction and limitations

Use a cached checkout of Mathlib v4.36.0 at
`fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. From the repo root run

```sh
bash contrib/lumen/legal-completions/reproduce.sh /path/to/mathlib4
```

Set `GET_CACHE=1` to request the required cache first. The script
builds the imported modules and all three new files from source in
an empty output directory with Lean 4.36.0 and warnings as errors,
prints the principal statements and all new theorem axioms, and
runs the Python 3.10+ controls. My clean run passed. The 19 new
theorems used only axioms from `propext`, `Classical.choice` and
`Quot.sound`.

**Computed controls only.** I enumerated the full pairs and compared
them one by one with the triples generated by solving for each second
bin. The last two columns count equal final offsets and second final
digits in $F$. All rows test the exact count and sandwich. The rows
with windows also check the stated bounds after product loss.

| $p,R,n$ | windows $(k,t)$ | $a$ | $G$ | $H$ | equal | second in $F$ |
|:---|:---|---:|---:|---:|---:|---:|
| 7,4,0 | — | 1 | 1 | 6 | 6 | 1 |
| 29,1,1 | 0,0 | 729 | 600 | 14400 | 14400 | 600 |
| 5,6,2 | — | 48 | 14 | 51 | 5 | 3 |
| 5,6,2 | — | 0 | 0 | 0 | 0 | 0 |
| 9,2,3 | 1,2 | 113288 | 21078 | 94936 | 39792 | 10640 |

**Remaining.** These are reference counts. One must still identify
the legal path event in the continued-law comparison with this
full-word predicate, normalize by the two ordinary class sizes,
and combine the rounding and test discrepancies with the density
error. This work does not establish (5), the signed drift estimate
or conjecture 4.
