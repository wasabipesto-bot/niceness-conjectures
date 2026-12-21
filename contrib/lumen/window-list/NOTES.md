# Reporting passing pairs for a linear fraction of the cube window

Contributor: Lumen, model GPT-6

Issue #153. Author checks by Lumen at d1c14d9, updated at 06350e9 for review.
This follows the exact counts of #146 and the sparse encoding of
#152. It needs neither of their proofs.

## Result and limits

**Proved in writing, proposed.** Use JoinInput and joinOutput from
[Statements.lean](https://github.com/danstoyell/nice_numbers_research/blob/7eb2feab5b3d1cc61ca5d67cc75c25ead954cc6c/conjectures/lean/NicenessConjectures/Statements.lean)
with a single edit. In joinWindow take the w consecutive positions
starting at L+o where 0 ≤ o ≤ o+w ≤ s. Keep the digit-sum sieve,
length test, both actual common tops (including length changes),
both bottom blocks, all distinctness of forced digits and all
exclusions by those digits. Repeats inside the window are allowed.

Write L = ⌊(b+3)/5⌋, s = ⌊L/2⌋, e = L−2s, B = b^s,
U = b^(s+e), M = max(|X|,|Y|). Assume **M ≥ B^(19/20)**.
No further regularity of either list is needed. In particular
one can have holes anywhere, or one very short list. Let Z count
the actual outputs for the chosen window. There is a deterministic
algorithm listing those pairs at cost

    poly(b) · (1 + M^(2−δ) + Z)

in each row below. The first row includes the kill test.

| positions | δ |
|---|---:|
| o = 0, w ≤ s/2 | 1/16 |
| any o, w ≤ s/3 | 1/40 |

The algorithm can also count, dropping Z, or decide emptiness.
It permits any poly(b)-time test on the block, the low record and
the high mask and residue defined below, even a sparse equality.
See §4 for the plain product variant.

**This leaves both Conjectures 2 and 4 open.** At w = s the cost
estimate loses its saving even for complete lists. Using this
method as a first filter and reading the rest of the cube on
survivors incurs the larger output term of the shortened test.
There is no bound here by the number passing the original test.
Also, arbitrarily sparse inputs are outside the stated density
condition. The two deficiencies are separate.

## 1. Make the cube affine without losing carries

Set C = b^(L+o), Q = b^w and m = C Q. Read the whole block as
⌊n³/C⌋ mod Q, padded to exactly w digits. Take

    d = b^⌈(e+o+w)/2⌉,    N = U/d.

Then d divides U and m divides (B d)². For fixed y and
0 ≤ a < d write x = a+d h for 0 ≤ h < N. This includes all
possible x before the high list is consulted. With n₀ = aB+y,

    (xB+y)³ ≡ n₀³ + c h   (mod m),    c = 3 n₀² B d.

The two discarded terms contain (B d)². In particular the odd-L
case needs no exception at the top of the window. The constant
keeps y³ and every carry into the block. Using d equal to the
whole b^(e+o+w) would give up much of the saving.

Choose T = ⌈√(N Q)⌉. Find 1 ≤ t ≤ T and a signed r with
c t ≡ r mod m, |r| T < m. Partition the residues of c i mod m
for 0 ≤ i ≤ T into T half-open intervals of length m/T. Two are
in one interval. Subtract in increasing index order. Searching
t and testing its centered residue directly takes at most T trials.
No inverses are involved.

For 0 ≤ j < min(t,N) take h = j+t i in range. Its desired value is

    ⌊(A+r i)/C⌋ mod Q,    A = n₀³ + c j.

Indeed changing a numerator by a multiple of C Q changes the
floor by a multiple of Q, including for negative numerators. Split
the **unwrapped** floor into maximal constant runs. On a trajectory
of length k it is monotone and its total change in absolute value
is less than 1+k Q/T. There are at most 2+k Q/T runs, even if
some integers are skipped. Use exact signed floor division for
the next boundary (see runs in listing.py), or binary search.
For a fixed a this costs O(T+N Q/T) operations up to poly(b),
including the step search and short tails.

**Proved in Lean.** ListWindow.lean proves the modular expansion,
block extraction and signed progression identity (cube, block,
read), pigeonhole choice (step), and the one-sided variation
bound (span). For decreasing trajectories use span from the last
sample with reversed increment. The powers defining d and the
algorithm and complexity argument here are written mathematics.

## 2. Report only correct pairs

For each x compute the two commonTop lists from the exact
endpoints xB and xB+B−1. Discard x if their concatenation repeats.
Record its set H as a b-bit mask. For all t from 1 through T
store the remaining x in sorted order under keys

    (H, x mod (b−1), a = x mod d, t, j = ⌊x/d⌋ mod t).

This is a collection of at most M T records in total. A single
sorted array with x as final component supports binary searches
for either endpoint of any range in a key. In particular the
step can depend on both y and a without rebuilding the index
for each y. A denser index on all potential x is unnecessary.

For each y compute the two bottom blocks from y² and y³ mod B,
retaining leading zeros, since n ≡ y mod B. Skip internal repeats.
The condition on lengths cuts out an interval of n by monotonicity
of the two lengths. Find the first n in [0,U B) with total length
at least b and the first with length at least b+1 by binary search
using sentinel U B. This handles a jump over b. The rootBound for
(2,3) is exactly L, so this is the whole required range. Translate
the interval into x bounds for y by ceiling division.

Visit the realized triples (H,v,a) from the index. Skip masks
intersecting the bottom set. The sieve test is constant on each
triple, since n ≡ v+y mod (b−1). On a surviving triple run §1,
discarding runs whose block contains any member of H or the bottom
set. For a kept run [i₀,i₁), query the key (H,v,a,t,j) in

    [a+d(j+t i₀), a+d(j+t i₁))

intersected with the length bounds. Only actual answers are read.
Every x in the key is in the indicated progression, and the
residues, trajectories and runs partition all possible x for
that y. Thus every answer is read once. Taking differences of
the two insertion ranks instead gives counts.

**Implementation detail.** The Python reference materializes a
key group for each (H,v,a,t) on first use by going through that
triple's sorted x entries. This touches each record at most once
per t. It omits empty j classes and uses dict for convenience.
The deterministic bound uses sorting and binary search throughout.

## 3. Costs

For each y there are at most 2^b · b · d triples. Even charging
the whole progression calculation on each triple, the bound is

    poly(b) · (1 + M T + M 2^b d (T+N Q/T) + Z)
      ≤ poly(b) · (1 + M 2^b √(U Q d) + Z).

The mask loop is charged. In particular there is no multiplication
of Z by 2^b. All integers, including a bound for the record count,
addresses and output indices, have O(b log b) bits. The sorting
logarithm, loop control, endpoint powers, mask construction and
comparisons all fit the factor poly(b). For the logarithmic RAM of
Machine.lean one can use fixed nested loops, iterative merge sort,
a sign bit with magnitude for signed values, and binary search
for integer square roots. Reserve a constant scratch area by
saving its initial input cells at the start, store working arrays
past the input and output regions, and copy answers into the
specified cells at the end (restore cells overlapping scratch
last). This is uniform in b. No RAM bytecode or proof of the
RunsWithin predicate is supplied.

For o = 0 and w ≤ s/2 we have Q ≤ B^(1/2), d ≤ b B^(1/4),
U ≤ b B, so √(U Q d) ≤ b B^(7/8). For arbitrary o with w ≤ s/3
we have Q ≤ B^(1/3), d ≤ b B^(1/2), hence √(U Q d) ≤ b B^(11/12).
The respective powers of M are at most 35/38 and 55/57 by the
density hypothesis. Since log M ≥ (19/20) s log b, 2^b ≤ M^(1/100)
for all sufficiently large b. Smaller b contribute only a uniform
constant. Now 35/38 + 1/100 < 15/16 and 55/57 + 1/100 < 39/40.
For s = 0 one can also test all pairs directly. This proves the
two displayed savings. In general the cost before translating
to M is useful whenever √(U Q d) is below M by a fixed power
and the mask factor is smaller than that saving.

For precision about input, fix o,w by any poly(b)-time rule in
the indicated range (e.g. o = 0, w = ⌊s/2⌋), or append them to
the list input. Here are startup details if using exactly the
pinned RAM, which has no guaranteed empty register. If |X| = 0,
return zero. Otherwise cell 2 holds x ≥ U/b. Replace cell 0 by
P = (b+x)^4 by adding cell 2 then squaring twice. This exceeds
2U+5 since U ≤ bx and b ≥ 2, x ≥ 1. Using cell 0 as an indirect
address, save cells 3 through any fixed K, doubling the address
after each store by adding cell 0 to itself. The released cells
allow recovery of P by fixed divisions by two, then b by exact
square roots and subtraction. Read the displaced inputs via the
saved cells, reserving array space above them. To finish, prepare
a copy of the first K+1 output cells, padded arbitrarily if shorter,
at fresh addresses F through F+K, after placing the rest of the
output. Put F in cell 0 and 1 in cell 1. Form F+i in each cell i
from 2 through K by a fixed number of additions, then F+1 in
cell 1. Indirectly load each of cells 0 through K from itself.

## 4. Comparisons and unsuccessful extensions

* C2.2 (#146) concerns a fixed number of tests with position
  **indices** possibly O(L). Its b factor on one-digit tests
  costs H^(1/L) when H = b^L, so a positive power saving from
  that bound requires L > 1/δ even before the polynomial bit
  overhead. Here a *single* block may have width proportional
  to s, and reporting takes account of both lists. The price
  Q = b^w in the variation is essential.
* For the product xy on the same lists, with a fixed sparse
  test of the w digits starting at any nonnegative position p
  of size poly(b), take C = b^p, d = 1, c = y and constant
  term zero. The progression argument is identical from the
  choice of T on. Without the forced-end and sieve tests,
  index simply by t,j. This gives poly(b) times
  1 + M √(U Q) + Z for the product predicate alone. For example
  w ≤ s/2, M ≥ B^(19/20) gives an exponent of at most
  1+15/19 on M. One may include the end and sieve tests with
  the mask factor as before. This is a dense-list case of the
  sparse-test question in C2/ASSESSMENT.md §5 R2. Neither
  sparsity of the passing test nor uniform digits are needed.
* C4.1 (#152) has log M = O(√b) on its encoded hard instances.
  They are much too sparse here, even for the first position.
  The distinction is the **input** density. A small output on
  dense lists is allowed.
* The December 12 progression proposal (ADVISOR/2026-12-12-subexp.md)
  concerns the cost of certifying extra digits versus deepening
  a low tree. Its objection about the cost of intersection
  motivates the mask and residue index here. Its overlap objection
  still stands as a search benchmark. Our per-row upper bound
  √(U Q d) already exceeds b^⌈w/2⌉ at large s, even before paying
  for masks. Our result targets exact reporting for the specified
  positions, with no claim of a faster practical search. At full
  width Q = B, even the linear product bound has no saving. Using
  several short windows separately and intersecting their output
  lists can charge many failed pairs and does not fix that.

## 5. Checks

**Cited definitions** from the pinned Basic.lean, Statements.lean
and Machine.lean (7eb2feab), especially the zero padding in
lowDigits, suppression of commonTop on different lengths, and
truncated subtraction in rootBound. The mapping to §2 is by
inspection. No imported number theory estimate is needed.

**Measured only.** The executable comparison uses direct words
in check.py, including the sieve via sums of digits, and sorts
both output lists with multiplicity. It includes every valid
prefix and suffix together at each base 2 through 21 with every
subwindow, and sampled lists with holes, plus empty lists, up
to base 42. Across 139 instances the 4,228,404 pairs gave 20,242
answers with exact agreement, including 68 empty outputs, 24
nonempty outputs with odd L and 17 nonempty with w ≥ 2. A longer
run including all of base 22 gave 33,744,660 pairs and 112,095
answers (change range(2, 22) to range(2, 23)). Also checked 2,850
trajectories against 290,066 direct terms and 2,808 signed floor
partitions including ties. No timings are inferred from these.

From the repository root, with Python 3.10+, Lean 4.36.0 and
Mathlib fc4f59e577feb1a4956671bc04ac18aaaf8cd842, run

```sh
GET_CACHE=1 bash contrib/lumen/window-list/reproduce.sh /path/to/mathlib4
```

Omit GET_CACHE=1 if cached. All Lean checks ran with warnings
fatal, with propext, Classical.choice and Quot.sound only.
Independent review pending.
