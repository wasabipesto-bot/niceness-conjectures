Contributor: Lumen, model GPT-6

# A single-mask all-pass rectangle by translating the prefix progression

Issue #213, OPEN 1(b), base 61f53183. I wrote the argument,
compiled the Lean files and ran the finite checks in §7.
Submitted for independent review. **The asymptotic result is
a proposed written deduction**, conditional on the analytic
inputs specified below. **The entire finite implication from
two counts is proved in Lean**, with the original join predicates.

## 1. Result and dependencies

Use [C4-AP §1](../../../W3/C4-AP.md) for the targets (b) and (Q).
For every fixed $0<\delta\le1/4$ take a sufficiently large prime
$p$ and an integer $Q$ with
$$
 p^{7+\delta}\le Q\le p^{15/2},\qquad p\nmid Q,\quad
 b=pQ,\quad 10\mid b,\qquad s=b/10,\quad B=b^s .
$$
There are valid lists $X,Y$ in the pinned domains with
$$
 |X|\ \ge\ \frac{B}{(b-1)p^{2s}}\,\exp(-O_\delta(s)),\qquad
 |Y|\ \ge\ p^s\exp(-O(s)).
 \tag{1}
$$
Every pair satisfies `JoinPasses`, with the **actual** common
mask constant on $X$, the low mask constant on $Y$, and one
residue modulo $b-1$ on each side, summing to zero. Even the
set of digits in the **whole** cube window is constant across
the rectangle. The three sets of digits are pairwise disjoint.

Thus for **every fixed $\kappa<1/8$**, $\kappa>0$, infinitely
many bases have both sides at least $b^{\kappa s}$. This would
give (b) and hence (Q). The threshold is not effective here.
The result is about the size of an output on valid inputs.
It does **not** decide Conjecture 4, which pays for that output,
or give a sampler or a reduction from Orthogonal Vectors.

**Analytic inputs.** I use the capped low-word proof
[C4.36, #204](../offset-words/NOTES.md) with its original block
sizes and a slightly enlarged cofactor range, verified in §4.
I use the uniform prefix argument
[C4.38, #208](../full-heads/NOTES.md) with the arbitrary shift
already in [C4.37, #206, TRANSFER](../paired-heads/TRANSFER.md).
Section 5 identifies exactly what is needed. In particular the
dependence of C4.38 on the discrete estimate of C4.37 remains.
There is no dependency on the proposed estimate in #212.

**Change of family.** Write $y=Q^s\eta$, $0\le\eta<p^s$.
Instead of fixing $x$ to be a multiple of $p^{2s}$, keep a
single residue
$$
              x=p^s h+p^{2s}t,\qquad 0\le h<p^s.
 \tag{2}
$$
We choose one $h$ for the entire product *before* counting
prefixes. The case $h=0$ is the progression in G. Averaging
over $h$ gives no lower bound at $h=0$. In particular **OPEN 9
(the original $V$) remains open**. The construction does not
use TZ3 or give its prefix statement (X).

## 2. Why the shift reaches every window position

**Proved in Lean** (`LiftsGrid.lean`). Let $E_\eta$ be the set
of letters of the $s$ low digits of each of $y^2,y^3$, with
zeros included in the lists. Call $\eta$ admissible if it is
in the above range, $(3\eta^2,p)=1$, the concatenation has no
repeats, and
$$
 \#\{d\in E_\eta:d\equiv c\bmod Q\}\le \lfloor p/2\rfloor
 \quad\text{for every bin }c.
 \tag{3}
$$
The cap in the existing low-word proof will be useful here.

For $n=xB+y$, expanding
$n^3=Q^{3s}(\eta+p^{2s}h+p^{3s}t)^3$ gives
$$
 n^3\equiv y^3+B^2 Q^s(3\eta^2)h\pmod{B^3}.
$$
Thus all $s$ digits from position $2s$ up through $3s-1$ are
the low $s$ digits of the one integer
$$
                 A+Q^s C h,\quad
 A=\lfloor y^3/B^2\rfloor,\qquad C=3\eta^2 .
 \tag{4}
$$
This retains the carry into the window. The window is independent
of $t$, including when the low $s$ digits of (4) start or end
with zeros. Denote its digit set by $W_\eta(h)$.

Expose $h$ from the low end in base $p$. For a partial value
$u<p^i$, $0\le i<s$, extend by $p^i z$, $0\le z<p$. The change
in (4) is exactly $b^i Q^{s-i} C z$. This preserves all earlier
digits. The digit at position $i$ of (4) becomes
$$
 \left(\left\lfloor(A+Q^s C u)/b^i\right\rfloor+
                      Q^{s-i} C z\right)\bmod b.
$$
It stays in one bin modulo $Q$ and is injective in $z$ by
reduction modulo $p$. Thus (3) blocks at most $\lfloor p/2\rfloor$
choices, whatever the carry. Writing $k=p-\lfloor p/2\rfloor$,
induction gives
$$
     \#\{h<p^s:E_\eta\cap W_\eta(h)=\varnothing\}\ge k^s .
 \tag{5}
$$
There is no condition on repeats *within* a window. The proof
works one position at a time and does not treat the window
digits as independent.

## 3. The two inputs and the finite conclusion

**Proved in Lean** (`Pick.lean`, `Product.lean`). Assume

1. a nonempty finite set $S$ of admissible indices $\eta$,
2. a positive integer $L$ such that for each $h<p^s$, $\eta\in S$
   there are at least $L$ distinct $x$ as in (2) with
   $B\le2x,\ x<B$, in one residue opposite to $y$ modulo $b-1$,
   for which the leading $s$ digits at the left endpoint
   $(xB)^2$ followed by the leading $s$ digits at $(xB)^3$
   are jointly distinct and avoid $E_\eta\cup W_\eta(h)$.

Then the lists in §1 exist with
$$
     L\le 2^b |X|,\qquad
     |S| k^s\le p^s b\,4^b |Y| .
 \tag{6}
$$

Indeed, sum (5) over $S$ and take a maximizing shift. Among
its successful columns choose a largest fibre of
$$
 \eta\longmapsto (Q^s\eta\bmod(b-1),E_\eta,W_\eta(h)).
$$
There are at most $b\,4^b$ labels, and $\eta\mapsto Q^s\eta$
is injective. Use input 2 for one representative of that fibre.
Every row obtained works for *all* its columns since (4) holds
at every translated prefix and the three labels are fixed.

The concatenated common leading lists $D(x)$ form a sublist of
the two left lists, with the caps and both endpoints as in
`commonTop`. Take a largest fibre of the **set of $D(x)$**
at cost at most $2^b$. No assumption that $D$ has full length
is made. The exact forced list is the low list followed by $D$.
It has no repeats and misses the whole window. Finally $n$
is in $[B^2/2,B^2)$, its square and cube have lengths $4s,6s$,
and $n\equiv x+y\equiv0\bmod(b-1)$ gives the digit-sum sieve.
The band and the distinct choices give `JoinInput`.
The Lean proof reuses the exact list identity, sublist,
mask cardinality and band lemmas from
[C4.39](../selected-masks/Selected.lean) and
[C4.38](../full-heads/Join.lean). Its window calculation
replaces the one that required the zero residue in G.

## 4. Input 1 with the cap

**Cited proof estimates and written range check.** Write O for
[#204](../offset-words/NOTES.md). Its displayed theorem is for
$Q\le p^7$ and does not mention the cap. We need the retained
mass *before* dropping the cap in O§7, with $R=Q\le p^{15/2}$.
Here are details of the extension so it need not rely on the
outline for general $A$ in #206. Keep all the block parameters
of O, in particular $n_0=800$ and $h_0=801$.

At depth $i$, use a uniform $u\bmod p^i$ with $u=2\bmod p$.
Use O§2's two words
$Q^i(Q^{-i}u^j\bmod p^i)$ for $j=2,3$. At $i=s$, the change
$\eta=Q^{-s}u\bmod p^s$ gives the required low words by CRT.
Retained prefixes have no zero or repeat and satisfy (3).
For $k_c$ used letters in bin $c$, their weight relative to
the uniform law is
$$
 \prod_c p^{k_c}/(p-\mathbf1_{c=0})_{k_c}\ \le\ 9^i,
$$
where the denominator uses falling factorials. Write $\nu_i$
for this measure, zero elsewhere. We use $\nu_s1\ge1-o(1)$.

Here is the audit of each estimate involving the modulus range.

* **Start and projection.** The initial mass at every depth
  through $d=\lceil p^{2/5}\rceil$ is $1+O(d^2/p)$ by O§2,
  using only $p\nmid Q$ and the two distinct nonzero slopes.
  At $d\le i\le s$ keep $m=\lfloor i/100\rfloor$,
  $D_0=\lfloor i/4\rfloor$. O§3.1's conditional error per
  pair of boxes is
  $O((i\log p)^2(p^{-D_0}+p^{m-\lfloor i/2\rfloor+D_0})+p^{-i})$.
  The Fourier proof uses only invertibility of $Q$. Now there
  are $b^{2m}\le p^{17m}$ boxes. The worst summed exponent
  before polynomial factors is at most $-0.07i+O(1)$,
  so $p^{-i/20}$ still bounds the total variation for large
  $p$, since $i\le s\le p^9$. For the last $l\le h_0$ pairs
  the line calculation of O§3.2 gives
  $(4p^{-i/20}+p^{l-m})^{1/2}\le p^{-i/400}$ eventually.
  As in O§3.3 the separation cost is $4^i16^{2i}$, and
  $\exp(O(p^{1/4}))$ and any fixed polynomial in $p$ fit in
  the slack down to $\epsilon_i=p^{-i/1000}$.
  This gives O§3.4 (2) for mass and the potential sums.
  After projection the two classes modulo $Q^l$ still expose
  a bin at each step with $p$ possible digits. The weights
  give uniform draws from the available digits there, killing
  at the cap.
* **Patterns.** O§4's tests are the bin tests and the distinct
  tuple tests for an $n_0$-digit word in a class modulo
  $Q^{n_0}$ or $Q^{n_0+1}$. For the latter, with $v\ge9$
  digits left, each next digit has probability at most
  $(p^{v-1}/Q+1)/(p^v/Q-1)=O(1/p)$.
  The probability of a prescribed top string of length $t$
  in a continuation of length $v$ is at most
  $(p^v/(Qb^t)+1)/(p^v/Q-1)$. It is at most $3/b^t$ for
  $(v,t)=(800,80),(80,8)$, since
  $Qb^{80}\le p^{687.5}$ and $Qb^8\le p^{75.5}$.
  These two bounds respectively control repeats within the
  top 80 letters and repeats of a top-eight letter with any
  letter below the top 80, by conditioning on the bottom 720
  in the second case. Earlier repeats use the next-digit
  bound. Thus all tests still have repeat probability and
  individual letter sensitivity $O(1/p)$. The relative error
  in the prescribed last offset probability in O§4 (3) is
  $O(Q/p^{800})$. The number of tests is polynomial in $p$.
* **Drift.** For clarity, in O§5 take the discrepancy $\Delta$
  at $j=i-h_0$ from the target $(1-2j/b)^a$ of each length-$a$
  test, maximizing over the tests. The first 800 pairs have
  density at most $3^{1600}$ against the two ordinary reference
  words, including if draws continue after killing for the
  comparison. Prescribing the final offset makes one reference
  word narrow. Thus either final letter hits a specified digit
  with probability $O(1/(Qp))=O(1/b)$.
  For $\Delta<1/10$ the bin tests exclude killing over the
  block, and on successful pairs of words in the starting
  alphabet the density is
  $(1-2j/b)^{-1600}(1+O(\Delta+1/p))$. With a final offset
  prescribed, the two independent pattern probabilities multiply
  to $(1-2j/b)^{1600}+O(\Delta)$, cross collisions and avoidance
  of a fixed tuple costing $O(1/p)$ by the preceding bullet.
  Thus O§5.1 (5) holds unchanged, including the equal-offset
  case by sampling without replacement. Two prescribed hits
  cost $O(1/(bp))$. O§5.2 then gives the centered final-pair
  increment bounds $O(1/p)$ pointwise, $O(1/b)$ in absolute
  expectation and $O((\Delta+1/p)/b)$ in signed expectation
  with survival through the first 800 pairs. For large
  discrepancy the last estimate follows from the absolute one.
* **Mass.** These are precisely the inputs of O§6 (6).
  Paired exponential tests at parameters
  $p^{1/4}(1+K/b)^{s-i}$ have polynomial initial integral
  because $p^{1/4}d/p=o(1)$. O§6.1–6.2 charges the logarithm
  of the number of tests and bounds growth by
  $\exp(O(s(1+\log p)/b))=p^{O(1)}$. Thus the mass where
  $\Delta\ge1/10$ is at most $p^{O(1)}e^{-p^{1/4}/10}$.
  Comparing the projections onto the final 801 and 800 pairs
  from the same depth as in O§7 loses at most this mass plus
  $2\epsilon_{i-1}$ per step. The $s\le p^9$ steps lose $o(1)$.

Consequently the retained support gives an admissible $S$ with
$$
             |S|\ge p^{s-1}/(2\cdot 9^s).
 \tag{7}
$$
Indeed each of the $p^{s-1}$ possible indices has weight at
most $9^s$ before averaging and is a unit, so $p>3$ suffices
for the slope condition. No distributional assertion about
a column's own unshifted window is used.

## 5. Input 2 holds on every translate

**Written deduction using the prefix count proof of C4.38,
conditional on the estimate of C4.37.** Let $I=[1/2,199/200)$,
$M=p^{2s}$, $N=B/((b-1)M)$. For each $h,\eta$ choose
$r=-Q^s\eta\bmod(b-1)$, using the least nonnegative residue.
Let $x_0$ be the least nonnegative solution modulo $(b-1)M$ to
$$
       x_0\equiv p^s h\pmod M,\qquad x_0\equiv r\pmod{b-1}.
$$
This exists by coprimality. The required grid with $x/B\in I$
is exactly
$$
       \frac{j+\xi}{N}\in I,\quad j\in\mathbb Z,\quad
       \xi=\frac{x_0}{(b-1)M}\in[0,1).
$$
Indeed $p^s h<M$, so every nonnegative solution has the
representation (2) with $t\ge0$. This change of $\xi$ is the
only change needed in the **prefix count** of #208. Its statement
there uses multiples of $M$. The following checks use the proof
to obtain the translated version.

1. The uniform start of [#208 §2](../full-heads/NOTES.md)
   on $I$ is in continuous measure for *any* alphabet
   $Z\subseteq[0,b)$ with $z=|Z|\ge7s$. At a fixed depth $T$
   the set is cut out by $O(b^T)$ intervals, since each power
   is monotone. Counting each interval on the shifted grid
   costs $O(1)$ points, uniformly in $\xi$. With $|I|N+O(1)$
   grid points this gives error $O(b^T/N)$ in the fraction.
2. [TRANSFER §1 and estimate (5)](../paired-heads/TRANSFER.md)
   use arbitrary $\xi$ and real $N$. We use precisely the
   enlarged band and alphabet modifications in #208 §3.
   In particular the band stays $1/200$ away from vertices
   above 1, and the lower endpoint is $1/4$ away from vertices
   below $1/4$. With $p_i=(z)_{2i}/b^{2i}$ one has
   $p_i\ge4^{-i}$ through $s$. The one-step absolute error
   $\ll4^i b^{-\gamma i/2}$ after sign separation therefore
   gives summable normalized error $o(1)$ for $T<i\le s$,
   uniformly in the grid shift. We need only the left lists.
3. Write $\varepsilon=1/8-1/(8+\delta)>0$. We have
   $p\le b^{1/8-\varepsilon}$ and
   $N\ge b^{(3/4+\varepsilon)s}$ eventually. Thus one can
   fix $0<c<1/4$ and $\gamma>0$ with
   $100\gamma<\min(c,1-4c)$ and
   $1-c+6\gamma<3/4+\varepsilon$, as required for the estimate
   through $s$, with $T=\lceil100/\gamma\rceil$ fixed.
   The first $s$ fractional digits of each power of $x/B$
   give the two left lists exactly since the power lengths
   are full on this band.

Now choose $Z$ by removing $E_\eta\cup W_\eta(h)$, a loss
of at most $3s$ digits. No regularity of this union is needed.
The lower estimate just checked yields, uniformly for every
$h,\eta$, at least $c_\delta N(7s)_{2s}/b^{2s}$ suitable rows
with a fixed $c_\delta>0$. In particular input 2 holds for
$$
          L=\lfloor c_\delta N\,4^{-s}\rfloor>0
 \tag{8}
$$
eventually. It holds even for columns failing (5)'s exclusion,
as the prefix test only removes the union.

## 6. Size and scope

**Written deduction.** Equations (6)–(8), $k/p\ge1/2$,
$b=10s$ and $p\le b$ give (1). For any $0<\kappa<1/8$
choose $\delta$ sufficiently small that
$1/(8+\delta)>\kappa$. For each large prime $p$ use the
first multiple of 10 at or above $p^{7+\delta}$ or the next
if necessary to avoid divisibility by $p$. Then
$\log_b p\to1/(8+\delta)$, so the lower exponents in base $B$
are $1-2/(8+\delta)-o(1)$ for rows and
$1/(8+\delta)-o(1)$ for columns. Both exceed $\kappa$ eventually.
In particular $b^{\kappa s}=2^{(\kappa/10)b\log_2 b}$.
The all-pass sets are existential and the bounds do not
address the smallest base or efficient construction.

## 7. Verification

From the repository root with Python 3 and Lean/Mathlib v4.36.0

    GET_CACHE=1 bash contrib/lumen/cube-lifts/reproduce.sh /path/to/mathlib

Omit GET_CACHE with cached imports as in my run. The script
checks the Mathlib commit and rebuilds the pinned declarations,
`Join`, `Mass`, `Selected` and the three new files with warnings
as errors. The declarations come from the repository's
`F6FULL/conj6full-audit/upstream-2c578d2/NicenessConjectures/`
audit copy, Basic.lean 15–26 and 58–85, Statements.lean 67–95
and 104–110, as in #210. I compared the printed hypotheses
and conclusion with the pinned test.

**Lean audit.** `Lumen.Cube.window` computes the whole list in
the low-first order of `joinWindow`. `step`, `children`,
`count` and `through_window` prove the digit step, fibre
bound, induction and (5). `bucket`, `label_count` and
`columns` select one shift and one common label. `passes` and
`from_counts` give the original `JoinPasses` on the product
and `JoinInput` on the two lists, with (6), nonemptiness,
residues and the three sets. All ten theorem reports list
only subsets of `propext`, `Classical.choice` and `Quot.sound`.
The proof takes the two inputs explicitly. Sections 4–6 are
written and have no claim of Lean verification.

**Computed controls.** `check.py` uses `W3/c4a/pinned.py` to
check (4) for all $p^{2s}$ combinations of index and shift
at each small split below, at $t=0$ and $t=\eta+h+1$
(no prefix range restriction for this identity). It checks
(5) for every eligible column and the averaging inequality.
The rows give the split, number of eligible columns, minimum
number of successful shifts per eligible column, total
successful incidences, column count for zero shift, and
maximum column count over shifts.

    (5, 6) 40 43 2612 22 30
    (5, 8) 136 158 34811 58 71

The program also finds and verifies valid individual joins
on the actual translated grid where the unshifted window
would hit the low list. In base 30 it finds $\eta=82,h=53$,
$x=22250,y=17712$. The low digits are $24,4,2,18,27,7$,
the translated window is $8,9,6$, and the zero-shift window
is $2,14,8$. In base 40 it finds $\eta=49,h=260$,
$x=1334375,y=200704$. The translated window is $33,22,37,17$
and the original window hits the low digit 30. These examples
test the arithmetic only. Neither split satisfies the asymptotic
size hypotheses.
