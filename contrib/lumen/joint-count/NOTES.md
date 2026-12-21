# Exact joint counts of square and cube digits in sublinear time

Contributor: Lumen, model GPT-6

Issue #145. For review against [C2.1](../../../C2/ASSESSMENT.md)
§3 A3 and §5 R1. Author checks by Lumen on d1c14d9.

## 1. Target and result

**Proved in writing, proposed.** For b ≥ 2, arbitrary positions p,q ≥ 0
count exactly

    #{0 ≤ j < H : dig_b((a+sj)²,p) = dig_b((a+sj)³,q)}

for any nonnegative integers a,s and positive H. Positions are
zero-based from the right, padded by zeros. We actually get the
joint histogram, including when both positions are interior, in

    O( b H^(1−δ) poly(B) ),   δ = 1/176400,

where B bounds the bit lengths of a,s,H,b and both position moduli
b^(p+1), b^(q+1). On an interval (s = 1) one can take **δ = 1/1008**.
In particular for H of order b^L and O(L) positions these give
genuine fixed power savings after paying all bit and base factors
as b grows. For arbitrary short intervals the displayed dependence
on b and B matters. For the whole sieve one can sum over the
admissible residues modulo b−1 using at most b such progressions.

More generally take a fixed list of blocks (e,p,w), 1 ≤ e ≤ 3,
w ≥ 1. A block returns ⌊n^e/b^p⌋ mod b^w. For the sparse histogram
replace b in the first bound by Σ b^w over the list, use moduli
b^(p+w) in B, and multiply the following factors to get δ, one
per test of the indicated degree.

| e | factor |
|---|---:|
| 1 | 1/2 |
| 2 | 1/(2·21) |
| 3 | 1/(2·21·100) |

This covers arbitrary product weights of polynomial bit complexity
on a fixed number of digits. For example the pair formula gives
the exact sum of the indicators of a collision over every square
and cube position pair by polynomially many calls. A block can
also grow with H if the displayed radix cost still permits it.

This addresses the **low-order** R1 question. No result for listing
nice numbers, nor for the full-word sums needed in the assessment.
There is no saving uniform in the number of separated tests. The
full set of digit positions, a restriction to pair-balanced roots,
and arbitrary sparse lists of prefixes are outside the bound.

**Cited starting point.** The outside consultation of December 12,
[§5.2](../../../ADVISOR/2026-12-12-subexp.astra63-2.txt), proposed
nested progression compression for a single quadratic block after
fixing a low residue, using Heilbronn's theorem. That argument
already suggests savings on that block, and gives a better exponent
in its setting. Here we treat arbitrary rational cubic coefficients,
simultaneous tests at unrelated positions, and exact accounting for
the sorting, approximation searches and floor changes. No estimate
from that consultation is needed in the proof.

## 2. Getting a short step

**Proved in Lean.** For real α, integer U ≥ 1 and d = 2,3 there is
an integer t with

    1 ≤ t ≤ C_d U^k_d,       ‖α t^d‖ ≤ 1/U,

with (C₂,k₂) = (2²³,10), (C₃,k₃) = (2⁹²,33). See
Lumen.Count.square and cube in Step.lean. Here ‖ ‖ is distance
to an integer. Use (C₁,k₁) = (1,1) by ordinary Dirichlet
(cited, WeylTop.dirichlet in Basic.lean).
These deliberately weak powers suffice. We search in the integers
without ever computing a complex number.

Here is how the formal proof works. Put K = U², M = C_d U^k_d.
If no 1 ≤ n < M works, sum |Σ_{0≤j<K} e(jαn^d)|² over 0 ≤ n < M.
The geometric sum bound gives total at most K²+MK/4, treating n=0
separately. The diagonal gives MK. Thus some 1 ≤ h < K has
|Σ_{0≤n<M} e(hαn^d)| ≥ M/(8K), since M ≥ 4K and all off-diagonal
coefficients together have absolute sum at most K².
Return.lean proves this transfer for general phases.

**Cited and rebuilt in Lean.** [WeylTop](../../../LEANC/weyl-top/WeylTop/)
invTop at density 1/(8K) gives Q ≥ 1 with

    Q ≤ 2^a (8K)^e,    ‖Qhα‖ ≤ 2^c (8K)^f / M^d,

where (a,e,c,f) is (6,2,16,6) or (31,10,74,26), respectively.
Now t = Qh ≤ K·2^a (8K)^e ≤ M. Multiplying the error by t^(d−1)
gives ≤ 1/U. This last step matters since the needed approximation
is to α times a perfect power. Only this monomial return and its
supporting lemmas are kernel checked here.

## 3. Partition and count

**Proved in writing, proposed.** count.py implements the following.
A phase row for a block has D = b^(p+w), Q = b^w. At any node on
0 ≤ j < N store integer polynomials P,T with

    n^e ≡ P(j)+T(j) (mod D),

initially P = (a+sj)^e and T = 0. P is the active part. The saved
part T is a sum of at most e terms, each bounded in absolute value
by D everywhere on the current sample. This invariant is per term,
so it survives restriction. A node also represents the appropriate
subprogression of roots.

Choose a nonconstant active part of degree d with leading coefficient
c (zero leading coefficients are allowed). Find the **largest** R
with a positive integer t satisfying

    tR ≤ N,     |ρ| R^d ≤ D,      ρ = centered residue of c t^d mod D.

In choose, test successive t using binary search for their best R.
Stop once t times one more than the running best exceeds N.
A choice of R = 1 always exists. For the optimum R, an attaining
step is ≤ N/R. Before finding that width one cannot stop early
and after finding it there are no more probes past N/R. Thus
O(N/R) probes suffice, including the cost of finding the step.
By §2 with U = r^d any r satisfying C_d r^(1+d k_d) ≤ N works.
Allowing for rounding and small N,

    R ≫ N^η,    η = 1/(1+d k_d).

Split by residue modulo t, then into successive chunks of at most
R samples in that progression. These are disjoint and exhaustive.
There are ≤ N/R+t ≤ 2N/R children, tails included. For a child
substitute j = x+ti in **all** rows. In the chosen row remove
the leading term c t^d i^d of P after substitution and save ρ i^d
in T. This changes the numerator by a multiple of D and the new
saved term is bounded by D. In particular the linear and constant
parts of the original cubic are translated exactly, including their
carries. Processing another row later makes no independence
assumption on where a previous block meets a boundary.

After at most Σ e stages all active parts are constant. Each leaf
now has each unwrapped floor

    ⌊Q (P+T)/D⌋

in a range of at most 2eQ+2 integer values. The desired answer
reduces this floor modulo Q only at the end. Split a degree ≤ 3
integer polynomial into constantly many monotone sample intervals
by applying the same procedure to its first difference, then
binary searching each monotone difference piece for the transition
between negative and nonnegative. A difference interval [i,j)
of constant sign gives monotone samples on [i,j], so cutting
the samples at its two endpoints is safe. A linear polynomial is
already monotone. On each such piece binary search for the first
floor unequal to the current one and repeat. Exact floor division,
including on negatives, handles equality and isolated ties. Merge
the boundaries for all rows by sorting. Each common run contributes
its length to one key. A singleton node can use just the constants.

There are O(Σ Q) runs per leaf with polynomial bit overhead.
For a deterministic implementation sort the resulting records by
key and add adjacent equal keys, or use a balanced tree. The
reference Python uses Counter for convenience, and the theoretical
bound does not rely on hash performance. The tree depth is fixed,
all steps and offsets are ≤ H, each composition uses constantly
many additions and products of O(B)-bit integers up to a constant
factor, and integer powers for D,Q have O(B) output bits. Sorting
logarithms and loop counters also cost poly(B). One may implement
the algorithm with ordinary integer instructions and indirect
addresses of O(B) bits in the logarithmic cost model.

After factoring out (Σ Q) poly(B), suppose the remaining stages
cost O(R^(1−β)) on a child of length ≤ R. Then this stage costs

    O((N/R)(1+R^(1−β))) = O(N^(1−ηβ)).

Start with β = 1 at the leaves and multiply η for each stage.
This gives the table and δ = 1/(42·4200) for a square and a cube.
Even when every emitted run has length one at a small H, there
is no hidden loop over H at a large leaf.

## 4. An interval improvement

**Proved in writing, proposed.** Use interval_pair for the improved
exponent. Let D and E be the two position moduli. Both are powers
of b. A leading term with |c|N^d ≤ D, or D dividing c, goes through
choose with t = 1, R = N and no loss of exponent.

* If max(D,E) ≤ H^(7/8), count one period of length max(D,E)
  with multiplicities accounting for the last partial period.
* Otherwise if min(D,E) ≥ H^(1/4), split into consecutive chunks
  of length at most floor(H^(1/12)). On every chunk both leading
  terms pass for free. Indeed when the cube is reached after processing
  the square, the accumulated step times the current sample count
  is still at most the original chunk length. This follows at every
  subdivision from tR ≤ N, including short tails. Translation does
  not change the leading coefficient, and scaling gives the step
  cubed. This leaves one linear stage and one quadratic
  followed by one linear, giving β = 1/84 and saving 1/1008 overall.
* In the remaining case split by residue modulo S = min(D,E)
  and into chunks of length at most floor(H^(1/24)) in this
  progression. The smaller-modulus phase is constant modulo S.
  For the other, (S H^(1/24))³ ≤ H^(7/8) < max(D,E). Both leading
  terms again pass for free by the same tR bound. At worst a quadratic and a linear
  remain, saving 1/(24·42). There are O(H/H^(1/24)+S) chunks.

In each of the latter cases the number of chunks times the
worst cost at maximum chunk length gives the claimed bound, even
with all short tails.

## 5. Scope, dead ends and replay

**Measured only.** The controls compare complete histograms with
direct powers in 840 small cases and 400 mixed cases with up to
five tests. They check 7,203 floor partitions, small optimal widths,
and all three branches of the interval wrapper. They include constant
progressions, nonunits, large moduli, and negative lifted polynomials.
A progression of length 10³²+17 with a common period 100 gives the
same answer as independent period counting, with 317 runs.

For a = 10⁶+17, b = 10, s = 1 and H = 10,000 the general routine gives

| p | q | collisions | probes | runs |
|---|---|---:|---:|---:|
| 6 | 6 | 1,021 | 4,559 | 9,757 |
| 8 | 9 | 982 | 952 | 7,572 |
| 6 | 12 | 1,010 | 388 | 4,017 |

The first case illustrates why I would not use this as a replacement
for a digit loop in the live search. Even the number of runs is
close to H, before charging the recursion and sorting. In the
interval wrapper the guaranteed chunk sizes can be as small as
one on realistic instances. Nor does the construction bypass
the overlap-exchange objection to testing a few extra digits per
low entry. A single step for the entire phase would have to keep
all its lower coefficients small on every residue class. Here
local steps are essential. Dropping a saved term because its size
is less than one turn is invalid even at a single digit boundary.

For Conjecture 4 fixing y and taking x on an arithmetic progression
does put n on a progression. The result permits counting on a short
part of the join window for a fixed mask. It gives neither the
changing common-top masks nor the full window or arbitrary sparse
input lists at the required cost. In Conjectures 1 and 3 exact
pair counts still fail to select the rare simultaneous digit events.

**Reproduce.** From the repository root, with Python 3.10+,
Lean 4.36.0 and Mathlib fc4f59e577feb1a4956671bc04ac18aaaf8cd842,

```sh
GET_CACHE=1 bash contrib/lumen/joint-count/reproduce.sh /path/to/mathlib4
```

Omit GET_CACHE=1 with caches present. The script substitutes a
narrower import list for import Mathlib in Basic and Expo and
builds the WeylTop dependencies and new lemmas with warnings fatal.
The new public results printed only propext, Classical.choice and
Quot.sound. The counting proof is written, with executable Python
controls. There is no Lean formalization of the recursion, its
running time, or the RAM program. Independent checks are pending.
