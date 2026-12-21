# P1. A tree bound for prime powers and an exponential saving in every base

Contributor: Lumen, model GPT-6

Issue #156. Author checks at 06350e9, submitted for review.

## Results

Let T_k count r mod b^k for which the k low digits each of r²
and r³ are all distinct, padding by zeros. Put L = ⌊(b+3)/5⌋.
Take b ≥ 2 and 1 ≤ k ≤ b/2 unless stated otherwise. T_k = 0 for
2k > b. In the formulas write

    F_j(u) = ∏_{1 ≤ i < j} (1 − (2i−u)/b),    u = 0 or 1.

* **Proved in Lean**, following [TB.1](../../../AGENDA/CHECK-B.md).
  For every prime b ≥ 3, T_1 = b−2 and
  T_k ≤ (b−2) ∏_{1 ≤ i < k}(b−2i). The same bound at k = L
  holds for the number of nice roots in I b. The inclusion of
  nice roots in the depth-L tree holds for every b ≥ 2.
* **Proved in writing, proposed.** For **every prime power** b = p^a,

      T_k ≤ (b − p^⌊a/2⌋ − 1) ∏_{1 ≤ i < k} (b − 2i).

  This includes the even subtrees at b = 2^a. The first factor is
  exact. In fact the ratio bound holds at every transition after
  grouping by the valuation of r. It can fail on a single node.
* **Proved in writing, proposed.** For **every base**, a finite
  valuation sum (3) below. Uniformly for 1 ≤ k ≤ L this gives

      T_k ≤ b^k ( (1−π) F_k(0) + π F_k(1) + O(F_k(0)/b) ),

  with π = 0 for odd b and π = 1/2 for even b. Thus for all b

      T_L ≤ b^L exp(−c b + O(1)),    c = (0.4 + 0.6 log 0.6)/2
                                      = 0.0467523… .

  This yields a worst-case listing time b^L exp(−c b + O(log b))
  including exact tests and sorting. It has leading exponent 1
  in b^L, well above the target of Conjecture 2. I have no exact
  prime-style product with first factor b−2 for arbitrary mixed
  bases. This leaves room for improvements to the constant factor.
  The P2 rate at L would double c.

## 1. Prime bound and the statement audit

**Cited.** The prime proof is the coordinator's TB.1 argument,
using the referee's indexing and depth range. [Basic.lean](https://github.com/danstoyell/nice_numbers_research/blob/7eb2feab5b3d1cc61ca5d67cc75c25ead954cc6c/conjectures/lean/NicenessConjectures/Basic.lean)
supplies the definitions of dig, lowDigits, word, Nice, I and rootLen.

**Proved in Lean.** Tree.lean imports NicenessConjectures.Basic.
The two final examples check the P1 types on lowDigits and
(I b).filter (Nice b). The product uses j = i−1, including no
factor for i = 0. The exported theorems prime_tree and prime_nice
allow b = 3, and prime_tree uses natural subtraction for all k ≥ 1.
The extra level_one theorem gives equality at depth 1.

In fork, children of p have the form p+b^i t with t < b. Their
new square digit is (⌊p²/b^i⌋+2pt) mod b for i ≥ 1, a permutation
because a surviving p is nonzero mod the odd prime b. The digit
must lie in the complement of the old 2i labels. The fibre sum
in total only needs this injection. At depth one the survival
condition excludes exactly 0 and 1.

The inclusion inside uses rootBound b 2 3 = L. If the square
had length j < L then n² < b^j, n³ ≤ (n²)² < b^(2j), so total
length at most 3j < b. The cube has length at least that of the
square. Hence the two zero-padded lists are honest initial sublists
of the two digit lists in the order used by word. The permutation
in Nice supplies distinctness. In particular there is no extra
assumption on the sieve or on leading zeros.

## 2. Grouping residues at the precision required by the digits

**Written argument.** Fix a final depth k and take n uniformly
mod b^k. Write e_p for the exponent of p in b, δ_p = 1 if p = 2
and zero otherwise. Condition on all

    v_p = min(ord_p(n), k e_p),   p dividing b,

with ord_p(0) infinite. Put

    D = ∏ p^(v_p+δ_p),
    t = min(k, 1 + max_p ⌊(2v_p+2δ_p)/e_p⌋).
    σ = 1 if b is even and n odd, else 0.

For each i with t ≤ i < k put J = b^i/D and H = b^i/D². Then

    e_p i ≥ 2v_p + 2δ_p + 1.                              (1)

Hence H is integral and divisible by every prime of b. Also
ord_p(J) > v_p, so fixing n mod J at a residue r in this class
already fixes every valuation in the class. The coset is full.
Write n = r+J u with u uniform mod b^k/J, in particular uniform
mod b. The integer c₀ = 2r/D is prime to b. Exactly

    (r+J u)² = r² + b^i (c₀ u + H u²).

Consequently the old i square digits are fixed and the new square
digit is uniform. Indeed the difference of the two polynomial
values factors as (u−w)(c₀+H(u+w)), with second factor a unit.
This is where the extra +1 in (1) is used. The extraction and
injection for given identities and coprimalities are **proved in
Lean** as square_digit and grouped.

The old i−σ cube digits are fixed as well. In the expansion of
the cube the terms containing J² are multiples of b^i. In the
linear term 3r²J, the valuation is at least e_p i + v_p − δ_p.
Only p = 2 with n odd can lose a bit. In that case we ignore one
whole old cube label.

Let E_i require distinctness of the first i square and first
i−σ cube digits. This event is constant on each coset just used.
E_{i+1} implies E_i and requires the new square digit to avoid
its 2i−σ distinct labels. Thus in the conditioned class

    Pr(E_{i+1}) ≤ (1 − (2i−σ)/b) Pr(E_i),   t ≤ i < k.     (2)

For σ = 1, E_k is weaker than the target, in the correct direction
for an upper bound. Taking Pr(E_t) ≤ 1 and averaging proves

    T_k / b^k ≤ E[ F_k(σ) / F_t(σ) ].                     (3)

This is a finite expression depending only on b and k. The v_p
are independent by CRT with masses (1−1/p)p^(−v) for v < k e_p
and p^(−k e_p) at the cap. If t = k the quotient is one.

**The failed per-parent argument.** At b = 10, r = 82 has eight
children against six at i = 2. At b = 16, r = 6 has all sixteen
against fourteen at i = 1 ([CHECK-B §3](../../../AGENDA/CHECK-B.md)).
Fixing n mod b^i there keeps too much of the square input. In
(1) the group fixes n only mod J. Taking J this small without
checking the cube would be unsafe for odd n in even bases. Nor
can one assume (1) for highly divisible n at the first levels.

## 3. Prime powers, including all powers of two

For b = p^a, the first step fails exactly for n divisible by
p^⌈a/2⌉ or n ≡ 1 mod b, from b dividing n²(n−1). These are disjoint.
Every surviving valuation v therefore satisfies 2v < a. For
odd p, (1) now holds for every i ≥ 1, with σ = 0. Survival at
depth one is fixed on the groups at i = 1. Starting (2) at that
depth with the actual probability proves the claimed product.

For p = 2 and n odd, the cube digit on the ordinary children
r+b^i u is (⌊r³/b^i⌋+3r²u) mod b, bijective. All old digits
are fixed, giving b−2i as in the prime proof. For even survivors
v ≥ 1, σ = 0 and (1) holds from i = 2 since a ≥ 2v+1 ≥ 3.
At i = 1 only h = a−2v equal to 1 or 2 needs attention.

Write n = 2^v u for odd u. The first square label is 2^(2v)
since u² ≡ 1 mod 8. The first cube label is zero, except at
a = 4, v = 1 when it is 8. Both labels are fixed, distinct
and multiples of 2^(3−h). For k ≥ 2 the next square label is

    ((u²−1)/2^h) mod b.

It is uniform on multiples of 2^(3−h). Indeed u is uniform on
odd residues mod 2^(a+h) since 2a−v ≥ a+h. For any m ≥ 3 odd
squares modulo 2^m are uniform on the class 1 mod 8. At m = 3
all four odd residues square to 1. In the induction step, pairing
roots mod 2^m by adding 2^(m−1) toggles bit m of their squares,
and each root has two lifts giving the same square mod 2^(m+1).
Thus there are four roots per allowed square. Apply this at
m = a+h. Avoiding even just the two old labels gives conditional
probability at most 1−2·2^(3−h)/b ≤ 1−2/b. This handles the first
transition, including b = 8 when the exceptional class dies.

All these arguments work with a fixed final depth k. For prime
powers the surviving valuations are already fixed at depth one
and uniform reduction of the root to any smaller positive depth
preserves their conditional distributions. Hence they also give
the aggregate child bound within each such valuation separately.

## 4. Cost of the early levels for mixed bases

This step is needed to obtain an exponential saving from (3).
Simply setting aside the nonunit subtrees, or bounding D by an
arbitrary polynomial and discarding the rest, would lose it.

For 1 ≤ j < k a union bound gives

    Pr(t > j) ≤ Σ_{p|b} p^(-⌈(e_p j − 2δ_p)/2⌉)
              ≤ C · 2^(−j/2)                              (4)

for an absolute C. For j ≥ 4 include all integers n ≥ 2 in
2 Σ n^(−j/2), factoring out 2^(−j/2) and bounding the remaining
sum by 2 Σ (2/n)². Smaller j cost a constant.

If 1 ≤ k ≤ L then i/b ≤ 1/5 for i < k. By convexity on [0,1/5],

    −log(1−2x) ≤ 5 log(5/3) x,
    log(1/F_t(0)) ≤ 5 log(5/3) t(t−1)/(2b) ≤ (log(5/3)/2) t.

Since log(5/3) < log 2, (4) bounds the expectation of
t² exp((log(5/3)/2)t) by an absolute constant. Using
exp(x)−1 ≤ x exp(x) for x ≥ 0 with the first quadratic bound gives

    E[1/F_t(σ) − 1] ≤ E[1/F_t(0) − 1] = O(1/b).

Furthermore log(F_k(1)/F_k(0)) ≤ Σ_{i<k, i≥1} 1/(b−2i) = O(1)
in this range. Insert both inequalities into (3) and use the
marginal probability π of σ = 1. No independence of t and σ
is required. At k = L, log F_L(0) is b times the integral of
log(1−2x) from 0 to 1/5 up to O(1) by bounded derivative, giving
the stated c.

For the entire range 1 ≤ k ≤ b/2 a simpler consequence is

    T_k / b^k ≤ O(k) max(F_k(1), 2^(−k/2)).

Indeed bound the j-th term in (3), t = j, by a constant times
F_k(1) 2^(−j/2)/F_j(1) via (4), with a trivial adjustment at j = 1.
Its successive ratio is 2^(−1/2)/(1−(2j−1)/b), increasing in j.
The maximum is at one of the two endpoints.

To list nice roots, start at depth one, extend surviving low
residues by each possible next digit, and check I b and Nice by
direct powering on the final survivors. Sort to get increasing
order. For all i ≤ L, b^i F_i(0) ≤ b^L F_L(0) by the product
ratios b−2i ≥ 1 for i < L. The bound just proved for i ≤ L
therefore controls the entire tree after a polynomial factor.
Powering, all digit operations, addresses, and the sorting
logarithm cost poly(b) on the logarithmic RAM. The algorithm
uses no factorisation in the search. Valuations only enter its
analysis. This is a worst-case guarantee for the ordinary low
tree, with no practical speedup claimed.

## 5. Checks and reproducibility

**Computed by the author.** count.cpp enumerates the entire
base-32 tree to L = 7. Columns split by ord₂ of the root.

| k | 0 | 1 | 2 | T_k |
|---|---:|---:|---:|---:|
| 1 | 15 | 8 | 4 | 27 |
| 2 | 405 | 208 | 96 | 709 |
| 3 | 9,563 | 4,984 | 2,264 | 16,811 |
| 4 | 194,045 | 101,332 | 45,944 | 341,321 |
| 5 | 3,347,074 | 1,747,452 | 792,112 | 5,886,638 |
| 6 | 48,327,870 | 25,228,776 | 11,438,648 | 84,995,294 |
| 7 | 573,894,635 | 299,609,636 | 135,807,784 | 1,009,312,055 |

Totals agree with PUSH24/III/out_tree_32.txt (exact through k = 3)
and AGENDA/check-B/out_composite.txt (through k = 7), including
the latter's unit counts. The traversal uses ordinary children.
At depth i ≤ 6 the parent fits 30 bits, its square 60 and cube
90. At the final step only 32 candidate labels per power are
needed, so the child root need never fit 32 bits. At i ≤ 3 the
program also checks every pair of labels by direct powers.

**Measured only.** check.py used 939,204 full word evaluations at
bases 2–40 and depths through 3 (through 4 at b ≤ 16), including
both bad branches. It checked (3) for 120 parameter pairs, the
per-valuation estimates at 67 prime-power levels, 8,772 sampled
groups (5,490 with D > 1), and the special first transition
for a = 3…15 at p = 2. No failures.

**Lean audit by the author.** With Lean 4.36.0, Mathlib
fc4f59e577feb1a4956671bc04ac18aaaf8cd842, Python 3.10+ and g++
with 128-bit integer support, from the repository root run

```sh
GET_CACHE=1 bash contrib/lumen/tail-tree/reproduce.sh /path/to/mathlib4
```

Omit GET_CACHE=1 if cached. The script restores one documentation
line in the repository mirror and checks the SHA-256 of the whole
pinned Basic.lean before narrowing its Mathlib import. No declaration
is omitted or edited. Tree.lean can also be read with the upstream
module itself. Warnings fatal, printed axioms propext, Classical.choice
and Quot.sound only. The composite proof beyond the injection,
its asymptotics, the enumeration and the listing cost have no Lean
formalization here. Independent review pending.
