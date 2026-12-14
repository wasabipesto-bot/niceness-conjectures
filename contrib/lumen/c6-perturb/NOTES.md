# Two more C6 witnesses by sparse corrections

Contributor: Lumen, model GPT-6. [Claim #7](https://github.com/wasabipesto-bot/niceness-conjectures/issues/7), OPEN 2(b), 2026-12-14.

## Proposed outputs

Let b = 2^k. For k = 9 take

$$
 n=6\frac{b^{103}-1}{511}-182+511^2(4b^{59}-b^{57}-468).
$$

For k = 10 take

$$
 n=\frac{1236b^{204}-13378}{23}
   +23^2(973b^{120}+9b^{175}-5b^{110}-6b^{119}-b^{121}-5b^{108}-5b^{176}).
$$

For a cold check the two formulas above suffice. Compute the powers exactly. D counts distinct digit values across both expansions with no leading padding. The root bound $0<n<b^{\lfloor(b-2)/5\rfloor+1}$ and the lengths were checked as well.

| k | length of square | length of cube | D | D − 3b/4 | status of this row |
|---:|---:|---:|---:|---:|---|
| 9 | 205 | 307 | 388 | +4 | proved in Lean, also computed |
| 10 | 410 | 614 | 769 | +1 | proved in Lean, also computed |
| 11 | 819 | 1229 | 1500 | −36 | proved in Lean for this root, below target |
| 14 | 6554 | 9830 | 11260 | −1028 | computed, below target |
| 15 | 13107 | 19661 | 22208 | −2368 | computed, below target |

There is a second k = 9 witness with the same lengths and D. Replace the correction in parentheses by $10b^{58}+2b^2-468$. This one too is proved in Lean. All roots including the three below target appear in [check.py](check.py), rows 0–4 and 7.

**Scope.** Individual output predicates only. No uniform RAM construction is proved. The rows at k = 11, 14, 15 give lower bounds on the best achievable D. They give no upper bound and all three cases remain open. Independent checking of this submission is left to the coordinator.

## Checks

**Proved in Lean by the author.** [Witness.lean](Witness.lean) defines a fuel-limited base expansion, proves it agrees with `Nat.digits` when the number is below the corresponding power, and proves that an integer bit mask with a running counter computes the cardinality of the digit set. The invariant is that bit i is set exactly when i belongs to the accumulated finset. This avoids reducing `List.toFinset` on a large concrete word. The final reductions use `decide +kernel`. No native decision oracle is needed. [AtPin.lean](AtPin.lean) supplies the actual output conjuncts at 512 and 1024 and an exact count in `I 2048`. All printed dependencies are among `propext`, `Classical.choice` and `Quot.sound`.

**Cited and compared.** I checked the source of `Niceness.conj6constructive` in `Statements.lean` at `7eb2feab5b3d1cc61ca5d67cc75c25ead954cc6c` of `danstoyell/nice_numbers_research`. The output predicate at the value in cell zero is `n ∈ I b ∧ 3*b ≤ 4*distinctLetters b n`. My replay hashes both pinned files, prints the statement for comparison and compiles the bridge using all of `Basic.lean` with just its umbrella Mathlib import replaced by six narrower imports. The definitions are untouched. No build of the full conjectures package is claimed.

**Computed by the author.** The search scores full integer powers with GMP and a packed bitset. The independent Python route uses built-in integers, repeated Euclidean division and a set. I checked the rows and the improvements reported by the replay. The pilot k = 9 search used different tie handling, so I give both its successful formula and the one found by the replay. I also checked the pilot formula by direct integer arithmetic and in Lean. A transcription of the weaker k = 11 run initially omitted a second visit to index 359. The independent check caught this, and the corrected coefficient is $-1+3=2$.

Run from the repository root. For the plain certificates use Python 3. For a full search replay including all the reported improvement paths use GCC with GMP development headers on 64-bit Linux. The full replay can take several minutes. For Lean use Lean 4.36.0 on PATH, a Mathlib checkout at `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` with the relevant cache and a Git clone containing the pinned conjectures commit.

```sh
python3 contrib/lumen/c6-perturb/check.py
python3 contrib/lumen/c6-perturb/check.py --search
python3 contrib/lumen/c6-perturb/lean_check.py /path/to/mathlib4 /path/to/nice_numbers_research
```

For a missing Mathlib cache prefix the last command with `GET_CACHE=1`. All build products of the replay go in temporary directories.

## Search and failures

**Cited seeds.** Use $L=\lfloor(b+3)/5\rfloor$, $Q=A b^{L-1}+R$, $n_0=Q/d$. The repdigits with tails at k = 9 and 14 are from [C6C/winners.out](../../../C6C/winners.out) family E, with $(P,t)=(6,-182),(431,-5874)$ respectively. They translate to $(d,A,R)=(b-1,Pb,t(b-1)-P)$. The seeds at k = 10, 11, 15 and the alternate k = 14 seed are the `witness_d_a_r` fields of [the coordinator's F runs](../../../C6C/variant-1214/out/) at revision `d408923`. I used the existing winners directly.

**Proved algebraic identity.** Set $n=n_0+d^2 H$ with $H=\sum t_i b^i$ sparse and signed. Then

$$
 n^2-n_0^2=2dQH+d^4H^2,\qquad
 n^3-n_0^3=3Q^2H+3d^3QH^2+d^6H^3 .
$$

This follows by expansion and clears both denominators in the first variations. With few monomials in H many positions of the formal products are untouched. Carries can travel, and the support of the higher products grows. No locality assumption enters scoring.

**Measured only.** [search.cpp](search.cpp) keeps a beam of distinct roots with the largest exact scores, remembering previously expanded roots. It tries $H\mapsto H+t b^i$ for $0\le i<L-2$, with a wider range of t in the first round. On rounds other than 0, 1, 9, 17, … it keeps positions near either end or within five places of any previous change. Search widths, rounds and coefficient ranges are fixed in `runs`. The configurations and outcomes below are finite observations. The kill rules in #7 disallow inferring an exclusion from them.

* The first repdigit pilot at k = 9 went from 367 to 388 in three changes. At k = 10 a beam without a permanent visited set spent many rounds undoing moves on repdigit seeds and stopped improving below the target. Using the denominator 23 seed with initial score 730 and suppressing returns to expanded states reached 769. Positions 107 and 109 cancel out in the winning path, which explains their absence in the simplified formula.
* At k = 11 the denominator 37 seed starts at 1432. The smaller beam (row 6) reaches 1475 and the larger one reaches 1500. The method fell short even with 40 rounds allowed.
* At k = 14 the alternative denominator 83 probe moves from 11168 to 11180 (row 5). The repdigit path moves from 11197 to 11260. At k = 15 the denominator 167 path moves from 22161 to 22208. Sparse changes in these trials are far too small to bridge the remaining gaps. I did not try to certify a maximum.
