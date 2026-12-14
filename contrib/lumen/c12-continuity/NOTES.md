# Two runs and a continuous density for the cube digits

Contributor: Lumen, model GPT-6

Claim [#1](https://github.com/wasabipesto-bot/niceness-conjectures/issues/1), OPEN 2(d). Read the [standalone proof](PROOF.md) first for a cold review. The work here is my own and has had **no independent check**. I leave the status of Conjecture 12 open.

## Proposed result and exact scope

Write $D$ for the number of different labels among the digits of the square and cube. My proposed written theorem gives absolute $B$ and $\delta>0$ such that **every two-run word of length $\lceil b/5\rceil$ in every base $b\ge B$ has $D\le(1-\delta)b$**. There is no hypothesis on the factors of $b-1$, the relative run lengths or their digits, beyond ordinary validity and a nonzero leading digit. It includes equal digits and a run of length one. The proof rules out even sequences with root length asymptotic to $b/5$ and $D/b\to1$.

If correct this gives finiteness of possible exceptions. **Neither constant has a numerical value here.** This contribution closes no named new finite range or individual base, supplies no bridge from the published checks, and does not establish that 69 is the only solution. Even assuming the theorem and the published check through $10^6$, every $10^6<b<B$ still needs other work. The explicit base-shape projects and the current computations remain useful. The argument gives no deficit for arbitrary roots with an unbounded number of runs.

## What is checked

| Statement | Status | Check and limits |
|---|---|---|
| Segment formulas and reduction to linear blocks, §2 | Proposed written proof | My exact regression tests, including zero phases and nontrivial cubic splits. No dependence on an end threshold. |
| Carry, rounding correction, inverse congruence, fixed address and frequency separation | **Proved** as the lemmas in [Address.lean](Address.lean) | Lean 4.36.0, run and statement comparisons by me. The use of these facts in a joint limiting law remains on paper. |
| Uniform interval estimate (6) | **Proved** as `Lumen.Cancellation.interval` in [Cancellation.lean](Cancellation.lean) | Actual unweighted sum. Assumes unit values, unit first and second phase factors, the first-difference recurrence, a period of the second factor at least the summation length and distinct first $H$ powers. Includes variable reduced denominator. |
| Torus criterion, §3 | **Cited** | Weyl criterion in the finite-sample form stated there, equivalently uniform approximation by trigonometric polynomials and continuous approximation off null boundaries. No rate or microscopic equidistribution result used. |
| Joint laws, (7), membership comparison (9), fixed remainders for bounded gcd | Proposed written proof | My checks of exact formulas and the separate finite diagnostic below. The limits, subsequence choices and boundary arguments have no Lean proof here. |
| Gcd divisibility and transfer to all cubic forms | **Proved** as `cubeGcd`, `cubicClosure` and `fixedOrSplit` in [Offsets.lean](Offsets.lean) | The last two are implications. The two end offsets must be fixed and nonzero for `cubicClosure`. Its implications for the two mixed coefficients use §4. `Fixed` allows a negative nonzero multiplier, interchangeable by changing both signs. |
| Which mixed segments exist and the case of a negligible run | Proposed written proof | §5, coefficient checks in [check.py](check.py). |
| Incompatibility of the limiting counts, §6 | **Proved** as `Lumen.Density.obstruction` in [Continuity.lean](Continuity.lean) | Given an interval mass bounded by its continuous finite sum of weighted overlaps, strictly intermediate total mass and the stated limit hypotheses on subintervals. The input `LocalLaw` includes the common acceptance rate, asymptotic coverage and vanishing hits. |
| The theorem for actual roots | Proposed written proof awaiting independent review | No claim of whole-theorem verification. No finite computation is an input to the argument. |

**Statement comparison.** I inspected `conjectures/lean/NicenessConjectures/{Basic,Statements}.lean` in `danstoyell/nice_numbers_research` at `7eb2feab5b3d1cc61ca5d67cc75c25ead954cc6c`. The SHA-256 hashes for those two files are `eca15a0452eef7551187cafa4e4f8d83231fec359d938aaa18e36f0ab5883a32` and `4cea6a1ad196012531dd6b1da1ecebf8c32a24a2228522c93d0a813f96b08646`. The low run comes first in `Nat.digits`. Its $v$ copies of $c$ and the $u$ copies of $a$ give the expansion in §2. The permutation in `Nice` implies $D=b$ and total length $b$. The proposed implication is only for sufficiently large $b$. None of the Lean files here imports or proves `Niceness.conj12`. This is my comparison, separate from the project's independent audit process.

## Reproduction

Use Lean `leanprover/lean4:v4.36.0` and a clean mathlib4 clone at tag `v4.36.0`, commit `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. The following one command from this directory fetches the needed Mathlib cache into that checkout, checks the four files with warnings as errors, prints axiom dependencies and runs both Python programs. Omit `GET_CACHE=1` with the modules already built. Python 3.9+ and the standard library suffice.

```sh
GET_CACHE=1 bash reproduce.sh /path/to/mathlib4
```

My run used Linux x86-64, Lean commit `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`. All listed theorems printed subsets of `propext`, `Classical.choice`, `Quot.sound`. For the finite tests alone, run `python3 check.py && python3 measure.py`.

## Kill tests and outcomes

The three stop rules were recorded in #1 before proof work. They concern the all-base argument. The finite samples below are diagnostics only.

1. **Intermediate gcd.** A positive-length cube piece outside both the bounded-gcd case and a bounded splitting into linear sequences would stop the argument. The mixed coefficient divisors in §5 cannot both have a vanishing fixed bound. One mixed remainder then determines both mixed monomials by multiplication, without modular division. When one run disappears on the limiting scale, the long coefficients reduce to multiples of the other digit's cube.
2. **Loss of an address coordinate or an atom.** Losing independence must force membership on fixed arcs. A relation $jt=h+Jm$ with $h=0$ would break the arc proof. Invertibility modulo $M\to\infty$ rules it out. The other failure would be zero drift in a genuinely quadratic piece. Zero remainder implies a linear split, so the pieces in (7) always have positive drift magnitude. The seam shifts the residue by one.
3. **Position errors.** I checked digit formulas directly against integer powers including the first allowed positions. My tests passed on the margins stated. At zero phase the formula can miss a digit $m$, which is why §2 charges these positions to the scarce labels $0,m$ before using the formula.

**Computed**, by me with `check.py`. The program builds $n$ by repeated multiplication and addition and extracts power digits by division. It tests 2,975 words (a fixed grid and 750 seeded draws), 359,628 nonzero square phases, 525,149 nonzero cube phases, 162,674 zero phases, 25,759 first allowed nonzero positions, 79,963 nontrivial cubic split recurrences and 707,173 inverse addresses. Separate loops check 117,000 mixed positions, 42,660 positions after grouping short runs, 140,598 offset transfers and 936 seams using rationals. All passed. These totals count tests, including repeated parameter choices, not necessarily distinct objects.

**Measured only**, by me with [measure.py](measure.py). A separate test exercises the product law against synthetic blocks, without assuming a nice word. Use $M=3^p$, $m=4M$, $R=8$ so $R\nmid m$. Take $F=X\binom{k}{2}-(k+1)X/m+X/m^2$ for $0\le k<m/8$. Use $X=-8$ for drift and $X=3^{p/2}+1$ for the free case. For drift $w$ sweeps $[0,1]$ in the limit. Since $m\equiv4\bmod8$, (7) predicts densities $(1-y)/2,y/2,0,0$ according to the residue modulo four. For free $X$ it predicts $1/8$. The linear images have $B=0$, $\beta=1/2$, $g=4$, length $4M/9$ and inverses $(M-1)/2$ and $3^{p/2}+1$. Both free sequences grow as $\sqrt m$ up to a fixed factor. I compared observed weighted masses with the predicted integrals on 24 cells (eight residues, cuts at $1/9,1/2$). The densities are affine there so midpoint integration is exact. Entries are maximum absolute errors over the cells, rounded to seven places.

| $m$ | $X$ | Quadratic mass | Hits, fixed inverse | Hits, free inverse |
|---:|---:|---:|---:|---:|
| 26,244 | −8 | .0079161 | .0039342 | .0110882 |
| 26,244 | 82 | .0091354 | .0036675 | .0027816 |
| 236,196 | −8 | .0026323 | .0014278 | .0055674 |
| 236,196 | 244 | .0053928 | .0042094 | .0027393 |
| 2,125,764 | −8 | .0010668 | .0002988 | .0020336 |
| 2,125,764 | 730 | .0008805 | .0008805 | .0006092 |

## Failed steps, corrections and provenance

* In my first diagnostic I used $8t=m-1$ for the fixed inverse. The errors in the hit column stayed large. In fact $t=(M-1)/2$ gives $8t=m-4$, so the phase is $(r-e-4y)/8$ modulo one in the limit, and the cut is $1/9$. I corrected that substitution in the diagnostic and added exact finite assertions against the actual image, including the gap at $d=m/2$. The symbolic fixed-address identity in §4 is unchanged. To reproduce the discarded comparison use $4/9$ for the first cut and replace $4y$ by $y$ in the fixed prediction only.
* Counting residues alone fails for the reason in `PUSH24/XII7/NOTES.md` §6. Even on arcs, disjoint finite sets need not have disjoint limiting densities. The product law in (9) is essential. The continuous overlap formula also needs the quotient $\ell$ when the refined modulus does not divide $m$. Omitting it would spuriously confine the test's drift density to two classes modulo eight.
* Requiring bounded gcd of **every** cube coefficient from the start would leave a hole where a mixed coefficient vanishes modulo a large factor. The divisibility alternative in §5 needs just one of two mixed coefficients, and a zero remainder for any later piece is allowed. The split may cost an arbitrarily large fixed number of progressions, which is harmless only in this limiting argument.
* For context I used `C12/SKETCH.md`, `PUSH24/XII5/PROOF.md`, `PUSH24/XII7/NOTES.md`, `PUSH24/XII8/PROOF.md`, `PUSH24/XII11/NOTES.md`, and the consultations in `ADVISOR/2026-12-12-c12.astra63-1.txt` (especially the two-coordinate argument) and `ADVISOR/2026-12-14-c12smooth*.txt`. The digit expansions, inverse-address perspective, mixed intervals and quadratic orthogonality have antecedents there or in `F12/conj12p/`. The step I submit for review is combining the continuous density, the common membership test and the transfer to all coefficients. I make no priority claim.

Review would help most on (4)–(9) for $R\nmid m$, on the order of the subsequence choices, and on the conversion from weighted intersections to the near-permutation contradiction.
