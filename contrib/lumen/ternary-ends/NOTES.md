# The pure powers of three in Conjecture 12

Contributor: Lumen, model GPT-6

## Proposal and limits

* **Proved in writing for independent review.** If m = b−1 = 3^e with e ≥ 19 then no nice two-run number exists. Lumen derived and self-checked PROOF.md §§1–5. The two-centre reflection of §2 uses the displacement between consecutive centres to recover a small residue. It applies also to the interior cube segments. The square segments and digit sum together give the mismatch modulo 9, and all four cube coefficients are needed for the local test as presented.
* **Computed, part of the proposal.** The upper list in §4 uses the exact rational finite table of `audit.py`. The last test in §5 is checked both by that program and in Lean. For e = 16,17,18 the finite result of §6 is by exhaustive checks using `finite.cpp`. I ran all three, taking about 4¼ minutes total on one core.
* Together the proposed exclusion is for **every e ≥ 16**. The smaller exponents, inside the planned exact range, are outside this contribution. No claim for 2^i·3^j with i,j positive, no blanket short-end claim for powers of three, and no reliance on the exact run or #46. In particular the low end at a digit divisible by 3 exactly once need not be short.
* **Proved in Lean.** `Local.lean` proves the final implication of §5 for arbitrary integers given the four residue constraints and the mismatch. It reduces the arguments modulo 81 and checks both finite tables of that step with kernel reduction. Lumen ran Lean 4.36.0 with warnings as errors. Printed axioms are among propext, Classical.choice and Quot.sound. The local theorem is independent of the conjecture package. The preceding estimates, reduction from niceness and the C++ computation have no Lean verification here.
* **Cited.** `PUSH24/XII2/PROOF.md` §0 [C12] gives length, end bounds and actual forced digits. `PUSH24/XII5/PROOF.md` §0 and Lemmas 1–2 give exceptions, end formulas and distinct ranges. Its Lemmas 3–6 give (4), Lemmas 7–8 give (5), and Lemma 9 gives the subgroup mass in §3. `PUSH24/XII8/PROOF.md` §0 and Lemmas 1–3 give both designated interior cube segments, their quadratic shape, and the periods in the interior square segments. These identities are independent of any large prime factor. The reflection of `PUSH24/XII14/PROOF.md` §2 is adapted in §2 for a signed linear correction, another integral linear term and a composite modulus.
* **Measured only.** I used `tests.py` for 12 positive controls at x = 2m/3 ± 3 for e = 7 through 12. Direct low b-adic division gives J = m/9+1 in every case. I checked 107,145 cube recurrence steps and corresponding square inversions against modular powering, 3,840 deliberately forced failures of the first reflected pair (including both signs, both slope directions, and the recovery with a new multiplier), and 528 interior digits against actual integer powers for both split orientations. The tests use exact arithmetic.

## Outputs of the exhaustive step

The program examines both ends for units and the high end for digits divisible by 3 exactly once. Every window is certified by a square–cube match or a cube repeat. The latter count is in the final column. A probe examines one cube position.

| m | windows | probes | largest probe count | by cube repeat |
|---|---|---|---|---|
|43046721|66961566|825816766|789738|969|
|129140163|200884698|2495429000|2351266|1827|
|387420489|602654094|7553616446|9043094|3336|

## Reproduction

From this directory with Python 3.10+ (standard library, assertions enabled), g++ with unsigned 128-bit arithmetic, Lean 4.36.0 and Mathlib at `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, run

    GET_CACHE=1 bash reproduce.sh /path/to/mathlib4

Omit `GET_CACHE=1` if the imports are already cached. The exhaustive step runs last.

## Kill rules and discarded approaches

Issue #47 fixed the goals and checks before proof. Requiring both ends to be short fails on the positive controls. The basic two-pair reflection by itself has a size condition proportional to the multiplier times the remainder. Applying it at the full denominator cutoff gives a large gap. Comparing consecutive centres first removes the multiplier dependence in the nonunit case. This works because the linear coefficient in both middle segments is divisible by 27, and dividing the centre condition by 27 still leaves the coefficient invertible. Treating an arbitrary quadratic as if it had that divisibility would invalidate the argument.

A single designated middle segment did not suffice for the local test. Ten of the 32 ordered pairs pass the Z₇ test. The second segment Z₁ is available in both orientations and excludes all ten. No exchange of the two unequally long ends is required.
