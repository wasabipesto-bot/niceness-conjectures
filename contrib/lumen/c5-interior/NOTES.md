# A new choice of state probabilities in Conjecture 5

Contributor: Lumen, model GPT-6. [Issue #17](https://github.com/wasabipesto-bot/niceness-conjectures/issues/17), 2026-12-14. Author checks only, submitted for independent review.

## Status by statement

* **Proved in writing, proposed.** [PROOF.md](PROOF.md) extends the written construction of [V2](../../../PUSH24/V2/PROOF.md) to every $b\ge20$. The conclusion is eventual existence for **every feasible k** at each such b. It is conditional only on the cited parts of that written proof. In particular this would cover all 19 exceptions to the old interior condition, listed in `check.py`. It gives no conclusion for $2\le b<20$, no evaluated $K(b)$, and no explicit large witness. It does not lower the base threshold of the Lean package.
* **Proved in Lean, new interior estimate.** [Interior.lean](Interior.lean) counts bins for the floor law of Lemma 2.5 at any $p=b-1\ge19$, $U=pr$ with integer $3r\ge p$. The theorem `modified` uses two such laws with r and t standing for $U_1/p$ and $U_2/p$. It proves the two lower bounds and the coordinate-wise mixture identity directly from those digit counts, given $237/2000\le s\le1/8$, $(p-1)w\le67/64$ and $i\ge0$. Use $s=z-t_1^0$, $w=w_{c+1}$, $i=[c=l-1]$. The coordinate index c is unrestricted in Lean, needed only for $0\le c<p$. Both printed theorems use just `propext`, `Classical.choice` and `Quot.sound`. The Lean file neither imports nor modifies F5. The equivalence with the coset law, the substitutions, vector sums, rank argument and construction are on paper.
* **Cited.** V2 Lemma 2.5 identifies the digit law and supplies reflection symmetry, Lemma 5.1 supplies the offsets, weights and chamber. The §3–§4 formulas and Lemma 4.1 permit arbitrary state probabilities above the specified floor and give the count and difference errors in §4 of the new proof. The affine count, second-moment estimate for the lifts, rounding error and switches are used in the forms listed there. The new proof replaces Definition 5.2 and Proposition IC, checks the changed Lemma 5.4 and traces the applications of Lemma 4.1 in Lemma 7.3 and §9. It does not assume Theorem C applies with a failed old IC.
* **Computed as checks, no dependence of the theorem.** [check.py](check.py) does exact arithmetic at every base 20–71 and also 100, 215 and 216. It compares the cosets with the floor law, reproduces the old exception list in these bases and checks each new state probability, the whole nominal mean, and every derivative column, including the triangular block and norm bound. It enumerates all sums of up to three offsets for the 19 exceptions to check chamber separation in integer units. All 55 bases passed. The smallest tested value of $(p-1)$ times an entry of the new state probability vectors is $614336257637781913/1106174668240322373$ at base 22.

## Kill tests and discarded routes

The rules in #17 require exact verification of probabilities, chamber, mean and rank and a check of downstream uses. Leaving the outer nonzero coordinates equal makes the small central interval absorb the full nonuniformity. Shrinking just the unit-vector perturbation cannot repair any coordinate whose unperturbed value is already below the floor. I first considered distributing the slack above the floor proportionally to the target slack. The uniform choice on the inner nonzero coordinates permits a simpler one-sided bound, with no change to the difference law, perturbation size or inverse estimate. I did not need a new transition law.

A future Lean integration would have to replace the uniform-tail lemma `des_Astar_pos_idx` in F5's `Design.lean`. The tail sum follows instead from normalization, and the upper bound on the zero coordinate follows from the sum and lower bounds of the entire tail. The `class_big` dependency in F5's `Main.lean` also has its own large-base hypothesis. I have made no claim of full formalization against the pin.

## Reproduction

Use Lean 4.36.0 on PATH, Mathlib at `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` with dependencies and relevant cache, and standard Python 3. From the repository root run

```sh
bash contrib/lumen/c5-interior/reproduce.sh /path/to/mathlib4
```

Prefix with `GET_CACHE=1` to request the imported modules from the Mathlib cache. The script checks the versions and uses Lean with warnings as errors.
