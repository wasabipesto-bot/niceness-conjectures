# Experiment records

The laboratory record of each experiment behind this repository, newest first: what was asked, the
commands, the numbers, the verdict. These are entries of the research program's notebook, published as
written apart from mechanical edits; entries on other subjects are left out. Identifiers (for example
`C10D.1`) are the ones the other files cite. See the README for the vocabulary.

## SL.4 Single labels prescribed once: the count is within 7·b^(−δ/2) of the model for up to b^(1/3−δ) labels, and the averaged statement (TBA) holds with the constant 6 (ours; a written proof; refereed once, two defects in the size conditions found by the referee and repaired, the repaired places read again by the referee; not in Lean; problem P4) (2026-12-24 04:02–06:21 UTC, referee to 06:39 UTC with its confirmation of the repairs, a remark of §4.4 corrected by the director at 06:41 UTC; `W3/P4-TBA.md`, `W3/pa/`, `W3/REFEREE-P4-TBA.md` (its final table, section "Confirmation of the repairs", is the authority), `W3/pa-ref/`)

- **Corollary U4** (proved as stated): for every δ ∈ (0, 1/3) there is an effective b₅(δ) such that for every b ≥ b₅(δ) with b mod 5 ≠ 1
  (composite b: also 6^ω(b) ≤ b^(δ/2), 14·3^ω(b) ≤ b^δ, as in Corollary B1) and every J with |J| ≤ b^(1/3−δ):
  |#E(J, 1_J)/(#I_b·P_b(1_J)) − 1| ≤ 7b^(−δ/2). The upper bound is new (Theorem U4); the lower bound is the record's Corollary B1 (SL.1).
- **Theorem U4** (proved as stated, under (S₄) (i)–(viii); (viii), μ* ≥ ε/3, is the repair of defect 1). **Theorem TBA** (proved as
  stated, for b ≥ b₆(δ)), and **"(TBA) of P4T §5.1 holds with C_A = 6", for b ≥ b_A(δ)** (proved as stated). **Proposition 5.1**: its
  first display under (S₄) (i)–(viii) and "≤ 3b^(−δ/2)·P_b(1_J) for b ≥ b₅(δ)" proved as stated; the weighted form after it is [J],
  not proved and not used. Also proved as stated: Lemma AC with Remark (M), Lemma AC′, the marks (ψ1)–(ψ4), Proposition X′ (on line
  E's Proposition X), Lemma ME with its Claim, Lemma EN, Lemma TOP-k′, Lemma TOP-low, Lemma PL with its addendum.
- **The two defects** (found by the referee, repaired, the repairs confirmed): (1) (S₄) did not give μ* > 0: the referee's
  counterexample to Theorem U4 as first written (b = 2^(10^14 + 1), δ = 2.46·10⁻¹³, an integer q near b^(1/3−δ): (S₄)(i)–(vii) true,
  μ* = −2.4931·10⁻⁵); it lies below b₅(δ), so Corollary U4 was not touched. (2) (S₅) was false for small q (its clause ρ₂′ ≤ ρ₂ fails
  for q = 1..6 to 1..39 at δ = 0.3 to 0.05) and was not what the proof of Theorem TBA uses; replaced by its two uses and by the two
  conditions (B1), (B2) of b₆(δ).
- **What it rests on** (the referee): the record's lemmas taken with their referees' verdicts: line E's Lemmas B, F, Proposition X (its
  proof read, not re-derived), Lemma 1.1 and D3, D4 (`PUSH24/E/PROOF.md`, `LEAN610/BLUEPRINT-6.md`; `PUSH24/E/CHECK.md`: correct, with
  its remark G1); Lemma W, Lemma G, Lemma LOW, Lemma TOP and Corollary B1 (`W2/P4-SINGLE-LABELS.md`, refereed); Lemma TOP-k
  (`W2/P4T2-BAND-JOINT.md`, refereed); (TBA) and Theorem S (`W2/P4T-TOP-BAND.md`, refereed); two Lean statements, `invTop` and
  `linear_sum_bound` (`LEANC/weyl-top/`, audited), whose source the referee read. "No open hypothesis"; "Nothing is used more strongly
  than it is stated and refereed."
- **The computations** [computed, the referee's `W3/pa-ref/`]: exact chains of the exponents and constants (Lemma AC from the Lean
  exponents, the sizes of §4.4 and §5.3; "all equal to the text"); toy-size tests of two mechanisms (Lemma AC at toy size; the
  mechanism of Lemma ME at b = 6), which support only the shape: the lemmas are empty below X = 2^226 and b = 2^100. No numerical test
  of Theorem U4 or Theorem TBA. The author's table of §3.5 is recorded as a table only.
- **The thresholds** are effective, not numbers. The referee's computed sizes: (S₄) holds on a grid of q from log₂ b = 24.07/δ on
  (δ ≤ 0.2); the conditions of §5.3 and b_A from log₂ b = 1090, 2110, 7657, 30813 at δ = 0.3, 0.2, 0.1, 0.05. In the corrected form,
  b₅(δ) = exp(O(δ⁻¹ ln(1/δ) + (1 − 3δ)⁻¹)) (a remark, not a numbered statement).
- **Not covered by the referee:** the weighted form after Proposition 5.1; the Lean build (not re-run; its audit relied on); the
  thresholds b₅, b₆ beyond grids of q and a few δ; any numerical test of Theorem U4 or Theorem TBA themselves.
- **Open after this** (the author's §6): the same two-sided count for b^(1/3−δ) < |J| ≤ b^(1/2−δ) (the author's (N), the narrowest
  open statement; the exponent 1/3 comes from three losses of the method, each with a named repair, none done); multiplicities ≥ 2
  ((BM)). The outside Lean proof of conjecture 1 neither contains nor implies (TBA) (the author's §9).
- **Conjectures 1, 2, 4:** no claim about the existence of nice numbers; conjecture 4 stays open.

## TB.12 The product bound of Conjecture T for b = 2q at every depth for every prime 5 ≤ q ≤ 61, hence, with TB.11, for EVERY prime q ≥ 5 (ours; a written proof plus exact integers per prime; refereed once, the integers recounted by the referee's own program; not in Lean) (2026-12-24 05:35–06:13 UTC, referee 06:15–06:43 UTC; `W3/P1T-SMALL-PRIMES.md`, `W3/pt2/`, `W3/REFEREE-P1T-SMALL-PRIMES.md`, `W3/pt2-ref/`)

- **Theorem 3** (the referee: "proved, resting on Proposition H [P] and the 5 + 3 integers per prime [C] counted by three programs"):
  T_k(2q) ≤ T_1(2q)·∏_(1≤i<k)(2q − 2i) for every prime 5 ≤ q ≤ 61 and every 1 ≤ k ≤ q (for k > q both sides vanish). **Corollary 4**
  (follows from Theorem 3 and TB.11's Theorem 1): the product bound for b = 2q at every depth for every prime q ≥ 5; at q = 47, 53, 59,
  61 both proofs apply.
- **The verdicts:** Lemma D (a), (b) (including the node-dependent mixed pattern) and Proposition H: proved as stated, no error and no
  gap; the §2.3 table (144 integers, 16 primes) confirmed exactly by the referee's own program; B°_k ≤ T_1·P_k for 5 ≤ k ≤ q
  confirmed exactly at all 16 primes. Largest ratio B°_k/(T_1P_k) at the nine primes 13 to 43 (rounded up): 0.9198, 0.8815, 0.8711,
  0.8721, 0.8923, 0.8937, 0.9081, 0.9183, 0.9165, each at k = q; least room at q = 61 (0.9416) and, among the nine, q = 13 and 41
  (about 8 %).
- **What it rests on** (the referee's §7): written proof: Lemma D and Proposition H, with P1T Lemma 1, Lemma 2, Lemma 3′ (a), (b) and
  Theorem C from the refereed record (Theorem C used only at 2m + 3 ≤ j ≤ k − 1 < q); exact computation: per prime the eight
  integers T_1 … T_4, U_4, |X_(4,1)| … |X_(4,4)|, counted by three programs with no shared code (the author's `tally.c` and `cert.py`,
  the referee's `rref.c`; for q ≤ 17 also TB.11's referee's `rt.c`), and the exact evaluation of B°_k ≤ T_1P_k by two programs (the
  author's `hybrid.py`/`cert_check.py`, the referee's `beval.py`); nothing in Lean. Proposition H was also tested part by part
  against exact full trees (b = 10, 14, 22, 26; 596 comparisons, 0 parts below the true count).
- **The level-by-level inequality T_(i+1) ≤ (b − 2i)·T_i is NOT part of this entry**, except at b = 26, where the full exact tree is
  counted: T_1 … T_13 = 22, 477, 8,501, 124,182, 1,460,388, 13,485,392, 94,382,112, 479,208,297, 1,658,857,420, 3,572,862,338,
  4,122,356,277, 1,902,776,240, 146,416,039. By the referee's table: T_1, T_2 from the record and three programs (rt.c, ptree,
  rref), T_3, T_4 also from tally.c and cert.py; T_5 … T_8 from the record and three programs; T_9 from three programs (rt.c, ptree,
  rref); T_10 … T_13 from two (ptree, rref); the 90 class sizes of depth ≤ 12 equal. So at b = 26 the product bound and
  T_(i+1) ≤ (b − 2i)T_i for 1 ≤ i ≤ 12 hold by two independent counts.
- **Lemmas V, W, W4** (unit nodes; the twin rule and the rule mod 4): proved as stated (full reading). Theorem 3 does not use them.
  The author's computed remark (§3.4, floating point, not refereed numerically): with W4 the accounting (4.1) of TB.11 closes at eight
  of the nine primes and fails at q = 13. §3.4 is not part of this entry.
- **Not covered** (the referee): P1T Lemma 2, Lemma 3′, Theorem C and TB.11's Theorem 1 not re-derived; the author's per-node tests
  (`wtest.c`, `xcheck.py`) not re-run, `acc41.py` and the figures of §3.4 not re-evaluated, §4's cost estimates for q ≥ 17 not
  checked; no second referee of §2.
- **Open:** the per-level form (Conjecture T itself) for 2q outside the computed ranges; 2q² beyond level 4; other composite bases.
  Nothing is claimed about nice numbers; no status of the twelve conjectures changes.

## TB.11 The product bound of Conjecture T for bases b = 2q at EVERY depth, for every prime q ≥ 47 (ours; a written proof with two computed parts; refereed once, the referee's own rigorous computation included; not in Lean) (2026-12-24 03:58–05:27 UTC, referee 05:04–05:20 UTC, repairs 05:27:34 UTC; `W3/P1T-MIDDLE.md`, `W3/pt/`, `W3/REFEREE-P1T-MIDDLE.md`, `W3/pt-ref/` (programs `rt.c`, `acc.py`, `t2.py`, `rta.py`, `misc.py`, `samp.py` and outputs))

- **Theorem 1** (the referee: "proved as stated, the computed part now being rigorous"): T_k(2q) ≤ T_1(2q)·∏_(1≤i<k)(2q − 2i) for every
  prime q ≥ 47 and every k ≥ 1. "First error or gap. In the proofs (§§2-5): none found."
- **What each part rests on** (the referee's table): k ≤ 5, q ≥ 79: the record, written proofs each refereed once (levels 1, 2, 4:
  TB.4; level 3: TB.5); k ≤ 5, 47 ≤ q ≤ 73: the record, proofs for levels 1, 2, 4 and the exact count for level 3 (two independent
  counts in the record); 6 ≤ k ≤ q, the structure (4.1) for every q: proof by hand, re-derived by the referee, tested on exact
  counts; 6 ≤ k ≤ q, q ≥ 1000: proof by hand (§4.3), the constant C = 290.5737… from a convergent sum, enclosed rigorously by the
  referee (C = 290.573708798930871093138663507…, tail below 2.1·10⁻¹¹²); 6 ≤ k ≤ q, 47 ≤ q ≤ 997 (the 154 primes): "exact
  computation of a finite explicit inequality" (4.1), evaluated by the referee in rigorous arithmetic two ways (enclosures of width
  < 10⁻¹¹⁵ and exact α + β·π), the author's floating point a cross-check; least margin 0.031968334683175904… at q = 61, k = 7, next
  0.141189568… at q = 73, k = 6; k > q trivial (T_k = 0). So **two computed parts**: the inequality (4.1) for 47 ≤ q ≤ 997, and
  the record's exact count for level 3 under the depths k = 4, 5 at the seven primes 47, 53, 59, 61, 67, 71, 73. (4.1) fails to close
  at exactly q = 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43.
- **The supporting statements, the referee's verdicts:** (1.1) transitions of the valuation classes, (2.1) and the three bounds for
  ρ, Lemma P (read "1 ≤ i ≤ q"), Lemma P′ (κ and the case of one odd letter), Lemma A (groups of four; the hypothesis i ≥ 5 is
  needed and real), Lemma S (a), (b), (c), Lemma U, the accounting (4.1)–(4.4) (with the line ρ ≥ 1 added), Proposition E,
  §4.3: each **proved as stated**. Theorem 2 (the criterion (5.1) ⇒ level i): proved as stated; its computed ranges for q ≤ 2000
  correct as stated; at the large primes correct after the repair R1; its "[J] for every large q" a judgement, correctly labelled.
- **Theorem 2's computed ranges** (the per-level form, as repaired): (5.1) holds for every prime 251 ≤ q ≤ 2000 at every level
  19 ≤ i ≤ 0.328q; for 500 ≤ q ≤ 2000 at 17 ≤ i ≤ 0.359q; for 1000 ≤ q ≤ 2000 at 17 ≤ i ≤ 0.375q; at q = 24847, 24851, 24859 at
  17 ≤ i ≤ 9679, 9681, 9683; at q = 100003 at 17 ≤ i ≤ 39009; with the record's levels i ≤ 16 for q ≥ 24832 this gives every level
  1 ≤ i ≤ 9679, 9681, 9683 at q = 24847, 24851, 24859 and every level 1 ≤ i ≤ 39009 at q = 100003 [computed]. The judgement for large
  q: the range tends to a₀·q, a₀ = 0.3902… (the root of the report's equation; corrected by the director from 0.3899…).
- **The one defect, repaired:** R1, the computed ranges of Theorem 2 at the large primes were quoted with rounded ratios (0.390,
  0.387) as bounds; the exact last levels are in the referee's table (e.g. q = 24847: 17..9679, 0.38954q; q = 100003: 17..39009,
  0.39008q). It does not touch Theorem 1. Notes N1–N5 applied.
- **Independent exact trees** (the referee's `rt.c`, direct products, no digit formula): b = 10, 14, 22 full; b = 26 to depth 8 with
  T₉(26) = 1,658,857,420 (new); b = 34 to T₆; equal to the author's values and the record; Theorem 1's inequality holds at every k
  counted, and every single level T_{i+1} ≤ (b − 2i)T_i as well. The lemmas tested exactly at q = 5, 7, 11, 13, 17 and by sampling
  at q = 47, 61, 73, 1009: 0 failures.
- **Not covered** (the referee's list): "the step from nice numbers to the tree; the proofs of the record's level 3 (for q ≥ 79) and
  of ALL Theorem H (read as statements with their referees' verdicts, not re-refereed); the author's `ptree.c`, `analyze.py`,
  `e2e.py` (not read; my numbers were compared with his outputs as quoted in the text); HIGH and P1C beyond their role as context;
  the judgements and leads of §7 and §8; the '[J] for every large q' of Theorem 2 (no proof exists; I checked the exponent identity
  only); the tree at b = 26 beyond T₉; any exhaustive tree test at a prime q ≥ 47 (not feasible at full depth; the lemmas were tested
  exhaustively at q = 5, 7, 11, 13, 17 and by sampling at q = 47, 61, 73, 1009)."
- **Open:** the product bound at q = 13, 17, 19, 23, 29, 31, 37, 41, 43 for depths 6 to q (q = 5, 7, 11 hold at every depth by exact
  count); the per-level form (Conjecture T itself) above the computed ranges; composite bases other than 2q. [Superseded 2026-12-24 by TB.12: the product bound holds at every depth for every prime 5 ≤ q ≤ 61, so for every prime q ≥ 5.]
- **How it sits in the record:** it completes the product bound for 2q that TB.4 to TB.8 gave for k ≤ 9 (q ≥ 521) and up to
  k ≈ √(q/96): for q ≥ 47 at every depth. It does not prove the per-level statement: level 5 itself, T₆ ≤ (b − 10)·T₅, rests for
  41 ≤ q ≤ 67 on the counts of TB.10 alone, for 149 ≤ q < 251 on TB.6's referee bound and from 251 on TB.6's proof; 71 ≤ q ≤ 139 stays
  open at level 5. Nothing is claimed about nice numbers. Nothing moves for the twelve conjectures.

## C4.20 Conjecture 4 at e = 1, composite bases: the two-column bound at every base (Theorem S2″); at bases with at most two distinct prime factors a large prefix set forces all columns into one class modulo a large M (Corollary I″, by a lemma on two complete multipartite graphs); for 4 ≤ b ≤ 10⁸ with at most two distinct prime factors and every block length s with b^s ≥ 8.9·10²¹·b^(19/3), every rectangle with at least two columns satisfies |X||Y| ≤ 1000·b^(s+1/3) (Theorem M″); in particular at every pinned base 172 ≤ b ≤ 10⁸ with e = 1 and at most two distinct prime factors (ours; written; one author, one referee with its own programs, one independent audit: PROVED AFTER REPAIR, the repairs inside the text, the theorem unchanged; NEITHER a proof NOR a refutation of conjecture 4; not in Lean) (2026-12-26; author 01:20–02:00 UTC with one interim and dated notes at 02:21 UTC; referee and auditor from 02:07 UTC, the audit finished 02:18 UTC; `W3/C4-M17.md`, files `W3/c4m17/`; referee `W3/C4-M17-REFEREE.md`, files `W3/c4m17-ref/`; audit `W3/C4-M17-AUDIT.md`, files `W3/c4m17-aud/`)

- **Limits first.** Conjecture 4 is open in both directions; nothing about it follows, and the conditional verdict of C4.5
  stays conditional. e = 1 only. At most two distinct prime factors. b ≤ 10⁸: above it only a constant K_b that grows like
  b^(1/6) is proved, and it passes 1000 at about b = 1.86·10⁸; the restriction comes from the method's top range (one pair of
  columns allows |X| of order √b·B in S2″), it is not a statement about rectangles [J]. Only block lengths above the threshold
  (s₀(b) = ⌈19/3 + 50.535/ln b⌉, 43 at b = 4, 35 at 6, 17 at 121), which is far above every enumerable set, so **Theorem M″ is
  tested on no data** and rests on the proofs alone. b = 2 and b = 3 are primes and belong to C4.19: the report's summaries
  had dropped "b ≥ 4" and so included b = 2, where nothing is proved for s = 80 to 84 (the audit's gap A2, repaired by a dated
  note; b = 3 also goes through, the author's note and the auditor). **Three or more distinct prime factors: NOT covered, and
  one class modulo one large M is not forced there**, combinatorially and in real closed rectangles at (30, 2) (columns 4, 548,
  629, with prefix sets of size 2); only a weaker statement is proved (a subset of |Y|^(1/ω) columns in one class), too weak for
  the chain. Of the pinned bases with e = 1 up to 3000: 756 composite with at most two prime factors, 700 covered by proof
  (exactly those from 172 on), 705 by a scan of the exact conditions (also 153, 155, 162, 164, 166, [C] only), 51 not covered
  (all ≤ 152); 626 with three or more prime factors, not covered. Corollary I″ has no instance in reach of any test (its
  hypothesis never holds at an enumerable set); its combinatorial core (a pair attaining both least valuations) is what was
  tested. Refereed once, audited once. Not in Lean.
- **Where it comes from.** The referee of C4.19 named composite bases as the next target and gave the multiplicative form of
  Lemma G; the director proposed the graph lemma for two prime factors; the author carried the chain of C4.17 to C4.19 to
  composite bases.
- **The statements** (`W3/C4-M17.md` with its dated notes; setting e = 1, B = b^s, N_x = (b − 1)B, (W\*) rectangles X × Y,
  gcd_b(n) := Π_{p|b} p^(v_p(n)), θ_b := 3 if 3 | b and 1 otherwise, γ\*_b := (√2 if 2 | b)·Π_{p|b}(1 + p^(−1/2))).
  **Theorem S2″** (proved, both readers, with the true q): at every base b ≥ 2 and s ≥ 2, every (W\*) rectangle with two columns
  y < y′ has |X| ≤ 3.085·γ\*_b·N_x/√q + C_b″·√(bB) + 6.169·b, with **q = bB/gcd(3δ, bB)** and C_b″ = 24.36·√g_b·b/(b − 1) (g_b = 2 for
  b even, 1 otherwise); γ\*_b ≤ 3.8082 and C_b″ ≤ 45.94 for composite b ≥ 4 with at most two prime factors. **Proposition I″**
  (proved after repair): if |X| ≥ m₀″ := 2(C_b″√(bB) + 6.169b), then for every two columns θ_b·gcd_b(δ) ≥ gcd(3δ, bB) ≥
  G := bB/(6.17·γ\*_b·(b − 1)·L)², L := B/|X|. **The graph lemma** (proved): two complete multipartite graphs on one vertex set,
  each with at least two parts, share an edge. **Corollary I″** (proved as stated): if b has at most two distinct prime factors,
  |X| ≥ m₀″ and |Y| ≥ 2, all columns of Y lie in one class modulo M := Π_{p|b} p^(m_p) (m_p the least valuation over pairs),
  M ≥ B/(b·c″_b·L²) with c″_b := θ_b·(6.17·γ\*_b·(b − 1)/b)² ≤ 1657; M divides a power of b and is less than B, and need not
  divide B (no later step needs it to). **Corollary PC″:** Corollary PC′ of C4.18 with any modulus 2 ≤ M ≤ B. **Theorem L″**
  (proved): at most two prime factors, |Y| ≥ 2, |X| ≥ T₀″ := max{m₀″, (4c″_b²b³B³/3)^(1/4)} give |Y| ≤ 2 + 27.1·b^(1/3)·B/|X|.
  **Theorem MR″:** Theorem MR of C4.18 with b, c″_b, m₀″ and M. **Theorem M″** (proved as stated): let 4 ≤ b ≤ 10⁸ have at most
  two distinct prime factors, K = 1000 and B = b^s ≥ 36.95¹⁴·b^(19/3) (36.95¹⁴ ≤ 8.9·10²¹); then every (W\*) rectangle at e = 1
  with |Y| ≥ 2 has |X||Y| ≤ 1000·b^(s+1/3), any fibres (the top range gives 904.6·b^(s+1/3) at b = 10⁸). **The pinned bases:**
  the inequality holds from b = 168 on, but 168 = 2³·3·7 has three prime factors; the clause is "every pinned base
  172 ≤ b ≤ 10⁸ with e = 1 and at most two distinct prime factors". **Three prime factors** (proved): the covering lemma (if
  every pair of an n-set is related in one of ω equivalence relations with largest classes t_i, then n ≤ t₁⋯t_ω) and
  Corollary I‴ (a subset of at least |Y|^(1/ω) columns in one class modulo some p^k ≥ (G/θ_b)^(1/ω)); at b = 30 four columns
  coloured by the three perfect matchings of K₄ have large pairwise common factors and no common modulus.
- **The repairs** (all inside the text, by the author's dated notes; no theorem changed). The identity gcd(3δ, bB) =
  θ_b·gcd_b(δ) of the first version ("no cap ever binds") is false at every base with two or more prime factors (b = 6, s = 2,
  δ = 16: the true q is 9, the printed 4.5); the referee and the auditor each found it; only "≤" holds, it was used only in
  the safe direction, the author's test used the true q, and a cap binds at up to 9.7 % of the column pairs the referee
  tested. The range b ≥ 4 is restored in the summaries (A2). The pinned clause carries b ≤ 10⁸ (A4) and starts at 172. Theorem
  L″'s "≥ 14" is 13.9, enough (≥ 10 is needed). The list of pinned bases with three prime factors is corrected (30, 70, 78, 110
  have e = 0; the list begins 42, 66, 84, 102; the count 626 stands). The remark that b ≤ 10⁸ "cannot be replaced by a condition
  in s" is relabelled as a remark on the method [J]. γ\*₁₀ is 3.4939, not 3.4936 (unused).
- **[computed], three hands.** The author (`t17.c`, true q): Theorem S2″ at every column pair of 21 sets (ω = 2, prime powers,
  and ω = 3 at s = 1), 563,553 pairs, 0 failures, largest ratio 0.0181 at (21, 2) (the t = 3 family of C4.13); the core of the
  graph lemma on every closed rectangle of 13 sets with ω ≤ 2, 29.0 million rectangles, 0 exceptions. The referee (`s2b.c`,
  `ycore.c`, `ex30.c`, `thr.c`): Theorem S2″ at 1,312,696 column pairs in 17 runs (arc counts and window classes), 0 failures
  with the true q and with the printed q, largest ratio 0.117; the core of Corollary I″ at all 3,360,713 closed column sets of
  seven sets in both readings (capped and uncapped), 0 failures; the (30, 2) example from the definition (two classes, |X| = 2);
  the scan and the pinned list equal to the author's; the pinned inequality at every b with e = 1 from 168 to 2·10⁶. The auditor
  (`aud.c`, `scan.py`): Theorem S2″ at every column pair of 16 sets with both q, 0 failures, worst ratio 0.01807 at (21, 2); the
  core on about 2.8 million closed rectangles of six sets with ω ≤ 2, 0 exceptions; at ω = 3, exceptions at (30, 1) and (42, 1)
  as the author found; the (30, 2) example confirmed; the scan to 3000 equal to the author's. The tests of S2″ and of the core
  are exhaustive over their sets. **Mutants:** no failing mutant of the main-term coefficient C_a or of C_b alone (the other
  terms kept) is in reach; the cruder main term N_x/(2√q) alone fails at 5 or 6 small sets (author, auditor) and on arc counts
  at (15, 2) and (9, 2) (referee), so the counts reach the order of the main term. At ω = 3 the core fails in real closed
  rectangles at every set tried (for example (30, 2): ratio 32, columns 4, 548, 629, |X| = 2), only with |X| ≤ 8, far below m₀″;
  whether it survives at |X| ≥ m₀″ is open [J].
- **What it means inside the line** (the referee's §5). At e = 1 the size bound (M) with C = 1000, for every (W\*) rectangle
  with |Y| ≥ 2 and any fibres, now holds at every pinned prime base from 193 (C4.19) and at every pinned base 172 ≤ b ≤ 10⁸ with
  at most two distinct prime factors (C4.20). Missing: three or more prime factors (626 of the 1,382 composite pinned bases
  with e = 1 up to 3000, a growing share beyond); the bases with at most two prime factors below 172 and the nine primes below
  193; composite bases above 10⁸ with constant 1000, "an infinite gap", so along the composite pinned bases with at most two
  prime factors the statement is not uniform as b grows, which is the form C4.5's verdict needs. The referee: "Nothing about
  conjecture 4 itself follows: no file of the line derives a statement about conjecture 4 from (M); C4.5's verdict is
  conditional on two [J] assumptions and concerns one route to a conditional refutation."
- **Opinions of the referee, labelled** (its §6): first a two-column bound |X| ≤ C·b^(1/3)·B at composite bases, which would
  remove b ≤ 10⁸ and make the family uniform in b (the obstacle: pairs with gcd(3δ, bB) near 3B, the t = 3 family); then an
  inverse statement at three prime factors. Not proved.
- **What is open, exactly:** bases with three or more distinct prime factors; composite bases above 10⁸ with constant 1000;
  block lengths below the thresholds (every enumerable set; the 51 pinned composite bases up to 152 with at most two prime
  factors and the nine pinned primes below 193); one-column classes; the least constant; conjecture 4 itself.
- **Who checked what; slips.** The referee read the report whole in its first state, the reused proofs and one line of the
  author's test, and did not look for the audit. The auditor worked its own attempt at the two key steps before opening the
  report, wrote its verdicts before any computation and before it opened the referee's interim report (the director's
  reading of the logs: verdicts at 02:12:26 UTC, the referee's report opened at 02:17:07 UTC), and read two of the author's
  files last. Slips: the author looked at a run twice before its due time and had draft constants rounded the unsafe way,
  corrected by its own bc check before the report; the referee looked at a run early once and read the clock while waiting;
  the auditor wrote its own attempt into the report only afterwards, reran one test (a shell slip) and corrected one estimate
  (K_b = 1000 at 1.6·10⁸ in a draft); the director's brief quoted the claim with b ≥ 2. Nothing runs.

## C4.19 Conjecture 4 at e = 1, prime bases: the two-column bound without the logarithm (Theorem S2′, by a smooth weight and complete Gauss sums); from it, for every block length s with p^s ≥ 1.49·10²⁴·p^(19/3), every rectangle with at least two columns satisfies |X||Y| ≤ 1000·p^(s+1/3), whatever the fibres (Theorem M′); in particular at every pinned prime base with e = 1 from 193 on (ours; written; one author, one referee with its own programs, one independent audit: PROVED, no repair; NEITHER a proof NOR a refutation of conjecture 4; not in Lean) (2026-12-25 and 2026-12-26; author 2026-12-25 23:47:44–23:56:14 UTC and 2026-12-26 00:16:46–00:17:10 UTC; referee 2026-12-25 23:58:55 to 2026-12-26 00:15:50 UTC; auditor 2026-12-25 23:58:55 to 2026-12-26 00:07:05 UTC; `W3/C4-M16.md`, files `W3/c4m16/`; referee `W3/C4-M16-REFEREE.md`, files `W3/c4m16-ref/`; audit `W3/C4-M16-AUDIT.md`, files `W3/c4m16-aud/`)

- **Limits first.** Conjecture 4 is open in both directions; nothing about it follows (the author, the referee and the auditor
  each say so). Prime bases only: at composite bases nothing of this is proved (Theorem S2′'s step 4 and Proposition I′ need a
  prime power; most pinned bases are composite) [2026-12-26: composite bases with at most two distinct prime factors up to 10⁸ are covered for long blocks in C4.20; three or more prime factors stay open]. e = 1 only. Block lengths below the threshold are not covered (the proved
  threshold is s ≥ ⌈19/3 + 55.66/ln p⌉: 87 at p = 2, 57 at 3, 41 at 5, 19 at p = 83 to 101, never below 7): **every enumerable
  set is below it, so Theorem M′ is tested nowhere on exact data and rests on the proofs alone**; the tests are of Theorem S2′
  and of its steps at small sets. Among the pinned prime bases with e = 1 it does not cover 23, 43, 53, 73, 83, 103, 113 (by
  neither proof nor scan), and 163 and 173 are covered only by the scan of the exact conditions [C], not by the proved threshold.
  Rectangles with ONE column are outside the theorem (only the trivial bound, for p ≤ 31,600); the line's statements (M) and
  (MF) concern rectangles with both sides at least 2, so this is no loss against them (the referee, §5), but the theorem's
  sentence always carries "with at least two columns". The constant is 1000 (the chain as written needs K ≥ 308; the least K was
  not looked for). The line's (MF) asks for every base and every s ≥ 2: it is NOT proved; the fair name is "(MF) at prime bases
  for s ≥ s₀(p), with C = 1000", never shortened (the referee; the author's dated note takes it). Refereed once, audited once.
  Not in Lean.
- **Where it comes from.** The referee of C4.18 held that the one obstruction at the pinned prime bases was the logarithm of
  Theorem S2 (C4.14); the director sketched a proof without differencing (a trapezoid weight on the prefixes, residues modulo
  the reduced denominator, complete Gauss sums); the author proved it with two refinements and carried it through the chain
  of C4.17 and C4.18.
- **The statements** (`W3/C4-M16.md` §0–§5; setting e = 1, p prime, B = p^s, N_x = (p − 1)B, (W\*) rectangles X × Y). Both
  readers: proved as stated, every one. **Theorem S2′:** "at a prime base with s ≥ 2, every (W\*) rectangle with two columns
  y < y′ (δ = y′ − y, q = pB/gcd(3δ, pB)) has |X| ≤ 3.085·γ_p·N_x/√q + C_b(p)·√(pB) + 6.169·p, C_b(p) = 24.36·√g_p·p/(p − 1)"
  (g₂ = 2, g_p = 1 for p odd; C_b ≤ 68.91, and ≤ 30.45 for p ≥ 5). Against Theorem S2 the term 2√(N_x(9 + 6 ln(pB))) is gone and
  the main coefficient is 3.085·γ_p for 6.98·γ_p. The method: a Fejér majorant over a trapezoid weight that is 1 on the prefix
  interval, then each weighted sum split by residues modulo the reduced denominator q′ into complete Gauss sums |G| ≤ √(g′q′)
  against the weight's transform at a shifted grid of q′ points, and the sum over h by Lemma G and partial summation; no Weyl
  differencing. Primality enters in step 4 only (Lemma G needs q to be a prime power) and in the form of q; steps 1 to 3 hold
  at every base. **Proposition I′:** for |X| ≥ m₀′ := 2(C_b(p)√(pB) + 6.169p) ≤ 150.2·√(pB), |X| ≤ 6.17γ_p·N_x/√q and
  p^(s−1−v) ≤ c′_p·(B/|X|)², with c′_p = (6.17γ_p(p − 1)/p)² ≤ 55.5 for p ≠ 3 and c′₃ = 126.3. **Corollary I′:** then all columns of Y
  are congruent modulo p^μ with p^μ ≥ B/(p·c′_p·(B/|X|)²). **Theorem L′:** for |X| ≥ T₀′ := max{m₀′, (4c′_p²p³B³/3)^(1/4)},
  |Y| ≤ 2 + 10.1·p^(1/3)·B/|X|, and for |Y| ≥ 2, |X||Y| ≤ (60 + 10.1p^(1/3))·B. **Theorem MR′:** Theorem MR of C4.18 with c′_p and m₀′.
  **Theorem M′:** "let p be prime, s ≥ 2, K = 1000, and B = p^s ≥ 53.27^14·p^(19/3) (53.27^14 ≤ 1.49·10²⁴). Then every (W\*)
  rectangle at e = 1 with |Y| ≥ 2 has |X||Y| ≤ 1000·p^(s+1/3)", any fibres; no upper end in s and no window; the binding
  condition is the fifth cap of Theorem SX (C4.18), from the cubic term of Proposition A2 (C4.17). **The pinned bases:** for a
  prime p with e = 1 the pinned s is at least (p − 6)/10, which exceeds 19/3 + 55.656/ln p for every prime p ≥ 193 (margin 1.79
  at 193 with that bound, 2.09 with the pinned s = 19); the referee checked the inequality at every pinned prime with e = 1 up
  to 10⁶ (19,654 bases), 0 failures.
- **Notes of the readers, none changing a statement** (and the author's three dated notes). The value 68.18 in step (U4)
  follows from the exact 4(8p/3 + 2) ≤ (44/3)p, not from the printed 14.67p (which gives 68.166); the referee called it an unsafe
  rounding, the auditor right through 44/3, and the conditions it feeds hold either way. The additive 60 of Theorem L′ rests on
  the old Theorem S2 (|X| ≤ 30B, C4.14, audited), since S2′ does not give 30B at small B. In the earlier proofs c_p and A₀ enter
  only through what is replaced (both readers reread those proofs). The referee's own constants (3.08425,
  24.3523·√g_p·p/(p − 1), 6.16850·p; 6.93, 10.04, 8.62 for Theorem L′) are below the printed ones.
- **[computed].** The author (`s2p16.c`): Theorem S2′ at 475,329 column pairs of 14 prime sets, 0 failures, largest
  class/bound 0.0235; the identity of step 3 to 1.2·10⁻⁸ in double precision at 2,145 cases; the per-h bound up to 0.997, failing
  without its q′² term; the mutant N_x/(2√q) fails in 10 of 14 sets. The referee (`s2c.c`, `s2a.c`, `idt.c`): 3,001,464 column
  pairs at ten sets on window classes, 0 failures, largest 0.028; on the arc count (the quantity the proof bounds) 44,983 pairs
  at thirteen sets, 0 failures, largest 0.104; step 3 at 14,389 cases with exactly reduced phases (212 with q′ = 1, 90 with
  q′ = 2): the identity to 1.0·10⁻¹³, the per-h bound 0 failures with largest ratio 0.9997, its mutant without the q′² term
  failing in all eight sets. **No mutant of C_a or C_b alone (the other terms kept) fails anywhere in reach**; the main term
  alone at γ_p·N_x/(2√q) fails (once on window classes, at (11, 3); on the arc count at (3, 4)). The auditor (`s2aud.c`):
  330,033 column pairs at 15 prime sets (p = 2 and 3 included), 0 failures, largest 0.0236; 14,508 cases of step 3 (210 with
  q′ = 1, 96 with q′ = 2): the identity to 1.4·10⁻¹³, the Gauss bound and the per-h bound never fail (largest 0.9997); the
  Fejér inequality with the exact sums never fails (ratio at most 0.33); Lemma G for p ≤ 13, 0 failures. **The table:** three
  scans (author, referee, auditor) of the exact conditions agree at every prime p ≤ 101: covered from s = 85, 48, 34, 28, 24 at
  p = 2, 3, 5, 7, 11, down to 16 from p = 67 on, each to the end of the scan (ln(pB) = 5000), one interval each; the proved
  threshold loses 2 to 9 in s against the scan. Pinned prime bases with e = 1 up to 3000: 108; 99 by the proved threshold
  (exactly those from 193 on), 101 by the scan (also 163, 173). (The auditor notes that the author's table prints p = 29's
  scan end as 1455 where it is 1483; immaterial.)
- **What it means inside the line** (the referee's §4). The size bound with an absolute constant for rectangles with both
  sides at least 2 that contain a carry, the statement C4.7 left open, now holds with C = 1000 at every pinned prime base with
  e = 1 from 193 on, carry or not, any fibres: an infinite family, where C4.18 had 60 bases. With C4.10 (e = 0, every base) a
  bound of that kind holds at every pinned prime base from 193 on, whatever e; so the trade-off of C4.5, and with it C4.5's
  conditional verdict under its two modelling assumptions (both [J]), extends at those bases to every rectangle on which the
  reduction applies: a statement along an infinite sequence of bases, but along the prime bases only. The verdict stays
  conditional. Still missing for the same at all pinned bases: every composite base with e = 1, and the nine pinned primes
  below 193. The referee: "Nothing about conjecture 4 itself follows: no file of the line derives a statement about conjecture
  4 from (M), and C4.5's verdict is conditional on two [J] assumptions and concerns one route to a conditional refutation."
- **Opinions of the referee, labelled as opinions** (its §6). Composite bases come next: the two-column bound should extend to
  every base, since Lemma G's sum is multiplicative (its own short argument by hand, not checked by program, not refereed,
  [J]); what breaks at a composite base is the inverse statement (Proposition I′, Corollary I′: a small q for every pair does
  not put the columns in one class modulo a large modulus), and the aim would be an inverse statement or a structure theorem
  there, with the t = 3 family of C4.13 as the test case. The lower end comes from the cubic term of Proposition A2 and
  concerns finitely many pinned bases. Not proved.
- **What is open, exactly:** the size bound at composite bases with e = 1 (the two-column bound there; the inverse statement
  there) [2026-12-26: composite bases with at most two distinct prime factors up to 10⁸ are covered for long blocks in C4.20; three or more prime factors stay open]; at prime bases the block lengths below the threshold (every enumerable set; the pinned primes 23, 43, 53, 73, 83,
  103, 113 and, by proof, 163 and 173); the least constant; one-column classes are not part of the statement; conjecture 4
  itself.
- **Who checked what; slips.** The referee read the report whole, the chain's earlier proofs (C4.14's Lemma G, C4.17's §3,
  C4.18's §3–§5) and the author's table output, none of the author's code, and did not look for the audit. The auditor wrote
  Theorem S2′'s route from its statement before reading the proof, audited the chain line by line with the earlier proofs
  reread, wrote its verdicts (00:05 UTC) before it opened the referee's report (00:06:23 UTC, then a draft), and read the
  author's outputs but not its programs. Slips: the author had a failed first compile, one early look at a run, and draft
  constants rounded down and corrected before the report was finished; the auditor over-counted the error term in its first
  sketch of step 4 and corrected a wrong pair count, and by the director's reading of its log its own attempt at Theorem S2′
  before reading the author's proof took about a minute, with the route named in its brief; the referee lists its own slips
  (§8: a broken copy refetched, hand values replaced by bc values, text extraction and counts on ivory while waiting), and by
  the director's reading of its log it passed the wait for its due times with 79 clock readings on ivory instead of handing
  back: no load and no look at the runs, but a wait in substance. Nothing runs.

## C4.18 Conjecture 4 at e = 1, prime bases: for the block lengths s of an explicit interval per base (for example 85 ≤ s ≤ 2018 at p = 2, the end of the scan, and 20 ≤ s ≤ 290 at p = 97), every rectangle satisfies |X||Y| ≤ 1000·b^(s+1/3), whatever the fibres (Theorem M); an elementary pair count at every base (Lemma PC0, Corollary PC) (ours; written; one author, one referee and one auditor, each with its own programs; NEITHER a proof NOR a refutation of conjecture 4; not in Lean) (2026-12-25; author 22:01:45–22:16:06 and 22:38:58–22:41:25 UTC; referee 22:18:51–22:26:06 and 22:53:28–22:57:07 UTC; auditor 22:26:28–22:37:48 UTC; `W3/C4-M15.md`, files `W3/c4m15/`; referee `W3/C4-M15-REFEREE.md`, files `W3/c4m15-ref/`; audit `W3/C4-M15-AUDIT.md`, files `W3/c4m15-aud/`)

- **Limits first.** Conjecture 4 is open in both directions, and nothing about it follows from this entry. (MF) is not proved at
  any base: the range of s is bounded on both sides for p ≥ 19; for p ≤ 17 it runs to the end of the scan (ln(pB) = 1400) and
  nothing is claimed beyond; and the constant is 1000. Theorems MR and M hold at prime bases only, and Theorem M only at a block
  length s at which its conditions are checked by program: for p ≤ 101 at the s of the table, and for primes above 101 only
  at the pinned block length (prime bases with e = 1 up to 3000); Lemma PC0, Corollaries PC and PC′ and Theorem SX hold at every base. The lower ends of the intervals run from
  s = 85 (p = 2) down to s = 20 (p = 97, 101). **Theorem M is tested nowhere on exact data: no enumerable set lies in its
  range.** At the pinned parameters it covers 60 of the 108 pinned prime bases with e = 1 and b ≤ 3000, exactly those with
  193 ≤ b < 1783 (the last is 1753); not 23, 43, 53, 73, 83, 103, 113, 163, 173 (s too small), and none from 1783 on. Above each
  interval a window of prefix counts reopens; it closes only with a loss (ln(pB))^(1/3) in the constant, not checked by program
  [J] [2026-12-26: Theorem S2 without the logarithm is proved in C4.19; the upper ends and the window are gone, see C4.19]. Outside the table the best general exponent stays s + 4/3. The tests of the pair count are exhaustive over pairs only at
  small sets; the tests of Lemma PC0 are random. Refereed once, audited once. Not in Lean.
- **Where it comes from.** The director asked for a pair count in y (C4.17's referee had thought one would need stationary
  phase) and for the size bound below Theorem L's threshold T₀ of C4.17, assembled for long blocks. The author gave a pair count
  by second differences only, a theorem for small prefix sets and one for the middle range; with Theorem L they cover every |X|
  when s lies in the table's interval.
- **The statements** (`W3/C4-M15.md` §1, §3–§5; setting e = 1, B = b^s, (W\*) rectangles X × Y), each with both verdicts.
  **Lemma PC0** (proved after the author's dated note at line 81; both readers: the note is complete): for real a > 0, β, γ and
  δ > 0 with D := 2δ/a and 16δ√D ≤ 1, the integers y of an interval of length N with ‖ay² + βy + γ‖ < δ number at most
  2 + 2^(2/3)·N·a^(1/3) + 8Nδ + (32Nδ + 1)·(4.79√D + 6δD + 3.4); the proof uses only second differences (non-flat triples are few,
  flat runs are collinear and are counted by slope), no exponential sum. **Corollary PC** (proved as stated, both): at every base
  b ≥ 2 and every s ≥ 1, two prefixes at difference d with dB ≥ 171b share at most 2.29·(d/b)^(1/3)·B^(1/3) + 262·√(bB/d) + 123
  columns, any fibres. **Corollary PC′** (proved as stated, both): in a coset y₀ + p^μℤ the count is at most
  4.58·(d/b)^(1/3)·B^(1/3)·p^(−μ/3) + 262·√(bB/d)·p^(−μ) + 131. **Theorem SX** (proved after repair; statement and its seven caps
  unchanged): at every base, with B ≥ 171b and K ≥ 11, every (W\*) rectangle with |X| ≤ M_SX, the least of seven explicit caps
  (the first K^(3/2)·√(bB)/36), has |X||Y| ≤ K·b^(1/3)·B. **Theorem MR** (proved after repair; statement, lo and hi unchanged): at a
  prime p with s ≥ 2, B ≥ 171p and K³ ≥ 10376·c_p, every (W\*) rectangle with |X| in an explicit interval [lo, hi] has
  |X||Y| ≤ K·p^(1/3)·B; it rests on Corollary I of C4.17 and the second form of Theorem S2 (C4.14). **Theorem M** (proved, both):
  at a prime p and a block length s at which the three ranges cover every |X| (B ≥ 171p, K³ ≥ 10376·c_p, M_SX ≥ lo, hi ≥ T₀),
  with K = 1000, every (W\*) rectangle has |X||Y| ≤ 1000·b^(s+1/3), any fibres (Theorem SX up to M_SX, Theorem MR between,
  Theorem L of C4.17 from T₀ on). The conditions are checked by program: for p ≤ 101 at the s of the table, and at the pinned
  parameters for the prime bases with e = 1 from 193 to 1753. The report's proof states the case |Y| ≤ 1 for p ≤ 101 ((p − 1)B ≤
  1000·p^(1/3)·B); the auditor notes that it holds for every p ≤ 31,600, so also at those pinned bases.
- **The table** (covered s at K = 1000). To the end of the scan (ln(pB) = 1400), never further: p = 2 from 85 (to 2018), 3 from 58
  (to 1273), 5 from 43 (to 868), 7 from 37 (to 718), 11, 13, 17 from 32, 30, 28 (to 582, 544, 493). Closed intervals: 19: 27…471;
  23: 26…438; 29: 25…404; 31: 25…395; 37: 24…374; 41: 23…362; 43: 23…357; 47: 23…348; 53: 22…337; 59: 22…327; 61: 22…325;
  67: 22…317; 71: 21…312; 73: 21…310; 79: 21…304; 83: 21…301; 89: 21…296; 97: 20…290; 101: 20…287. Every covered set is one
  interval. Three programs agree entry by entry: the author's `thr15`, the referee's `thr.c` with the printed constants and the
  auditor's `thr.c`, which gives the same with the exact constants and without the author's tolerance of 10⁻¹². The upper ends
  are sharp but above rounding error (margins 0.0001 to 0.0002 in logarithms at (83, 301), (61, 325), (89, 296), the auditor).
- **Repairs** (inside the proofs; no statement changed). (1) Step (7) of Lemma PC0 needs that blocks of one slope share no point;
  the author's note supplies it, and both readers found the gap. (2) Three constants were rounded the unsafe way, by at most
  0.05 %: Theorem SX's first cap (36 for the needed 36.011) and fifth cap (354.6 for 354.77), and Theorem MR's third entry of lo
  (3.205·10⁹ for 3.20513·10⁹ with U printed with 2594; the auditor's find; the referee had first called it safe, using 2593.9,
  its slip). The repair uses Corollary PC's unrounded constants inside the proofs, 12^(1/3) = 2.28943 and 261.0636 rounded up
  to 261.07 (so 613,420 in L); every printed cap and entry is then implied (the author's notes at lines 148 and 180 list the
  needed values against the printed ones, for example cap 5: 353.694 against 354.6; the referee confirmed every value with bc at
  40 digits). The auditor's repair line has 261.06 and 613,370, rounded down from the exact 613,387.9; the author's 261.07 and
  613,420 are safe, and every needed value has room either way. The referee's own proposal (caps 36.02 and 354.8) is superseded;
  it would have cost one block length at the upper end for p = 61, 83 and 89. (3) Theorem MR with |Y| ≤ 1 (Corollary I needs
  |Y| ≥ 2) is trivial, |X||Y| ≤ hi ≤ K·p^(1/3)·B/393 (the auditor; added in the author's note).
- **[computed].** The author (`pc15.c`, exact integers): Corollary PC at every pair with dB ≥ 171b at 20 sets (prime and
  composite, s = 1, 2, 3, 4, 8), 177.8 million pairs, 0 failures; largest count/bound 0.063 at (24, 2) (x = B, d = 18B, 36 columns).
  The shape (d/b)^(1/3)·B^(1/3) + √(bB/d) with constants 1 fails only at (30, 1) and (61, 1) (largest ratio 1.047), half of it
  fails in every set, and the mutant without the first term fails nowhere: the proved constants are 16 to 80 times the true
  maxima, while the shape is right. The auditor (`pc.c`, exact): 13 sets, 12.0 million pairs, 0 failures of PC, of PC′ with
  μ = 1 and of the window fact at 11.8 million common columns; largest 0.0569 at (3, 6). Lemma PC0 (`pc0.py`, `pc0b.py`, exact):
  five families, 0 failures, every intermediate claim checked on 14,673 cases; the mutant without the slope term fails in the
  collinear family. The referee (`pc0.c`, `pcc.c`): Lemma PC0 on 9,000 exact rational cases in three modes (random, structured,
  at the boundary 16δ√D = 1) with the claims of steps (2), (4), (5), (6) instrumented, 0 failures, largest 0.0277, blocks up to 259
  points; the mutant without the block term fails 341 times; **no failing mutant of step (5) is in reach** ("8Nδ + 1" slopes
  fails nowhere). Corollary PC at eight sets, 98.3 million pairs, 0 failures, largest 0.0866 (exact form) and 0.0632 (rounded
  form) at (24, 2); the half-shape mutant fails in every set. **Theorem SX says nothing new at enumerable sets:** where B ≥ 171b
  is in reach, M_SX lies below the trivial K·b^(1/3) (at (5, 5): 302.3 against 1,710 at K = 1000).
- **What it means inside the line** (the referee's §4). The size bound with an absolute constant for rectangles that contain a
  carry is the statement C4.7 left open; C4.6 had it for the congruence rectangles, and at e = 0 it was settled at every base in
  C4.10. In C4.5 the bound is the input of a trade-off which, under two modelling assumptions (both [J]), rules out the sampling
  statement on every separated family: a conditional verdict about one route to a conditional refutation, not about conjecture
  4. Theorem M gives the bound at the 60 pinned prime bases with e = 1 and 193 ≤ b < 1783; the constant 1000 costs at most 1.32
  digits there (log_b 1000 at b ≥ 193). **A finite set of bases carries no asymptotic consequence**: for every pinned prime base
  from 1783 on, and for composite bases at e = 1, Theorem M says nothing. The referee: "None of the files claims anything about
  conjecture 4 from (M) alone, and neither do I."
- **Opinions, labelled as opinions** (the referee's §5; the author agrees on the upper end): both ends of the intervals are
  artefacts of the proof. The lower end comes from the cubic term of Proposition A2 (C4.17) and the constant 262 of the pair
  count, where the data show a constant near 1; the upper end from the √(ln(pB)) in Theorem S2's error term, entering through
  Corollary I's threshold. At the pinned parameters the lower end is harmless from b = 193 on, so the one obstruction to the
  bound at every pinned prime base with e = 1 is the logarithm: aim at Theorem S2 without it, or at the window directly. Not
  proved; composite bases would remain, where Theorem S2 itself is missing.
- **What is open, exactly:** (MF) outside the table: block lengths below the lower ends (every enumerable set among them; for
  example at b = 73, s = 7 the prefix counts between about 9.8·10⁷ and 4.1·10⁹ are left), above the upper ends (the window), and
  so the pinned prime bases below 193 and from 1783 on; Theorem S2 without the logarithm [2026-12-26: Theorem S2 without the logarithm is proved in C4.19; the upper ends and the window are gone, see C4.19]; composite bases beyond Corollary PC
  and Theorem SX; sharp constants in the pair count; and the rest of C4.17's open list.
- **Who checked what; slips.** The referee read the report whole and, for its final version, the author's five dated notes and
  the audit's §0, §2 and §5; it read none of the author's files. The auditor wrote Lemma PC0's route from the statement before
  reading the proof, audited the chain from the definitions (the window identities and lemmas of C4.16; Propositions A2 and I,
  Corollary I and Theorem L of C4.17; Theorem S2 not redone, its audit in C4.14 read), and wrote its verdicts before it opened
  the referee's report; afterwards it read about ten lines of the author's `thr15.c`. Slips: the author ran `thr15` twice (the
  first output format did not show the intervals) and caught a doubled factor √(2/3) in a first pass of a constant before
  anything ran, and by the director's reading of the transcripts had a `bc` call that waited for input; the auditor did not
  record the child PIDs of one ten-second run; the referee used 2593.9 for the printed 2594 (above). Nothing runs; nothing was
  computed on ivory.

## C4.17 Conjecture 4 at e = 1, prime bases: every rectangle whose prefix set is large (|X| ≥ T₀, of order p^(3/4)·B^(3/4)) satisfies |X||Y| ≤ 82·b^(s+1/3), whatever the fibres (Theorem L, from an inverse form of Theorem S2 and Lemma X3); three prefixes in progression share at most 24 columns at every base; the exact profile of two-fibre rectangles at small sets (ours; written; one author, one referee with its own programs; NEITHER a proof NOR a refutation of conjecture 4; not in Lean) (2026-12-25; author 20:33:47–20:46:29 and 21:23:35–21:26:08 UTC; referee 20:50:02–20:56:45 and 21:26:31–21:28:12 UTC; `W3/C4-M14.md`, files `W3/c4m14/`; referee `W3/C4-M14-REFEREE.md`, files `W3/c4m14-ref/`)

- **Limits first.** Conjecture 4 is open in both directions. (MF) is not proved: Theorem L covers only |X| ≥ T₀, and T₀ is
  large, so the statement has content only for long blocks. **Theorem L is tested on no exact data: no enumerable set reaches
  T₀.** Where it can first have an instance (T₀ ≤ min(N_x, 30B)): the least s is 20, 13, 7, 6 at p = 2, 3, 5, 7, 4 at p = 11 to 17,
  and 3 from p = 19 on (to p = 101, the table's end); T₀ ≤ B needs s at least 20, 16, 11, 9 at p = 2, 3, 5, 7, 8 at p = 11 to 17, 7
  at p = 19 to 43, 6 at p = 47 to 101 (the referee's table). It rests on Theorem S2's second form (C4.14: refereed and audited),
  Lemma X3 (C4.16: refereed) and a pigeonhole. Below T₀ nothing new is proved: the best general exponent stays s + 4/3
  (Proposition U). The residue structure of X behind the inverse form is not proved [J]. The profile is computed at small sets
  only (s = 2 for p = 7 to 37; s = 3 for p = 5, 7, 11; s = 4 for p = 5, 7; s = 5 for p = 5) and proves nothing about large
  parameters. Nothing at composite bases beyond Propositions A1, A2, A3, which hold at every base. The fourth question of the
  brief was not attempted. Refereed once, not audited. Not in Lean.
- **Where it comes from.** The director asked for the mirror of the referee's progression bound, for the profile, and for an
  inverse form of Theorem S2 with the target |Y| ≤ C·(B/|X|)·b^(1/3); the author proved the target in the range of large X.
- **The statements** (`W3/C4-M14.md` §1, §3), each with the referee's verdict. **Proposition A1** (proved; every base, every s):
  three prefixes x, x + h, x + 2h with b/4 ≤ h² ≤ 4b, t = h²/b, have at most (⌊6t + (4 − 6t)/B⌋ + 1)·⌈4/(3t)⌉ ≤ 24 common columns
  (≤ 24 for t ∈ [4/3, 4], ≤ 16 for t ∈ [2/3, 4/3), ≤ 12 for t ∈ [4/9, 2/3), ≤ 24 for t ∈ [1/4, 4/9)); with Theorem S2, at prime
  bases and s ≥ 2, |X||Y| ≤ 720·b^s whenever X contains such a progression (the director's 144 was right but loose).
  **Proposition A2** (proved; prefix side, any gaps): |Y′| ≤ 4P + 3ΠP/b + (1 + 2P/B)(1 + 4b/(3Π)); for A ≥ 1, a triple of X with
  Π ≥ b^(2/3)/A, P ≤ A·b^(1/3), ΠP ≤ A·b^(4/3) gives, at a prime base with s ≥ 2, |X||Y| ≤ 30·((29/3)A + 2)·b^(s+1/3) (350·b^(s+1/3) at
  A = 1). **Proposition A3** (proved; column side): |X′| ≤ 4(b − 1)P′ + 3Π′P′/B + (1 + 2P′/B)(1 + 4bB/(3Π′)); it gives (MF) only for
  |Y| ≤ C·b^(s−2/3), since Lemma X3 never goes below 8(b − 1). **Proposition I** (proved): if a (W\*) rectangle at e = 1 with two
  columns y < y′ has |X| ≥ (π²/2)·A₀, A₀ = N_x/K + 2√(N_x(9 + 6 ln(pB))) (the two error terms of Theorem S2's second form, K = ⌊B/2⌋),
  then |X| ≤ √2·π²·γ_p·N_x/√q and p^(s−1−v_p(δ)) ≤ c_p·(B/|X|)², with c_p = 2π⁴γ_p²((p − 1)/p)² ≤ 284 for p ≠ 3 and c₃ = 646.3.
  **Corollary I** (proved): under the same hypothesis all columns of Y are congruent modulo p^μ with p^μ ≥ B/(p·c_p·L²),
  L = B/|X|, so |Y| ≤ p·c_p·L². **Theorem L** (proved), as stated: at a prime base with s ≥ 2, any (W\*) rectangle at e = 1, any
  fibres, with |X| ≥ T₀ := max{(π²/2)·A₀, (4c_p²·p³·B³/3)^(1/4)} has |Y| ≤ 2 + 22·p^(1/3)·B/|X|, hence |X||Y| ≤ (60 + 22·p^(1/3))·b^s ≤
  82·b^(s+1/3); by the author's dated note after the referee (checked by it), ⌈2w′⌉ = 1 in step (3), so the constant is 17.3
  (reached at p = 3) and |X||Y| ≤ 77.3·b^(s+1/3). The second part of T₀ is 15.0 to 18.1·p^(3/4)B^(3/4) for p ≠ 3 and
  27.3·p^(3/4)B^(3/4) at p = 3. The pinned parameters, in the corrected sentence: Theorem L covers every rectangle with |X| ≥ T₀
  at the pinned parameters for the pinned prime bases with e = 1 from b = 73 on (61, 67, 71 have e = 0; the first draft's
  "b ≥ 60" is superseded); in the weaker sense of an instance, b = 43 and 53 already qualify. The second form of Theorem S2 on
  which this rests (with q = pB/gcd(3δ, pB) and the constants used here) is stated and proved in `W3/C4-M11.md` §2 for every
  prime, every s ≥ 2 and every δ ≥ 1; the referee reread that section whole for this job.
- **[computed], the profile** (the author's `prof14.c`, exact: every closed rectangle enumerated; m(r) the largest |X| with
  |Y| ≥ r and X meeting at least two fibres, m₁(r) the same over all X), 15 sets. Two-fibre m(2) at s = 2 for p = 7, 11, 13, 17,
  19, 23, 29, 31, 37: 6, 5, 5, 5, 5, 7, 6, 12, 9; at (5, 3), (7, 3), (11, 3): 4, 5, 8; at (5, 4), (7, 4): 4, 6; at (5, 5): 6. In every set
  m(3) ≤ 4 and m(r) ≤ 3 for r ≥ 4; m(6) = 3 at (31, 2) and (37, 2) (at 31 the record triple of C4.15 with its 8 columns) and 2 in
  every other set. One fibre allowed, m₁(2): 15, 18, 27, 12, 24, 33, 30, 62, 70; 13, 35, 78; 26, 83; 100. The largest
  m(r)·r/(B·b^(1/3)) over all sets is 0.256 at (7, 2), reached by a pair of prefixes; in the six last sets at most 0.028. The
  maximum of m(r)·r is always reached by a pair of prefixes with many common columns; one fibre allows larger X. m(2)/b^(1/3)
  lies between 1.9 and 3.8 at s = 2 with no monotone trend; the data do not decide whether m(2) grows (the author's sentence,
  [C]; the referee: right). The referee's own independent profile agrees with the author's at (7, 2), (11, 2), (13, 2), (17, 2),
  (5, 3), (7, 3), (5, 4) in every m(r), m₁(r), the last r and the largest ratio; the other eight sets are the author's alone; the
  author's count of closed rectangles is exactly one higher than the referee's at every common set (unexplained; the referee's
  guess: the top node is counted), which does not touch m(r). The author's brute-force cross-check at six tiny sets was accepted
  by the referee as reported, not rerun.
- **[computed], the other tests.** The referee: Theorem S2's second form at every column pair of 11 prime sets, 0 failures, the
  largest class/bound 0.0202 at (7, 2) (the bound is at least 49 times the true classes at these sizes), no class reaching
  Proposition I's hypothesis, the mutant |X| ≤ N_x/(2√q) failing in 7 of 11 sets; Proposition A1, 0 failures, the largest true
  value 1 against 24, no failing mutant in reach (both say so); Proposition A2, 0 failures, largest true/bound 0.0955, the mutant
  failing in 9 of 11 sets (the author's: 11 of 12). A one-fibre family at p = 2 (x ≡ x₀ mod 32, columns jB/4), checked at s = 6
  to 12 (four equal windows on all of X, |Y(X)| = 4), meets |X| ≥ T₀ only from s = 40, where Y(X) cannot be computed: a check of
  the family, not of Theorem L.
- **What the profile suggests** [J]: at these sizes the two-fibre problem is the pair count, not large X. The referee's opinion:
  "a two-fibre rectangle with |Y| ≥ 2 has |X| ≤ C·b^(1/3)" is not contradicted by anything at prime bases and still looks right
  with C near 4 (m(2) = 12 at p = 31 is 3.8·b^(1/3), a single jump); it is not proved, and the next primes ≡ 1 (mod 3) are where it
  would first fail.
- **What is left at prime bases:** rectangles with C·b^(1/3) < |X| < T₀ that have no good triple on either side (C4.16's
  residue). The referee's opinions, labelled as opinions: a pair count in y of the form C·(√(pB/d) + √(B ln B)) is the right form
  but needs stationary phase, which the line's tools lack [2026-12-25: an elementary pair count is proved in C4.18], and would leave the middle range up to T₀; triples with a larger step
  improve T₀'s constant, not the exponent 3/4.
- **What is open, exactly:** (MF) at prime bases for |X| < T₀ outside the class of Corollary Y3\* [2026-12-25: for the block
  lengths of C4.18's table the size bound is proved for every |X| with constant 1000, see C4.18]; the residue structure in the
  inverse form; and the open list of C4.16 otherwise.
- **Who checked what; slips.** The referee read the report whole in its first state and the new parts of its final state,
  `W3/C4-M11.md` §2 whole, and the audit of C4.14 in part; it read none of the author's files. Slips: the author's first text
  said m(r) = 2 for r ≥ 6 in every set (false at (31, 2), (37, 2); corrected), a shell-quoting slip on ivory dropped two file names
  (restored) and made the shell try to run three output paths (refused; nothing ran), and idle driver shells stood on the M4
  beside its two programs; the referee's draft script had a wait loop, replaced before the start.

## C4.16 Conjecture 4 at e = 1: second differences of the window give two identities at every base and every block length, with no hypothesis on fibres or primality; three prefixes confine their common columns and three columns confine the prefixes (Lemmas Y3, X3); a bound of the wanted shape, |X||Y| ≤ C·b^(s+1/3), for prime-base rectangles whose prefixes contain a tight cluster; no exponent below s + 4/3 in general (ours; written; one author, one referee with its own programs; NEITHER a proof NOR a refutation of conjecture 4; not in Lean) (2026-12-25; author 19:26:57–19:39:46 and 19:51:06–19:53:20 UTC; referee 19:44:00–19:50:01 and 20:23:39–20:25:02 UTC; `W3/C4-M13.md`, files `W3/c4m13/`; referee `W3/C4-M13-REFEREE.md`, files `W3/c4m13-ref/`)

- **Limits first.** Conjecture 4 is open in both directions. (MF) is not proved: the best exponent proved for |X||Y| in general at
  prime bases is still s + 4/3 (Proposition U of C4.14). Corollary Y3\* covers only rectangles whose prefix set has 2⌈b^(1/3)⌉ + 1
  prefixes within C₀·b^(1/3); Theorem S2 leaves an average gap of at least (b − 1)/30 between prefixes, so such a cluster is not
  forced. At composite bases the lemmas hold but give no bound on the size of a rectangle (Theorem S2 is proved at prime bases
  only), except the bound for three columns in arithmetic progression below (a class only). The director's sketch of a general
  bound b^(s+1/2) (and b^(s+7/15)) was NOT proved and stays [J]; the report says where it breaks and the referee agrees. Lemmas Y3
  and X3 say nothing when their clusters overlap, and their counts exceed the trivial bound much earlier (below). Refereed once,
  not audited. Not in Lean.
- **Where it comes from.** The director proposed second differences (the two identities in unreduced form, checked by hand) and a
  sketch of a trade-off; the author proved the identities in a stronger, reduced form, proved the two lemmas and two
  corollaries, and showed where the sketch fails.
- **The statements** (`W3/C4-M13.md` §1–§2, §4–§5), each with the referee's verdict. Setting: e = 1, any b ≥ 2, any s ≥ 1,
  T(x, y) = n³/N, window ⌊T⌋ mod B. **Lemma 1** (proved): (a) a common column y of x, x′ gives T(x′, y) − T(x, y) ∈ Bℤ + (−1, 1); (b)
  on a (W\*) rectangle, T(x, y′) − T(x, y) ∈ c + Bℤ + (−1, 1) with c depending on y, y′ only. **The weights** (β, −P, α) for gaps
  mα, mβ, gcd(α, β) = 1, P = α + β (right; the reduced forms are stronger than the unreduced). **Identity 1** (proved, every base,
  every s): two prefixes x′ = x + d with three common columns of gaps kα, kβ satisfy 3d·k²αβP ∈ bB²ℤ + (−2P·bB, 2P·bB).
  **Identity 2** (proved, every base, every s): three prefixes of a (W\*) rectangle with gaps hα, hβ and two of its columns with
  δ = y′ − y satisfy 3δ·h²αβP ∈ bBℤ + (−2P·b, 2P·b). **Lemma Y3** (proved): for three prefixes with gaps g₁, g₂, h = gcd,
  Q = g₁g₂(g₁ + g₂)/h, Λ = bB/(3Q), w = 2b/(3g₁g₂), every difference δ of two columns on which they have equal windows satisfies
  |δ − jΛ| < w for some integer j ≥ 0, and |Y′| ≤ (⌊(B − 1 + w)/Λ⌋ + 1)·⌈2w⌉ ≤ (3Q/b + 1 + 2(g₁ + g₂)/(hB))·(4b/(3g₁g₂) + 1).
  **Lemma X3** (proved): for three columns with gaps h₁, h₂, k = gcd, Q′ = h₁h₂(h₁ + h₂)/k, Λ′ = bB²/(3Q′), w′ = 2bB/(3h₁h₂), every
  difference d of two prefixes with equal windows at the three satisfies |d − jΛ′| < w′, and |X′| ≤ (⌊((b − 1)B − 1 + w′)/Λ′⌋ +
  1)·⌈2w′⌉ ≤ (3Q′(b − 1)/(bB) + 1 + 2(h₁ + h₂)/(kB))·(4bB/(3h₁h₂) + 1). In the referee's corrected wording: each lemma says nothing
  when (not "exactly when") the clusters overlap (g₁ + g₂ ≥ hB/4, resp. h₁ + h₂ ≥ kB/4); the counts exceed the trivial bound
  already when 3Q ≥ bB (resp. 3Q′ > bB²); and the lattice condition can still bind there (at b = 21 only δ ≡ 0, ±6 mod 49).
  **Corollary X3\*** (proved, every base): if h₁, h₂ ∈ [B^(1/3), 2B^(1/3)] and B ≥ 64, |X′| ≤ (350/3)·b^(1+s/3). **Corollary Y3\***
  (proved): at a prime base with s ≥ 2, a (W\*) rectangle with |Y| ≥ 2 whose X contains 2⌈b^(1/3)⌉ + 1 prefixes in an interval of
  length ℓ ≤ C₀·b^(1/3), ℓ ≤ B/2, has |Y| ≤ ((3/4)C₀³ + 2)·(7/3)·b^(1/3) and |X||Y| ≤ 70·((3/4)C₀³ + 2)·b^(s+1/3) (3500·b^(s+1/3)
  at C₀ = 4), whatever the fibres; the bound on |Y| holds at every base, and primality, s ≥ 2 and |Y| ≥ 2 enter only through
  Theorem S2; every constant is absolute, so Corollary Y3\* is a statement of the form (MF) for its class, also at the pinned
  parameters (s about b/10). **Third differences** (right): mixed differences of order two in both variables vanish identically,
  so they add nothing.
- **Two statements of the referee, checked by the author as a second reader** ([P], two readers, the referee and the author in
  exchanged roles; not separately refereed). *Gap law:* for three columns with common windows on X′, every difference d of two
  prefixes of X′ satisfies d < w′ or d > Λ′ − w′ (both strict); nothing when Λ′ ≤ 2w′. *Three columns in arithmetic progression:*
  y, y + k, y + 2k with B/4 ≤ k² ≤ 4B give |X′| ≤ 24·(16b/3 + 1) = 128b + 24 ≤ 140·b at every base b ≥ 2 and every s ≥ 1 (empty
  for B ≤ 3); so a rectangle whose Y contains such a progression has |X||Y| ≤ 140·b^(s+1): exponent s + 1 for that class only, at
  every base, a first bound below the trivial one at composite bases for that class (the referee's first constant 165·b is
  superseded). Lemma X3's bound is always above 8(b − 1) − 8/B, so Lemma X3 alone cannot reach (MF) when Y is dense. The
  author's run `ap13.c` (every such column triple at 14 sets with B ≤ 169): 0 failures, largest true |X′| = 11 at (12, 2).
- **[computed].** The author's tests (`id13.c`, 15 sets, b = 2 to 30, s = 1, 2, 3, 6): 0 failures of the four statements, largest
  true/bound 0.25, the mutants fail (Lemma X3 not run by the author where B > 125). The referee's own programs from the pinned
  definition (`id3.c`, `fam13.c`): 20 sets, prime and composite bases, s = 1 to 8, seven of them with B > 125 (up to B = 625): 0
  failures of Identities 1 and 2, Lemma Y3, Lemma X3 over every triple of columns (up to 40,495,000 triples in a set), Corollary
  Y3\*'s bound on |Y| (6,729 cases) and Corollary X3\* (166,759 cases). Sharpness: Lemma Y3 largest true/bound 0.231 at (7, 1);
  Lemma X3 0.500 at (12, 2), (6, 3), (21, 2), (24, 2), each at columns 0, B/k, 2B/k (a progression through the column 0, a class
  inside one fibre), so the author's "at most 0.25" holds for the author's sets (B ≤ 125) only; the two corollaries are far from
  sharp (at most 0.026 and 0.002). The family checks by program: b = 21, s = 2: the triple 442, 460, 505 has exactly the common
  columns 147, 294 (Lemma Y3's bound 809); b = 24, s = 2: the largest class with equal windows at 64, 192, 320 has 82 prefixes
  (Lemma X3's bound 328). Mutants: Identity 1 with half the interval fails in every set, Identity 2 in 15 of 20; the referee's
  own mutants of Lemmas Y3 and X3 (w halved) fail nowhere and are reported by it as non-failing, while the author's one-cluster
  mutants fail in the author's runs. The leg-12 record triples make Lemma Y3 vacuous (their gaps are too large).
- **Where the sketch breaks** (the report's §3, the referee: "fair"): on the X side a good triple needs a cluster (Corollary
  Y3\*'s case), and consecutive triples with gaps of order b give a useless bound; on the Y side the pigeonhole controls the span
  and the smallest gap but not the product h₁h₂, and the author's optimisation gives only 5s/3 + 1/2 [J]; X in an interval of
  length C·B is not proved, since Identity 1 still wraps.
- **What is left at prime bases, s ≥ 2** (the referee's exact form, which the author's note accepts; the author's own list is
  sufficient, not complete): |Y| > C·b^(1/3), |X| > C·b^(s+1/3)/|Y|, every triple of X has Lemma Y3's count at least |Y|, and every
  triple of Y has Lemma X3's count at least |X|.
- **Opinions of the referee, labelled as opinions:** dense Y does not reach (MF) by these lemmas (Lemma X3 never gives less than
  about 8(b − 1)); the hard region includes dense Y with |X| between b^(1/3) and 8b; leg 14 should aim at |X| ≤ C·b^(s+1/3)/|Y| for
  two-fibre rectangles by a two-dimensional exponential sum, or at the pure third difference in y for the number of runs of a pair.
- **What is open, exactly:** (MF) at prime bases outside the class of Corollary Y3\* [2026-12-25: also proved for every rectangle with
  |X| ≥ T₀, see C4.17]; any bound below the trivial one at composite
  bases beyond the class of three columns in arithmetic progression; from C4.15: (NF′) (in doubt), the trade-off statement (an
  aim), the pair count; from C4.14: (MFp), (F0), composite bases and s = 1 at e = 1, the second family, (MC′), a bound uniform in t
  for columns in (B/t)ℤ.
- **Who checked what; slips.** The referee read the report whole and neither the director's lead nor the author's files, and
  read the author's five dated notes afterwards (right). Slips: the author's first run used the unreduced forms (outputs kept in
  `W3/c4m13/unreduced/`, that version of the source overwritten); the referee's Y3 and X3 mutants do not fail (it names this).

## C4.15 Conjecture 4 at e = 1, prime bases: three prefixes meeting two fibres can share 8 columns at p = 31 and at least 24 at p = 613, so (NF) holds with no small absolute constant and (NF′) is in doubt; the exact criterion for a common column at a rational column (Lemma H) and a cap for runs (Lemma RUN); no theorem about (MF) (ours; written; one author, one referee with its own programs; NEITHER a proof NOR a refutation of conjecture 4; not in Lean) (2026-12-25; author 16:01–16:14, 17:35–17:46 and 18:34–18:36 UTC; referee 17:48–17:54, 18:10–18:11 and 18:34–18:35 UTC; `W3/C4-M12.md`, files `W3/c4m12/`; referee `W3/C4-M12-REFEREE.md`, files `W3/c4m12-ref/`)

- **Limits first.** Conjecture 4 is open in both directions. This leg proves nothing about (MF): it proves lemmas and finds data.
  (NF′) is neither proved nor refuted: no family of triples is constructed, and the growth law is not known (the data fit the
  exponents 1/3 and 1/2 about equally well; the referee: "The data do not decide between the exponents 1/3 and 1/2"). The count
  b^((s+1)/6) is a heuristic of the director's, [J], not decided by the referee's small data at s = 3 and 4 (near it at
  p ≡ 1 (mod 3), below it at p ≡ 2 (mod 3); the primes are too small). The search values are
  LOWER bounds from a search with fixed parameters (differences up to p², three centres B/2, B/3, 2B/3); 0 at p = 509 means not
  found. Exhaustive values exist only at s = 2 for p ≤ 47 and for a few small sets at s = 3 and 4. The lemmas are refereed once
  and not audited. No rectangle found exceeds 30·b^(s+1/3). Not in Lean.
- **Where it comes from.** The director asked for the weakest statement that still gives (MF) after Theorem S2 and for the run
  structure of the common columns of a pair. Of the director's leads, the run cap held with a correction (a gap case); the centre
  lead (runs of order p^(1/3) for prefixes near pB/2) is not supported by the data; the first heuristics (3.6·p^(2/7), then
  p^(1/6)) are superseded; and the reading that the records sit at rational columns held and became Lemma H.
- **The statements** (`W3/C4-M12.md` §2, §3, §5), each with the referee's verdict. **Corollary NF′** (proved): with (NF′) "there
  is an absolute c such that, at a prime base with s ≥ 2, every triple of valid prefixes meeting two fibres has at most c·b^(1/3)
  common columns", every (W\*) rectangle at e = 1 meeting two fibres with |X|, |Y| ≥ 2 has |X||Y| ≤ max(2|Y|, 30c·b^(s+1/3)).
  **Lemma A12** (proved; integer identities): the phases of the three pairs of a triple add exactly, cube terms included.
  **Lemma RUN** (proved with the cap +2): for valid x < x′, d = x′ − x, and an integer q ≥ 1 with 6dq² + 4pB < pB², if y, y + q, …,
  y + (L − 1)q are all common columns of x and x′ (a run: consecutive terms of one progression), the values r(y + jq) are those of
  one quadratic with leading coefficient 3dq² and L ≤ max(2, 2√(2pB/(3dq²)) + 2); the sharper +1 the author's tests checked is
  tested, not proved (it can fail only in the gap case); the lemma does not bound the number of runs. **Lemma C12** (proved; its
  consequences [J]). **Lemma H** (proved; every s, B ≥ 3, no fibre hypothesis, and p ∤ t is not needed): at a rational column
  y = (kB + ε)/t, with u = tx + k, n′³/N − n³/N = (u′³ − u³)·B/(t³p) + 3d(2u + td)·ε/(t²p) + 3d·ε²/(t²pB); writing it as LB + δ
  with −B/2 ≤ δ < B/2, y is a common column of x and x′ if and only if 0 ≤ {n³/N} + δ < 1. **Corollary H** (proved for every t,
  with the clause (u′³ − u³)/(t²p) ≡ KkB (mod t)): on aligned pairs δ ≡ Rε/(t²p) + 3dε²/(t²pB) (mod B). **Corollary NF_k**
  (proved): (NF_k), "at a prime base with s ≥ 2, every k valid prefixes meeting two fibres have at most c·b^(1/3) common
  columns", implies that every (W\*) rectangle at e = 1 meeting two fibres with |X|, |Y| ≥ 2 has |X||Y| ≤ max((k − 1)·b^s,
  30c·b^(s+1/3)). The referee's sentence on the pinned parameters: "(NF_(s+2)) would give (MF) only with a constant depending on
  s, which (M) does not allow at the pinned parameters (s ≈ b/10)." The claim on p ≡ 1 (mod 3) holds only for Corollary H's
  aligned pairs: common columns of two-fibre triples do not need it (p = 29, 41, 47 have 5, 4 and 5).
- **[computed].** Exhaustive maxima of the common columns of a triple meeting two fibres at s = 2: 3, 3, 3, 4, 5, 3, 5, 8, 7, 4, 8 at
  p = 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43 (two independent programs agree at p = 7, 19, 23, 29, 31, 37, 41, 43, the
  author's sets; the values at p = 11, 13, 17 are the referee's alone), and 5 at p = 47 (the referee's alone: the author's run was cut by its time limit; prefixes 3953,
  5237, 10212, columns 1075, 1076, 1077, 1079, 1080). The record triples: p = 31, (6826, 7038, 7540), columns 475 to 482; p = 37,
  (48633, 48926, 49625), columns 909 to 915; p = 43, (5507, 6081, 6449), columns 919 and 921 to 927. Lower bounds by the author's
  targeted search, every triple verified from the definition: 8, 7, 8, 8, 10, 14, 11, 14, 20, none found, 24 at p = 31, 37, 43, 61,
  97, 151, 211, 307, 409, 509, 613; the triples at 409 (20 columns) and 613 (24 columns, all within 30 of 2B/3) recomputed by the
  referee in exact arithmetic. At s = 3 and 4 the referee's exact maxima: 3, 4, 3, 4 at p = 5, 7, 11, 13 (s = 3; 3, 4, 3 at
  p = 5, 7, 11 equal the author's) and 3, 5 at p = 5, 7 (s = 4); the referee's reading, labelled as its reading: at p ≡ 1 (mod 3),
  where the aligned pairs of Corollary H exist, the values sit near b^((s+1)/6), at p ≡ 2 (mod 3) they stay at 3, and these
  primes are too small to decide the exponent. Pairs across fibres (the author's, [C]): the largest number of common columns over
  √B is 1.71, 1.39, 1.32, 1.36, 1.43 at p = 7, 13, 19, 31, 37 (the last two with bounded differences), and the longest run is 24 at
  p = 31 and 28 at p = 37. Tests: Lemma H and Corollary H by the referee at t = 2 to 5 (up to 4.2·10⁸ cases per set) and by the
  author, Lemma RUN by both, Lemma C12 by the author: 0 failures, and every mutant fails.
- **What this does to (NF).** C4.12 recorded at most 5 common columns in every exhaustive set reached, and C4.14 said that (MF) at
  prime bases rests on (NF) with an absolute c₀. Now: 8 at p = 31 (exhaustive) and at least 24 at p = 613; an absolute c₀ would
  have to be at least 24, the lower bounds are still rising, and it is not proved that the number is unbounded. (NF′) (at most
  c·b^(1/3)) still suffices by Corollary NF′ and needs c ≥ 2.83 at p = 613.
- **Not proved, to be said as such:** the number of runs of a pair (so neither the pair count nor (NF′)); a family against (NF′)
  (the two obstacles the author names: the distribution of a cubic form modulo tpB and the control of {n³/N} along a run; the
  choice R = 0 forces one fibre at t = 2); the count b^((s+1)/6) [J].
- **Opinions of the referee, labelled as opinions:** the count is a plausible existence heuristic, to be tested at s ≥ 3; the line
  should aim at a bound |X| ≤ C·b^(s+1/3)/|Y| for rectangles meeting two fibres, by Lemma H and Lemma RUN and a two-dimensional form
  of Theorem S2.
- **What is open, exactly:** (NF′) (in doubt); the trade-off statement above (not proved, an aim) [2026-12-25: for rectangles whose prefixes contain a tight cluster the bound b^(s+1/3) is proved, see C4.16; in general
  the exponent s + 4/3 stands]; the pair count; and from C4.14:
  (MFp), (F0), composite bases and s = 1 at e = 1, the second family, (MC′), a bound uniform in t for columns in (B/t)ℤ.
- **Who checked what; slips.** The referee read `W3/C4-M12.md` whole, compared the five dated notes in `W3/C4-M11.md` against the
  public commit, and read none of the author's files. The author's seven dated notes of 18:35 UTC in `W3/C4-M12.md` came after the
  referee's report and were not seen by it; they repeat its findings. Slips: the author looked at its runs early, ran more processes
  than allowed for a while, computed a nine-point fit on ivory, had a first test run that tested no column (rerun), and a first
  version of one program that took the largest rectangle over |Y| ≥ 1; the referee looked once early.

## F12S.23 Conjecture 12 in Lean, integration INT13: rounds 13, 14 and 15 integrated; `conj12_of_remaining20`, 11 hypotheses; audited (independent rebuild from empty, own statement comparison at the level of kernel terms, second kernel on the WHOLE integrated tree): VERIFIED WITH RESERVATIONS. A Lean check of the ASSEMBLY from the hypotheses; NOT a Lean proof of conjecture 12. (2026-12-25; builder 01:42–05:35 UTC; audit run of record 05:53:40–10:06:52 UTC, second kernel 10:06:52–17:10:10 UTC, final verdict 17:26 UTC; eventeo; `F12S/conj12s/AUDIT-INT13.md` (§0 and §11), `F12S/conj12s/NOTES-INT13.md`; the auditor's evidence folder is not published)

- **Limits first.** Not a Lean proof of conjecture 12: the 11 hypotheses are assumed, not proved, in Lean. The result rests on the
  round audits (`AUDIT-R6.md` … `AUDIT-R15.md`) for the mathematics of each discharged field, on Mathlib and the conjectures' author's
  package at the pinned revision (trusted, not audited here), on the Lean 4.36.0 kernel with its GMP arithmetic, and on nanoda.
  **Not covered** (the report's list): the truth of the 11 hypotheses; the proof bodies of rounds 13 to 15 beyond kernel acceptance;
  the faithfulness of the round Lean to the written texts; the generators of rounds 13 to 15 (not run); `autoImplicit`-off
  elaboration of the round files; whether the 45 merged equation lemmas have equal values (immaterial for theorems by proof
  irrelevance).
- **What it is.** The final theorem `F12S.conj12_of_remaining20 : F12S.Remaining20 → Niceness.conj12` (closed, one binder; axioms
  exactly [propext, Classical.choice, Quot.sound]). `Remaining20` has exactly 11 fields, each Expr-identical to the field of its name in
  `Remaining11` … `Remaining18`: `c12_1`, `c12_9`, `c12_44`, `c12_15E`, `c12_16`, `c12_13`, `c12_64`, `c12_65o`, `c12_67`, `c12_68`, `c12_35`.
  The two new discharges are exactly the audited stand-alone theorems: `c12_40 := F12S.R13.c12_40_R13 : Field40` (F12S.20) and
  `c12_41 := F12S.R14.c12_41_R15 : Field41`, which is `c12_41_of_halves c12_41a_R14 c12_41b_R15` (F12S.21, F12S.22); `Field40` and
  `Field41` are Expr-identical to the fields they fill. In Lean, audited and integrated: eight hypotheses proved (`c12_69`, `c12_55s`,
  `c12_62`, `c12_32`, `c12_34`, `c12_39`, `c12_40`, `c12_41`) and one DERIVED (`c12_63i`, from `c12_67` and `c12_68`, which remain
  hypotheses).
- **The 18 changed round-14 files.** The round-14 files published inside the package differ from the files the round-14 audit checked
  by the namespace lines only (the 16 run files gained `namespace R14Runs6` … `end R14Runs6`, the 2 glue files `open R14Runs6`;
  Lean's import rule had rejected two rounds' theorems of equal name and different type), and the integration audit compared them at
  byte and term level: nothing else differs, and all 296 run theorems have Expr-identical types to the round-14 audit's compiled
  modules.
- **The builds.** The builder's three incremental runs on 2026-12-25: 01:42:25–04:00:31 UTC (376 modules of rounds 13 and 14 and
  `Remaining19`, status 0), 05:06:15–05:12:45 UTC (round 15's 36 modules exit 0, then `Remaining20` exit 1 on the duplicate names,
  status 1) and, after the repair, 05:25:21–05:35:08 UTC (27 modules, status 0). The audit's run of record: 1,510 of 1,510 modules
  from empty in its own folder, 05:53:40 to 10:04:40 UTC (4 h 11 min), each exit 0, no error and no sorry; the 23 axiom checks OK
  (`CheckAll`: 181 lines, 173 exactly the three, 5 a proper subset, 3 none); the sources unchanged after the run; the heaviest
  compile `MixedLedger` (9.40 GiB peak). Against the INT12-audited snapshot: 1,311 files identical, 8 changed (each diff read whole),
  491 new, 0 gone.
- **The second kernel, verbatim: "Checked 95755 declarations with no errors"** (nanoda, one thread, exit 0, ended 17:10:10 UTC, wall
  25,398.7 s, peak 4,101 MiB); it printed the final theorem, the structure and only the three axioms. The export: 1,026,616,574 bytes,
  19,219,708 lines, sha256 d8679a45309650564effac0437951d0db4a195ece60039f25948d7133efab319; **this sha256 was read after the run,
  not recorded before** (the auditor's own statement); the driver wrote the file from the run of record one second before its END
  line with "sources-after OK". Against INT12's 74,264: the 21,491 more are the closures of rounds 13 to 15; neither Lean's kernel
  nor the builder gives a count to compare.
- **The reservations that stand** (the report's 1 to 6): (1) the 18 round-14 files above, a recorded and harmless deviation from the
  audited bytes; (2) the builder's rebuild recipe was wrong (`B11_BMEM=2000M`; in the audit's from-empty build 57 light modules used
  more than 2,000 MB; the working setting is 3000M; corrected by the builder in dated notes after the audit); (3) 46 constant names
  declared in two to four modules, merged by Lean's import rule (45 generated equation lemmas, one hand-written `lenN_eq` with
  Expr-identical types), no consequence; (4) what is carried from the round audits and not re-judged (round 13: R1, R2; round 14: R1;
  round 15: R1–R3; rounds 11 and 12: raised limits, round 12's false frozen K1 `count2`, not used); (5) remarks on the package README
  (a stale lane description, an incomplete axioms paragraph, a line break), none saying more than is checked; (6) `autoImplicit`
  is not applied by the bare-`lean` build (the two new structure files elaborated with it off, the 415 round files not). The
  reservation on the second kernel is closed (§11).
- **The audit's sentence for the record:** "The integration of rounds 13 to 15 — `conj12_of_remaining20`, conjecture 12's statement
  from 11 named hypotheses — was rebuilt from empty by an independent audit and verified with reservations, and a second kernel
  (nanoda) re-checked its closure of 95,755 declarations with no errors and only the three standard axioms; it is a Lean check of the
  assembly from those hypotheses and must not be called a Lean proof of conjecture 12."
- **After the audit's run, measured by the director (not audited):** the builder changed three documentation files (the package
  `README.md` through its generator, `NOTES-INT13.md`, `F12S/conj12s/int-tools/gen_readme13.py`); the director compared the tree with the auditor's
  pinned list: 1,578 of 1,578 files identical (the three documentation files are not in that list); the only files modified since the
  audit's run began are those three and `AUDIT-INT13.md`; the README is byte-identical to its generator's output; the director read
  every changed README sentence and changed one clause (reservation 5's summary: the corrections were made by the builder after the
  audit and read by the coordinator, not by the auditor). The driver `F12S/conj12s/int-tools/build11.py` was not edited. The auditor's last
  session was 38 seconds on an 850-byte log: a short job.
- **The published package** is the tree audited in INT13, snapshotted by the recorder (1,810 files; every row of
  `F12S/conj12s/int-tools/MANIFEST-INT13.tsv` and of the auditor's pinned list matches). It is a Lean check of the assembly of the written proof of
  conjecture 12 from 11 hypotheses, not a Lean proof of conjecture 12.

## C4.14 Conjecture 4 at e = 1, prime bases: every (W\*) rectangle with two columns has at most 30·b^s prefixes (Theorem S2, by a Fejér majorant and one Weyl differencing); so (S2p) holds and (MF) at prime bases, s ≥ 2, follows from (NF) alone; unconditionally only |X||Y| ≤ 124.2·b^(s+4/3) (ours; written; one author, one referee with its own programs, Theorem S2 audited by a new reader; NEITHER a proof NOR a refutation of conjecture 4; not in Lean) (2026-12-25; author 15:16–15:26 UTC, referee 15:29–15:33 and 15:49–15:50 UTC, audit 15:49–15:54 UTC; `W3/C4-M11.md`, files `W3/c4m11/`; referee `W3/C4-M11-REFEREE.md`, files `W3/c4m11-ref/`; audit `W3/C4-M11-AUDIT.md`, files `W3/c4m11-aud/`)

- **Limits first.** Conjecture 4 is open in both directions. (MF) is NOT proved at any base: at prime bases it now rests on (NF)
  (an absolute bound for the common columns of a triple of prefixes meeting two fibres), which is open and for which the data
  give at most 5 in the ranges of C4.12 [2026-12-25: 8 at p = 31 and at least 24 at p = 613, see C4.15; (NF′) with c·b^(1/3) still suffices and is in doubt]. The unconditional bound for whole rectangles at prime bases (Proposition U) has the
  exponent s + 4/3, a full power of b above the conjectured s + 1/3. The count does not reach the columns of a pair of prefixes
  (the author's statement: the complete-block lemma fails there); the remarks on three columns and on composite bases are [J]
  or opinion, not proved. Theorem S2 is for prime bases, s ≥ 2, e = 1 only. Corollary MF-NF and Proposition U rest on the
  earlier theorems of this line (Proposition R9, Theorem F1 (a), Theorem C2′), each refereed once and never audited as a chain:
  the audit of this round covers Theorem S2 and Corollary S2p only. Not in Lean.
- **Where it comes from.** The author had written in `W3/C4-M9.md` that it could not bound the two-column count because its
  chain works class by class; the director's lead (count directly: the phase of Lemma 2C in an arc of length 2/B, a Fejér or
  Selberg majorant, Weyl differencing, and no logarithm on the main term because the leading denominator is a prime power)
  held, with one correction at p = 3.
- **The statements** (`W3/C4-M11.md` §2, §3), each with the referee's verdict. **Step 1** (proved; the referee's integer form,
  derived from the window's definition without Lemma 2C): for two columns y < y′ of a (W\*) rectangle, δ = y′ − y, σ = y + y′,
  g(x) = 3δx(Bx + σ) modulo pB² lies in 2pB − 1 consecutive residues for all x ∈ X. **Step 2** (proved): the Fejér kernel F_K is
  ≥ 0 and ≥ 4K/π² for ‖θ‖ ≤ 1/(2K), K = ⌊B/2⌋. **Lemma W2 with Lemma Q** (proved): |S_h|² ≤ 2N_x²/q′_h + N_x(9 + 6 ln(pB)).
  **Lemma G** (proved): Σ_{h≤H} √gcd(2h, q) ≤ γ_p·H for q a power of p, γ_p = 1 + p^(−1/2) (p odd), 1 + √2 (p = 2). **Theorem S2**
  (proved), the referee's sentence: "at a prime base b = p with s ≥ 2, every (W\*) rectangle at e = 1 with two columns y < y′ has
  |X| ≤ (π²/4)(N_x/K + 2√2·γ_p·N_x/√q + 2√(N_x(9 + 6 ln pB))) ≤ 29.23·b^s ≤ 30·b^s. Here q = pB/gcd(3δ, pB), N_x = (p − 1)B,
  K = ⌊B/2⌋, and there is no hypothesis on fibres." [2026-12-25: the second form is used in C4.17 for an inverse statement and Theorem L.] [2026-12-26: a form without the logarithm, with a smaller main coefficient, is Theorem S2′ of C4.19] The three uniform cases: 26.24 (p = 2), 29.23 (p = 3), 26.21 (p ≥ 5); the best
  uniform constant of this argument is 29.23. The main term is of order p^((s+1+v)/2), v = v_p(δ) (p ≠ 3), so only v = s − 1
  reaches b^s; at p = 3, q = 3^(s−v) (the factor 3 of 3δ costs a constant). **Corollary S2p** (proved): (S2p) holds, with b^s in
  place of b^(s+1/3). **Corollary MF-NF** (proved): at a prime base with s ≥ 2, if every triple of valid prefixes meeting two
  fibres has at most c₀ common columns, every (W\*) rectangle at e = 1 with |X|, |Y| ≥ 2 meeting two fibres has |X||Y| ≤
  max(2|Y|, 30c₀·b^s), and every such rectangle has |X||Y| ≤ max(2|Y|, 30c₀·b^s, 6|Y| + (102 + 264.6·b^(1/3))·b^s) ≤ (2 + 30c₀ +
  102 + 264.6·b^(1/3))·b^s (the referee: the last form needs c₀ ≥ 2/15). **Lemma V** and **Proposition U** (proved; a partial
  result): at a prime base with s ≥ 2 and |Y| ≥ 2, |X||Y| ≤ min(30|Y|, 2p|Y|/b^s + 34p + 88.2·p^(4/3))·b^s ≤ 124.2·b^(s+4/3).
- **The audit of Theorem S2** (`W3/C4-M11-AUDIT.md`; a reader that wrote none of the line): **verdict PROVED as stated**; no gap,
  no statement used outside its hypotheses, no counterexample; every statement of its list proved as stated (Step 1 the same
  polynomial, modulus, arc and range as the report's and as Lemma 2C; Steps 2–4; both forms; the three uniform constants with
  their monotonicity; Corollary S2p). **One citation slip, not a gap:** the report cites "Lemma 2C of [M9]"; Lemma 2C is in
  `W3/C4-M8.md` §5. Its sentence for the record: "at a prime base p with s ≥ 2 and e = 1, every rectangle X × Y on which the cube
  window depends on the column alone ((W\*)), and which has at least two columns, has |X| ≤ 30·p^s." It must not say that this
  bounds |X|·|Y|, that it settles (M) or (MF), or anything about conjecture 4, composite bases, or s = 1. Its own test, from the
  definitions, exhaustive over every pair of columns and every valid x at 24 prime sets (p = 2, s = 2 to 10; p = 3, s = 2 to 6;
  p = 5, s = 2 to 4; p = 7, s = 2, 3; p = 11 to 23 at s = 2): the largest joint window class never exceeds either form (largest
  ratio 0.025) and equals the referee's "true largest two-column |X|" in all 23 common sets; Step 1 exact in every case; the
  arc shortened to half fails in every set. From the session's log (measured by the director): a short audit of a short proof
  (15:49:22 to 15:53:43 UTC, 26 tool results); its verdicts were written (15:52:44) before it opened the referee's report
  (15:53:13); its statement that it derived Step 1 before reading the author's is its statement, not confirmed by the log.
  Coverage: `W3/C4-M11.md` and the setting read whole, `W3/C4-Q.md` §1 only, Lemma 0 of `W3/C4-M.md` found by search,
  `W3/C4-M8.md` §5 only. Scope: Theorem S2 and Corollary S2p.
- **[computed], the referee's:** the exact two-column count S₂ for every pair of columns at 23 prime sets (p = 2, s = 2 to 9;
  p = 3, s = 2 to 6; p = 5, s = 2 to 4; p = 7, s = 2, 3; p = 11 to 23 at s = 2): 0 failures of Theorem S2, S₂ ≤ (4/3)·b^s, largest
  count/bound 0.0913 (p = 3, s = 6); S₂ reaches the order b^s exactly at v = s − 1 (0.5·b^s at p = 2, 4/3·b^s at p = 3, 0.8 to
  1.12·b^s at p ≥ 5) and falls by about √p per step down in v; the true largest rectangle with two columns is at most
  0.333·b^s, of order b^s only at p = 2 and 3, where it uses the column 0 and so lies in one fibre. The Weyl sums against
  Lemma W2 at 11 sets: 0 failures, largest ratio 0.44. Mutants fail where they should, except Theorem S2 without its error term,
  which does not fail in range (reported as such). The author's tests: 19 prime sets, 0 failures, largest S₂/bound 0.085.
- **Not proved, to be said as such:** the pair count (data: about √B); the two-phase reading for three columns [J]; composite
  bases ([J] of the author, and the referee's opinion, labelled as an opinion: Steps 1 to 3 do not use that b is prime; the same
  count covers the pairs of columns with gcd(3δ, bB) up to about B/b and leaves out exactly the pairs of the two families of
  C4.13).
- **What is open, exactly:** (NF) with an absolute c₀ (now the only statement between the line and (MF) at prime bases with
  s ≥ 2) [2026-12-25: 8 at p = 31 and at least 24 at p = 613, see C4.15; (NF′) with c·b^(1/3) still suffices and is in doubt]; (MFp); (F0); the pair count; composite bases and s = 1 at e = 1; from C4.13: the second family, (MC′), a bound uniform
  in t for columns in (B/t)ℤ. **(S2p) leaves the list: proved.**
- **Who checked what; slips.** The referee read `W3/C4-M11.md` whole, compared the seven dated notes (four subjects) in
  `W3/C4-M10.md` by diff, and read none of the author's files. Slips: the author looked at its run once before its written
  due time, which had been estimated much too long; the referee reports one non-failing mutant and no other slip; the auditor
  looked at its run 17 seconds after the start, and one copy failed on a quoting error and was redone.

## C4.13 Conjecture 4 at e = 1: the rectangles on the columns B/3 and 2B/3 that meet several fibres, derived and proved (Lemma T, Lemma F3a, Theorem F3: size (4/3)·2^(ℓ−1)·(1 − 1/b)·b^s in 2^ℓ fibres); a necessary condition for three columns in (B/t)ℤ (Lemma T3); in an exact search over columns in (B/t)ℤ nothing beats this family or comes near b^(s+1/3); (MF) is NOT proved and its constant is at least 0.46027 (ours; written; one author, one referee with its own programs; NEITHER a proof NOR a refutation of conjecture 4; not in Lean) (2026-12-25; author 13:26–13:44 UTC, referee 13:46–13:52 and 14:18–14:19 UTC; `W3/C4-M10.md`, files `W3/c4m10/`; referee `W3/C4-M10-REFEREE.md`, files `W3/c4m10-ref/`)

- **Limits first.** Conjecture 4 is open in both directions. (MF) is not proved at any base. What is proved concerns the two
  exact columns B/3, 2B/3 (Theorem F3), a necessary condition for three columns in (B/t)ℤ (Lemma T3, which by the author's own
  sentence does not bound |X| uniformly in t), and prime bases (no column shared across fibres is a multiple of B/t with
  t < √B). Theorem F3 (d), the maximality for these two columns, is proved only for B ≥ 27b: at b = 21, s = 2 it is data. That
  Y(X₀) has exactly two columns is data, not proved and not claimed. **"Nothing beats the family" is [computed]:** an exact
  search over rectangles whose columns ALL lie in (B/t)ℤ, for t ≤ T dividing B (T from 12 to 48 by base), at 20 sets (s = 2
  for b = 6 to 168, s = 3 for b = 12, 24); rectangles with a column outside (B/t)ℤ are not in this search (for those the
  exhaustive enumerations of C4.12 stand, with their ranges). The second family is not derived. The counts labelled [J] in §4 of
  the report are not proved. Every "falls with b" is a statement about the range computed, except the family's ratio, which
  is proved to tend to 0.
- **Where it comes from.** The family is the referee's finding of C4.12; the director's lead (at y = kB/3 the number is
  (B/3)(3x + k), so the window depends on (3x + k)³ modulo 27b; primitive cube roots of unity modulo a prime ≡ 1 (mod 3)) and
  its prediction of about 2.66·b^s at b = 273 were checked by the author and independently by the referee: 99,008 × 2 =
  2.6569·b^s from all windows, four fibres.
- **The statements** (`W3/C4-M10.md` §2, §4, §5), each with the referee's verdict. **Lemma T** (proved; t | B, 0 ≤ k < t, every
  s ≥ 1): "w(x, kB/t) = ⌊B·((tx + k)³ mod t³b)/(t³b)⌋; equal windows ⇔ equal residues when B ≥ t³b". **Lemma F3a** (proved):
  for valid x, x′, the congruences (3x′ + 1)³ ≡ (3x + 1)³ and (3x′ + 2)³ ≡ (3x + 2)³ (mod 27b), b = 3^a·m, 3 ∤ m, hold if and
  only if (i) x′ ≡ x (mod 3^(a+1)), and (ii) for every p^e ∥ m: x′ ≡ x (mod p^e), or p ≡ 1 (mod 3), u² + u + 1 ≡ 0 (mod p^e) with
  u = 3x + 1, and x′ ≡ −1 − x (mod p^e). **Theorem F3** (3 | b, s ≥ 2, ℓ ≥ 1 primes ≡ 1 (mod 3) dividing b; x₀ with 3x₀ + 1 a
  primitive cube root of unity modulo every such p^e; X₀ the valid x with x ≡ x₀ (mod 3^(a+1)), x ≡ x₀ at the other p^e ∥ m,
  and x ≡ x₀ or −1 − x₀ at those p^e): (a) X₀ × {B/3, 2B/3} is a (W\*) rectangle; (b) X₀ is exactly 2^ℓ classes mod 3b, meeting
  2^ℓ classes mod b and 2^ℓ fibres; (c) |X₀||Y| = (4/3)·2^(ℓ−1)·(1 − 1/b)·b^s exactly; (d) for B ≥ 27b only, every X with these two
  columns lies in a set of this form, so X₀ is the largest (proved; (a)–(c) confirmed from the windows at b = 21, 39, 42, 63,
  147, 273). Which bases: exactly those with 3 | b and a prime factor ≡ 1 (mod 3); powers of 3 do not matter, and p^e with
  e ≥ 2 counts once. The ratio to b^(s+1/3) has supremum 0.46027 (b = 21, every s) and tends to 0 along the family; **(MF)
  needs C ≥ 0.46027** (the referee: the argument gives 0.46027; the author wrote 0.4602). **Lemma T3** (proved; a harmless
  sign slip): with three columns k_iB/t in Y and B ≥ t³b, t²b | 3Π(x′ − x), Π = (k₂ − k₁)(k₃ − k₂)(k₃ − k₁); so X lies in one
  class modulo t²b/gcd(t²b, 3Π), and meeting two fibres needs a prime p | b with v_p(3Π) > 2v_p(t); it does not bound |X|
  uniformly in t. **At prime bases** (proved, from Lemma X of C4.12): no column shared across fibres is a multiple of B/t with
  t < √B.
- **[computed], the referee's exact search** (the record; `col4.c`): the t = 3 family is the largest rectangle wherever it
  exists (b = 21, 42, 84, 168 in the search; 1.270 to 1.325·b^s); with four or more columns the largest is a second family on
  the columns (B/9)·{1, 3, 5, 7} at every base with 12 | b (about 0.57 to 0.59·b^s when 24 | b, about 0.27 to 0.29·b^s
  otherwise; 82 × 4 at b = 24 is exhaustively the largest for t ≤ 36); at b = 168 both families, and no combination larger; a
  two-column rectangle at b = 96 in 8 fibres (2703 × 2, 0.587·b^s); the largest ratio to b^(s+1/3) in the whole search is
  0.4603 at b = 21; with four or more columns the ratio falls with b (0.197 at b = 24 to 0.107 at b = 168). Not covered: t > T
  at each base. The author's own data: Theorem F3's size by residues at 14 family bases up to b = 160797 = 3·7·13·19·31 (ℓ = 4:
  10.67·b^s, 0.196·b^(s+1/3)); columns near B/3 carry nothing (one column moved by 1 at b = 21 drops the group from 280 to 7 or
  8; with 3 ∤ b at most 5).
- **False as stated:** the author's (MC) ("there are absolute c₁, T such that every (W\*) rectangle at e = 1 meeting two
  fibres with |X| ≥ c₁ has all its columns in (B/t)ℤ for some t ≤ T"): b = 14 with {45, 98}, b = 21 with {1, 294}; the
  referee's groups are one larger than the author's (15 × 2 and 16 × 2). (MC′), the size-restricted form ("every such
  rectangle with |X||Y| ≥ c₂·b^s has all its columns in (B/t)ℤ for some t ≤ T"), is an unproved statement; data: with
  c₂ = 0.16, T = 12 it fits b = 12, 14, 15, 18, 20, 21 (s = 2), the largest exception-carrying rectangle being 0.153·b^s.
- **What is open, exactly:** as in C4.12 ((MF); (NF) with an absolute c₀; (S2p) [2026-12-25: proved, C4.14]; (MFp); (F0); composite bases [2026-12-26: for long blocks at bases with at most two distinct prime factors up to 10⁸, see C4.20] and s = 1), and
  now: a derivation of the second family; whether Y(X₀) is exactly two columns; (MC′); a bound for rectangles with all columns in
  (B/t)ℤ that is uniform in t.
- **Who checked what; slips.** The referee read `W3/C4-M10.md` whole, compared the four dated notes in `W3/C4-M9.md` by diff,
  and read none of the author's files. Slips: the author's runs had two programs append to one file (lines attributed by
  their products), and a header comment of one program overstates its exactness; the referee made busy counts in a shared
  call (repeated alone), and placed a copy of its session transcript in its M4 folder for a text comparison, deleted in the
  same call (not to be done again: the director's judgement).

## C4.12 Conjecture 4 at e = 1: what two fibres force on a common column (Lemma P, Corollary P1, Lemma X at prime bases) and a reduction of (MF) at prime bases to two open statements; (MF) is NOT proved; the statement (NF) with c₀ = 4 is false; at composite bases with 3 | b rectangles meeting two fibres reach 1.3·b^s, still below b^(s+1/3) (ours; written; one author, one referee with its own programs; NEITHER a proof NOR a refutation of conjecture 4; not in Lean) (2026-12-25; author 12:24–12:41 UTC, referee 12:42–12:47 and 13:12–13:15 UTC; `W3/C4-M9.md`, files `W3/c4m9/`; referee `W3/C4-M9-REFEREE.md`, files `W3/c4m9-ref/`)

- **Limits first.** Conjecture 4 is open in both directions. Nothing new is proved about whole rectangles at e = 1: (MF) is
  open at every base; Proposition R9 only reduces it, at prime bases with s ≥ 2, to (NF) with some absolute c₀ and (S2p), both
  open [2026-12-25: (S2p) is proved, with b^s, Theorem S2 of C4.14; (MF) at prime bases rests on (NF) alone]; (F0) was not attempted; composite bases and s = 1 as before. The statements on growth are [computed] in small exact
  ranges (s = 2 for b ≤ 23, (29, 2) not reached; s = 3 for b ≤ 10; s = 4 to 8 at small b; the family below at 28 targeted sets),
  and one of the author's [C] claims and one of the referee's own earlier sentences were refuted by a larger base in this job:
  every "falls with b" of this line is a statement about the range computed.
- **The referee's finding** (reported first; its own enumeration, checked by a separate program `chk21.c`): at b = 21, s = 2 a
  280 × 2 rectangle meeting two fibres, X = 442 + {0, 18} + 63ℤ (classes 1 and 19 mod 21, fibres κ = 1 and 13), Y = {147, 294} =
  {B/3, 2B/3}, |X||Y| = 560 = 1.270·b^s = 0.460·b^(s+1/3). With the same two columns the same structure appears at b = 39, 42,
  57, 63, 93, 105 (s = 2: 1.299 to 1.321·b^s), with the ratio unchanged in s where computed (b = 21: s = 2, 3, 4; b = 39: s = 2,
  3); in the data at every tested b with 3 | b and a prime factor ≡ 1 (mod 3), and at no other multiple of 3 tested (6 … 18, 24,
  27, 30, 33, 48, 51, 69, 75, 87): the referee's reading [J], not derived [2026-12-25: derived and proved, Theorem F3 of C4.13]. As a ratio to b^(s+1/3) it falls with b (0.46 to 0.28):
  it does not refute (MF), occurs only at composite bases, and touches no [P] statement and not (MFp). It refutes the author's
  [C] "≤ 0.155·b^s for b ≥ 15" and "the largest ratio falls with b" (the author's data stopped at b = 20) and the referee's own
  sentence "the ratio falls with b" in its report on `W3/C4-M8.md` (based on b ≤ 14 at s = 2).
- **The statements** (`W3/C4-M9.md` §2, §4), each with the referee's verdict. **Lemma P** (proved): for valid x < x′ with a
  common column y, d = x′ − x, m = x + x′, Δ = (x′³ − x³) mod b, F(y) = 3dy(Bm + y): B²Δ + F(y) ≡ r (mod bB²) with |r| < bB.
  **Corollary P1** (proved, a necessary condition only; needs B > 2b): F(y) = qB² + ρ with |ρ| < bB and q ≡ −Δ (mod b); at most
  one column per admissible q; "one digit", in the referee's words: the condition splits into a homogeneous part, the same for
  pairs in one fibre or two, and one digit condition on the quotient q mod b, so the pair's fibres enter only through Δ.
  **Lemma X** (proved; prime b, any s ≥ 1): every column common to two prefixes in different fibres has y ≠ 0 and v_p(y) ≤
  ⌊s/2⌋; the bound is attained in every prime set except b = 3 with s even. **Proposition R9** (proved; the implication is
  exact; besides (NF) and (S2p) it uses only Theorem F1 (a) and Lemma FS of C4.11): at b = p prime, s ≥ 2,
  - **(NF)** "every triple of valid prefixes meeting two fibres has |Y(triple)| ≤ c₀", and
  - **(S2p)** "every (W\*) rectangle meeting two fibres with |Y| ≥ 2 has |X| ≤ C·b^(s+1/3)"
  give (MF) with constant c₀C; (S2p) is needed only for |Y| ≤ c₀ [2026-12-25: (S2p) is proved, with b^s, Theorem S2 of C4.14; (MF) at prime bases rests on (NF) alone]. **(MFp)**, an unproved statement: "at a prime base, every
  (W\*) rectangle at e = 1 with |X| ≥ 3 and |Y| ≥ 2 meeting two fibres has |X||Y| ≤ C₀"; data: |X||Y| ≤ 15 and |X| ≤ 5 at prime
  bases in every set computed.
- **(NF)**, the referee's sentence for the record: "(NF) with c₀ = 4 is false: at b = 19, s = 2 the triple 1802, 2092, 2185
  (three fibres) has five common columns {115, 116, 119, 120, 121}. In every exhaustive set reached (s = 2, b ≤ 23; s = 3, b ≤ 10;
  s ≤ 8 at small b) triples meeting two fibres have at most 5 common columns, with 5 only at b = 19 and 21. Whether an absolute c₀
  exists is open." [2026-12-25: 8 at p = 31 and at least 24 at p = 613, see C4.15.]
- **[computed], further.** Pairs in two fibres have as many common columns as pairs in one fibre (the same distribution; the
  largest ≈ 1 to 1.7·√B, e.g. 25 for the pair (3310, 3320) at b = 19, against 19 for the largest same-fibre pair there). The
  referee's tables by b and s (largest |Y(triple)| for triples meeting two fibres, 3 to 5 at s = 2, not rising with s; largest
  multi-fibre rectangles: at prime bases ≤ 15, at prime powers ≤ 20 (b = 8, s = 3), at composite bases up to 560 at b = 21). Not reached: (29, 2);
  exhaustive search beyond the ranges above; beyond b = 23 only the family was computed. The referee's rectangle maxima use a
  64-bit hash of candidates: "exact up to that (negligible) risk" (its own note). Every test of Lemma P, Corollary P1 and
  Lemma X: 0 failures (up to 6.5·10⁷ cases per set); the mutants fail where they should.
- **What is open, exactly:** (MF); (NF) with an absolute c₀; (S2p) [2026-12-25: (S2p) is proved, with b^s, Theorem S2 of C4.14; (MF) at prime bases rests on (NF) alone]; (MFp); (F0); composite bases and s = 1 at e = 1. The
  untested [J] on parallelogram quadruples (a translate pair of progressions across two fibres has at most about √B + 1 terms)
  is the author's, labelled as such, not checked by the referee.
- **Who checked what; slips.** The referee read `W3/C4-M9.md` whole, compared the six dated notes in `W3/C4-M8.md` by diff,
  and used none of the author's code. Slips: the author's first triple run had a missing argument (rerun), a debugging run
  spun for two minutes and was killed by its recorded PID, and its looks came before their due times; the referee ran a text
  extraction on ivory, looked once at each marker with one corrupted transfer (repeated), and did not record two compiles.

## C4.11 Conjecture 4 at e = 1: the unit is the fibre of x ↦ x³ mod b; rectangles in one fibre are bounded at prime bases and in fibres of units at prime-power bases (s ≥ 2); the bound for whole rectangles is proved only conditionally on two open statements, (MF) and (F0); no rectangle beats b^(s+1/3) in the exact ranges (ours; written; one author, one referee with its own programs; NEITHER a proof NOR a refutation of conjecture 4; not in Lean) (2026-12-25; author 11:28–11:54 UTC, referee 11:55–12:23 UTC; `W3/C4-M8.md`, files `W3/c4m8/`; referee `W3/C4-M8-REFEREE.md`, files `W3/c4m8-ref/`)

- **Limits first.** Conjecture 4 is open in both directions. **The size bound for whole rectangles at e = 1 is NOT proved at any
  base:** Theorem CL′ is conditional on (MF) (rectangles meeting two or more fibres; the only gap at prime bases with s ≥ 2) and,
  at prime powers, also on (F0) (one fibre of non-units). Composite bases (one fibre: only exponent s + 1/2, with a factor that
  grows with the number of classes) and s = 1 are not covered. "The fibre is the unit" is [computed], in exact ranges only. The
  per-triple route is closed on fibres that are not classes, and the two-column count is too weak (both [computed], confirmed
  by the referee). One author, one referee, no Lean, no audit of a chain (nothing here is a closed theorem about whole
  rectangles). The referee: the column y = 0 is a (W\*) column at every parameter set, never an all-pass column (E(0) repeats
  the digit 0), which is harmless because the line concerns (W\*) rectangles.
- **[computed], the author's, with the referee's recomputation.** The largest (W\*) rectangles with both sides at least 2 lie, at
  s ≥ 2, in ONE fibre in every set: b = 7, 13 (three classes mod b, one fibre); b = 12, 14, 26 (two classes, one fibre); pinned
  b = 24 (four classes mod 24, the fibre 6ℤ); pinned b = 25 (five classes, the fibre 5ℤ). Rectangles meeting two or more fibres
  (the referee, 52 sets, s = 1 to 8): at most 0.945·b^(s+1/3) (b = 4, s = 1) and 0.394 at s ≥ 2, falling with b and with s, no
  growing family [2026-12-25: outdated by C4.12: 0.460·b^(s+1/3) at b = 21, s = 2 (280 × 2), and about 1.3·b^s at further
  composite bases with 3 | b; 'falling with b' held only for b ≤ 14]. One-fibre rectangles in fibres of non-units (the referee, over all |Y|): at most 0.473·b^(s+1/3) at s ≥ 2.
  **The referee's correction:** the author's "≤ 0.63·b^s" for these holds only at |Y| = 2; over all |Y| they reach 0.89·b^s
  (b = 9, s = 2, 24 × 3) and 0.75·b^s (b = 4, s = 2, 2 × 6). Not reached by the referee: the pinned rows b = 22 to 26 and the
  (2, 1) sets at b ≥ 15. Missing from the author's runs (stopped drivers): pinned b = 25, 26 in the fibre enumeration, and the
  0-fibre of b = 125 in `fib2` (the referee ran b = 125 in its own (PT) check).
- **The statements** (`W3/C4-M8.md` §3–§6), each with the referee's verdict. **Lemma W** (proved): w(x, y) = (κ(x)·b^(s−1) +
  ⌊φ(x, y)⌋) mod B, κ(x) = x³ mod b. **Corollary W0**, in the referee's corrected wording: "for every (W\*) rectangle, 0 ∈ Y ⇒ X
  lies in one fibre; X lies in one fibre ⇔ 0 ∈ Y(X); adding the column 0 to a one-fibre (W\*) rectangle keeps it (W\*). The
  wording '0 ∈ Y iff X lies in one fibre' holds only for rectangles maximal in Y"; nothing built on it is affected. **Lemma FS**
  (proved; verified on every fibre of every b ≤ 2000): the number of classes mod b in a fibre; at a prime base at most 3, at
  b = p^a every fibre of units at most 3, the 0-fibre p^(a−⌈a/3⌉) ≤ b^(2/3). **Theorem F1** (proved): "one fibre meeting c
  classes gives c times the one-class bound: (a) for b = p^a, s ≥ 2; (b) for any base, with exponent s + 1/2. Hence at prime
  bases (all fibres) and for fibres of units at prime powers, with s ≥ 2: |X||Y| < 6|Y| + (102 + 264.6b^(1/3))·b^s, and (CL)
  with K = 3 for these one-fibre rectangles." Covered: b = 7, 13 by (a) with c = 3; pinned b = 25 by (a) with c = 5; pinned
  b = 24 only by (b) with c = 4 (exponent s + 1/2; the report's sentence there should say "(b)"). **Lemma LYF** (proved; Lemma LY
  on one fibre without its cube term: z′ ≡ 3Qy (mod bB), |z′| < Pb). **Lemma 2C** (proved; two columns, every triple of X: ε ≡
  3Qδ (mod bB), |ε| < 2Pb; with the columns 0 and δ it is LYF with half the bound). **(PT) for class triples** with C = 61.1
  (proved). **Theorem CL′** (the implication is exact), with the two open statements in full:
  - **(MF)** "There is an absolute C such that every (W\*) rectangle at e = 1 with |X|, |Y| ≥ 2 whose X meets at least two
    fibres of x ↦ x³ mod b has |X||Y| ≤ 2|Y| + C·b^(s+1/3)."
  - **(F0)** "There is an absolute C such that, at b = p^a and s ≥ 2, every (W\*) rectangle at e = 1 with |X|, |Y| ≥ 2 and X in
    one fibre of non-units (p | x³ mod b) has |X||Y| ≤ C·(|Y| + b^(s+1/3))."
  - (a) b prime: with (MF), |X||Y| ≤ max(2|Y| + C·b^(s+1/3), 6|Y| + (102 + 264.6·b^(1/3))·b^s); (b) b = p^a: with (MF) and (F0)
    likewise. (NF) ("a triple meeting two fibres has |Y(triple)| ≤ 4") is an unproved statement, true in every set of the
    author's triple data (largest 4 at b = 12, at most 3 elsewhere) [2026-12-25: (NF) with c₀ = 4 is false, see C4.12].
- **Failures.** (PT) is false on 0-fibres: the triples (x, x + b′, x + 2b′), b′ = p^⌈a/3⌉, reach |Y(triple)| = 2 at b = 8, 25, 27,
  32, 64, 125, with |Y|·b^(2/3)/D = 4, 3.42, 6, 5.04, 8, 10 (the referee's instance at b = 125, which the author did not run:
  x = 162750, Y = {0, 13021}, ratio 10). The two-column count: about b^s at primes (1.05 to 1.33·b^s) [2026-12-25: at prime bases now proved to be at most 30·b^s,
  Theorem S2 of C4.14; it is still blind to |Y|], but 7.33·b^s =
  1.40·b^(s+2/3) at b = 12, where the true largest |X| is 11; it does not decrease with |Y|. The director's pointer (two columns
  at once) is Lemma 2C and does not suffice.
- **What is open, exactly:** (MF); (F0); composite bases at e = 1; s = 1 at e = 1. (CL) is now proved with K = 3 inside one fibre
  at prime bases and for fibres of units at prime powers; in general it follows from (MF) and (F0).
- **Who checked what; slips.** The referee read `W3/C4-M8.md` whole (the log agrees), compared the three dated notes in
  `W3/C4-M7.md` by diff, and used none of the author's code; not covered by it: proofs of (MF), (F0), (NF); the [J] on the slope
  with the column 0; (NF) data. Slips: the author stopped two drivers (the sets above are missing) and looked at its jobs about
  ten times in sixteen minutes; the referee waited on its runs with a blocking call in the background, which the rules do not
  allow (the director's judgement), and the harness wrote those two tasks' outputs under /tmp.

## C4.10 Conjecture 4: the size bound (M) at e = 0 is proved at every base (every (W\*) rectangle has |X||Y| < 2|Y| + 93.4·b^s), which settles (VH) of C4.8; at e = 1 the one-class bound at prime-power bases with s ≥ 2 holds without the condition (RUN) (ours; written; one author, one referee with its own programs, and one independent audit of the whole chain of the e = 0 theorem from the definitions; NEITHER a proof NOR a refutation of conjecture 4; not in Lean) (2026-12-25; author 10:22–10:34 UTC, referee 10:35–10:50 UTC, auditor 10:51–11:19 UTC; `W3/C4-M7.md`, files `W3/c4m7/`; referee `W3/C4-M7-REFEREE.md`, files `W3/c4m7-ref/`; audit `W3/C4-M7-AUDIT.md`, files `W3/c4m7-aud/`)

- **Limits first.** Conjecture 4 is open in both directions; (M) is a bound on rectangles, and nothing here says anything
  about conjecture 4 or about (Q). At e = 1 only rectangles with X in ONE residue class modulo b are covered: exponent
  s + 1/3 at prime powers with s ≥ 2 (Theorem C2′), exponent s + 1/2 at any base (Corollary E1) and at s = 1; rectangles
  meeting several classes need (CL), a statement without a proof. (RUN) is neither proved nor needed any more (the author's
  argument bounds the number of runs only by about r/h, and the referee did not check that bound; the data show at most two).
  The constant 93.4 is not sharp: the largest value of (|X||Y| − 2|Y|)/b^s in the enumerations is below 1, and the largest
  |X||Y| with |X| ≥ 3 is 1.80·b^s. Written, not formally verified. The reports of this line were written and read quickly
  (the measured times are in the heading: the author about 12 minutes, the referee about 15); the audit of the whole chain
  (about 28 minutes) is the check on that.
- **The statements** (`W3/C4-M7.md` §2–§3), each with the referee's verdict. **Lemma A** (a small triple with gaps d₁, d₂ has
  d₁d₂ < r², r = √(2V/(3h)); proved). **Lemma B** ("the nearer of two points u < w of a run on one arm is within V/(3h(w − u))
  of the vertex": the director's lead in exact form; proved, its two side remarks right but unused). **Lemma C** (the vertex of
  a run lies on −cg/2 + (g²/(6hd))ℤ; one Z(c) has at most 3 distinct run vertices; proved). **Lemma D** (the points of all runs
  with one vertex number at most 6r + 4; proved, every constant rechecked). **Theorem RP**: "the runs of Z(c) contain at most
  18r + 12 points in all; hence kub(c) ≤ 17 + (12hg)^(1/3) + 18·√(2V/(3h)) for every shape and every c" (proved for every shape
  with V ≤ g/2: every e = 0 shape and every e = 1 class shape). **Corollary E0** (e = 0, every base): max_c kub ≤ 46.7·D, and
  with Proposition R (b) of `W3/C4-M3.md` **every (W\*) rectangle at e = 0 has |X||Y| < 2|Y| + 93.4·b^s** (pinned or virtual,
  any base; proved). **Corollary E1** (e = 1, any base, X in one class): |X||Y| < 2|Y| + 2(17 + 4.17b^(1/3) + 25.5b^(1/2))·b^s
  (proved). **Theorem C2′** (e = 1, b = p^a, s ≥ 2, X in one class; unconditional): |X||Y| < 2|Y| + (34 + 88.2·b^(1/3))·b^s
  (proved). The referee: Lemma Z of `W3/C4-M4.md` and Proposition RN of `W3/C4-M6.md` hold word for word at e = 0 for every
  shape (only V ≤ g/2 is used; the auditor: the record should name RN's hypothesis "V ≤ g/2", not "e = 1 class shapes"). One
  [J] of the report is wrong (the referee: the symmetry z ↦ g − z of f modulo g² holds at c = g − 1 for every g, odd included;
  nothing proved depends on it) [2026-12-25: the author's dated note correcting it is now in `W3/C4-M7.md`, see C4.11]. **(CL)**, as the author states it: "There is an absolute K such that every (W\*) rectangle at
  e = 1 has Σᵢ |Xᵢ| ≤ K·max(maxᵢ |Xᵢ|, b^(s+1/3)/|Y|)"; the referee: well-formed; "|X|, |Y| ≥ 2" to be added; the known
  rectangles need K ≤ 0.89 (pinned b = 24: 0.886).
- **The audit of the chain** (`W3/C4-M7-AUDIT.md`; a reader with no part in the line, its verdicts written before it read the
  referee's reports, which the director checked in the session's log): **verdict PROVED, no new repair.** The theorem rests on
  Lemma 0, the divided-difference identity, Lemma LY, Corollary LY0 (repaired "≤"), Lemma AF, the e = 0 clause of Lemma AB and
  Proposition LT of `W3/C4-M.md`; Lemma K and Theorem NB1 in its true clause only (g ≥ P) of `W3/C4-M2.md`; Proposition R of
  `W3/C4-M3.md`; Lemma Z and the count of big triples of `W3/C4-M4.md`; two parts of Proposition RN of `W3/C4-M6.md`; Lemmas A–D,
  Theorem RP and Corollary E0 of `W3/C4-M7.md`. The only case split is g < P against g ≥ P; "hard" and "very hard" play no
  role. The three repairs (LY0, NB1, the remark of Proposition R) are load-bearing and in place. Its sentence for the record:
  "For every base b ≥ 2 and s ≥ 1, at e = 0 (pinned or virtual parameters), every rectangle of valid prefixes and suffixes on
  which, for each suffix, the cube window is the same for all prefixes ((W\*), with or without a carry) has |X|·|Y| < 2|Y| +
  93.4·b^s; this is the statement (M) at e = 0, now for every base (one author, one referee, one independent audit; not in
  Lean)." It must not state: that conjecture 4 or (Q) is proved or refuted; anything at e = 1 beyond the one-class bounds;
  that the constant 93.4 is sharp; that it is formally verified. The auditor also found a smaller counterexample to NB1's
  original clause for g < P: b = 5, s = 3 (B = 125), prefixes 38, 44, 67, Y(triple) = {0, 82, 83, 84}.
- **[computed], the author's:** 28 sets (e = 1: the referee's three s = 1 cases, s = 2, 3, 8 sets and composite bases; e = 0:
  nine sets), every (shape, c), 0 failures; **the tested constants (23, 18, 52.7) are those of a draft, looser than the proved
  17, 12, 46.7** (the author's slip 1); the mutant "at most one vertex" fails exactly at the referee's three cases.
- **[computed], the referee's** (`rp.c`, the PROVED constants, exact integers): 65 sets, 8.7·10⁸ (shape, c) pairs, e = 0 and
  e = 1, composite bases up to 30030: 0 failures; at most 2 distinct run vertices anywhere, 2 only in the five known pairs at
  s = 1; largest ratios to the bounds 0.60 (RP) and at most 0.034 (E0, E1, C2′); the mutants of Lemmas A–D fail as they must,
  none for the RP kub bound in reach (the bound is far from tight). Rectangles at e = 0 and composite b, 13 sets: largest
  (|X||Y| − 2|Y|)/b^s 0.986 (b = 210, s = 1); not reached: (2310, 1), (6, 4), (10, 3), (12, 3), (30, 2), (42, 2).
- **[computed], the auditor's** (`aud.c`, from the definitions): every closed (W\*) rectangle with |X| ≥ 3 by brute force from
  the windows at 40 sets, composite bases and the pinned e = 0 bases 17 to 21 included: 0 failures, largest (|X||Y| − 2|Y|)/b^s
  0.964, largest |X||Y|/b^s with |X| ≥ 3 and |Y| ≥ 2 1.80 (b = 5, s = 1); every triple at 21 sets; the lemmas on every (shape, c)
  at 20 e = 0 sets (at most 1 vertex at e = 0); it finished (6, 4), (10, 3), (30, 2), which the referee did not.
- **What is open, exactly:** at e = 1: (CL) [2026-12-25: inside one fibre proved with K = 3 at prime bases and for fibres of units
  at prime powers; in general reduced to (MF) and (F0), see C4.11]; composite bases (one class: only exponent s + 1/2); s = 1. Not open any more:
  (VH) (settled); (RUN) (not needed; still unproved).
- **Who checked what; slips.** The referee read `W3/C4-M7.md` whole and `W3/C4-M3.md` in part (Proposition R and Theorem MP)
  in this job; the auditor read all seven reports whole (the director checked both against the logs). Slips: the author's tests
  used a draft's constants; the referee looked at its runs six times within five minutes and recorded the PIDs of `timeout`
  rather than of its programs; the auditor polled its jobs, recorded `nice` PIDs rather than the programs', and ran three
  processes at once on the M4 for a few seconds.

## C4.9 Conjecture 4 at e = 1: a lemma on four prefixes (L4) and what it forces on residue classes; inside one residue class modulo b the chain of C4.8 carries over; at prime-power bases and s ≥ 2 the one-class size bound with exponent s + 1/3 is proved ONLY conditionally on an open statement (RUN); no rectangle beats b^(s+1/3) in the exhaustive ranges (ours; written; two reports by one author, each refereed once with the referee's own programs; NEITHER a proof NOR a refutation of conjecture 4; not in Lean) (2026-12-25; author 04:36–04:50 UTC and, with the repairs, 05:03–05:17 UTC; referee 04:51–05:02 and 05:19–05:26 UTC; `W3/C4-M5.md` (with seven dated notes), files `W3/c4m5/`, referee `W3/C4-M5-REFEREE.md`, files `W3/c4m5-ref/`; `W3/C4-M6.md`, files `W3/c4m6/`, referee `W3/C4-M6-REFEREE.md`, files `W3/c4m6-ref/`)

- **Limits first.** Conjecture 4 is open in both directions; nothing here bears directly on it. **No size bound with exponent
  s + 1/3 is proved at e = 1.** Proved unconditionally for a rectangle with X in one residue class modulo b at a prime-power
  base: only the exponent s + 1 (Theorem KPc and its Corollary, as repaired). The conditional Theorem C2 needs (RUN), which is
  open [2026-12-25: C2 holds without the condition as Theorem C2′, see C4.10; (RUN) itself is not proved]; the referee found that "at most one run" is false at s = 1 (two runs at b = 1024, 2048, 8192) and no case with more
  than two runs; at s ≥ 2 and at composite bases its exact counts show at most one. Rectangles meeting several classes: nothing
  proved (the statement (CL) is stated only as a goal). Composite bases at e = 1: not covered. (VH) of C4.8 (e = 0, composite
  bases) is untouched. One author, one referee, no Lean.
- **[computed], the author's, with the referee's recomputation.** Every maximal (W\*) rectangle with both sides at least 2 at
  e = 1, exhaustive, at (s, e) = (1, 1) for b = 4 … 60, (2, 1) for b = 3 … 14, (3, 1) for b = 3 … 6, and pinned b = 22 … 26: the
  largest |X||Y|/b^(s+1/3) is 0.945 (b = 4, s = 1), at most 0.62 at s = 2 and 0.46 at s = 3 in the virtual sets. Shapes at
  s ≥ 2: X in one class modulo b (an arithmetic progression), in two interleaved classes (b = 12, 14), or in three classes forming
  cube-root triples modulo p ≡ 1 (mod 3) (b = 7, 13). Pinned rows: b = 22: 116 × 2 (0.171); 23: 33 × 2 (0.044); **24: 736 × 2,
  X = 576 + 18·[0, 736), four classes modulo 24, ratio 0.886**; 25: 67 × 2 (0.073); 26: 326 × 2 (0.326). **The referee's
  correction:** at b = 24 "Y = {0, 384}; NO carry (a (C\*) rectangle); 4 classes mod 24 but 1 class mod 2 and mod 3", covered
  by Theorem T\*; it is the largest at b = 24 among all groups with |Y| = 2 (the referee did not run |Y| ≥ 3). The referee
  recomputed the rectangle enumeration at (1, 1) for twelve bases and (2, 1) for b = 3 … 10, 12, 13 (equal to the author's), and
  the b = 24 rectangle; not (2, 1) at b = 14, (3, 1), or the pinned b = 22, 23, 25, 26.
- **Fifth report, `W3/C4-M5.md`** (the referee's verdicts). **Lemma L4** (any e; proved): "for four prefixes of a (W\*)
  rectangle with Y ≠ ∅, the reduced third difference of the lifts is ≡ B²V/δ (mod N) and of absolute value < M₊U; if M₊b^e ≤ b^s
  it vanishes and b^e | V/δ"; at e = 0 its conclusion is only z = 0, at e = 2 it gives b² | V/δ when M₊b² ≤ B. **Lemma TT**
  (two triples; proved; untested by the author, tested by the referee). **Corollary L4p** (e = 1; proved; content only for
  p ≥ 5): "inside every window of length (b^s/(2b))^(1/3), X meets at most three classes modulo each prime p ≥ 5 dividing b
  (trivial for p = 2, 3)". **Inside one class modulo b:** LY0c ("≤"), AFc, Lemma Kc proved as stated; **LTc in the referee's
  sharper form: |Y| ≤ √3·M_t + 1 (M_t + 1 if 3 ∤ b), no power of b**; Theorem C1 with C′ = max(6, C); Theorem KPc; so "for
  b = p^k, a (W\*) rectangle with X in one class modulo b has |X||Y| < 2|Y| + (21.4b + 19.5)·b^s (exponent s + 1)".
- **Sixth report, `W3/C4-M6.md`** (the referee's verdicts). LB0 and LB2 (lower bounds for kub at c = 0 and at the cluster
  centred at g/2) proved; the order lower bound at b = p^a proved only from below (max kub/D_t ≥ about b^((3−s)/4)/√p; the
  "true order" b^((3−s)/4) is a proved lower bound plus data); Proposition RN (kub(c) ≤ #big + 2 + R(c)·(2√(2V/(3h)) + 2), any
  base), Lemma VS and Corollary KR (b = p^a: kub(c) ≤ 5 + 4.17·b^(1/3)·D_t + R(c)·(4.43·b^(3/4)B^(−1/4)·D_t + 2)) proved.
  **Theorem C2 (conditional on (RUN), in full):** "Let b = p^a, e = 1, s ≥ 2, and suppose (RUN) holds with R₀. Then every (W\*)
  rectangle X × Y with X in one residue class mod b satisfies |X||Y| < 2|Y| + 2C″·b^s with C″ = 5 + 2R₀ + (4.17 + 4.43R₀)·b^(1/3)";
  the referee: "C2 is proved conditionally on (RUN) with some absolute R₀, and C2 holds at s ≥ 2 for every R₀; the record must
  not write R₀ = 1" [2026-12-25: C2 holds without the condition as Theorem C2′, see C4.10; (RUN) itself is not proved]. At s = 1 the same argument gives only the exponent s + 1/2, which the theorem does not claim.
- **The open statement (RUN)** (as the sixth report states it): "There is an absolute R₀ such that, at every prime-power base b
  and e = 1, for every class shape with g ≥ P and every c, Z(c) contains at most R₀ maximal runs of small consecutive
  z-triples." The referee's data: R(c) ≤ 2 in every set computed; R(c) = 2 only at s = 1, at b = 1024 (h = 219, c = 511: runs
  (112, 113, 114) and (910, 911, 912)), b = 2048 (h = 451, c = 1023) and b = 8192 (h = 1547, c = 4095), mirror images about g/2 on
  the two arms of one parabola; R(c) ≤ 1 at every s ≥ 2 set and every composite set.
- **Defects and corrections.** (1) The fifth report attributed the exponent 1/3 to LTc: wrong; LTc holds with no power of b (the
  referee's defect 1; the author checked the argument and accepted it by dated notes). (2) The Corollary of KPc dropped 2|Y| in
  its chain (defect 2). (3) The fifth report's sentences "rectangles meeting four or more classes are small" were withdrawn by
  the author after its own pinned run (b = 24). (4) The referee withdrew its own fit of the first job (exponent about 0.33 along
  2^k and 3^k): it mixed s = 2 and s = 3; with s fixed the data follow b^((3−s)/4): b^(1/2) at s = 1, b^(1/4) at s = 2, bounded
  from s = 3. (5) The sixth report's [C] that the only run is the cluster ("R(c) ≤ 1") is false at s = 1 (the three cases
  above). (6) The sixth report counts "six notes" in the fifth; there are seven. (7) The b = 24 rectangle has no carry (above).
  The director's lead (Lemma LY on two triples) is the progression case of L4, and Lemma TT its general form.
- **What is open, exactly:** (RUN) [2026-12-25: C2 holds without the condition as Theorem C2′, see C4.10; (RUN) itself is not proved]; (CL), the combination of classes; composite bases at e = 1; and, from C4.8, (VH) at e = 0. [2026-12-25: (VH) is settled, see C4.10.]
- **Who checked what; slips.** One referee for both reports, its own programs, none of the author's code; the director compared
  each referee report's "read whole" with the session's log: they agree (`W3/C4-M5.md` and `W3/C4-M6.md` each read whole; of
  `W3/C4-M5.md` in the second job the notes whole and the rest through a filtered copy, as the report says). Not covered by the
  referee: (RUN), (CL), |Y| ≥ 3 at b = 24, TT on all pairs of triples, pinned b = 24–26 in its first job. Slips: the author
  stopped its own runs to free slots (some inner PIDs read with `ps`), wrote one output file into the wrong directory for a
  minute, and once typed a clock time; the referee ran a zsh loop that did not split its arguments (rerun), stopped one run
  before its last sets, ran some foreground checks without recorded PIDs, and printed one ratio from a hard-coded divisor
  (0.8873 for 0.886).

## C4.8 Conjecture 4: at e = 0 the size bound holds for EVERY rectangle on which the window is a function of the suffix alone, with or without a carry, at every prime-power base (Theorem MP); at composite bases it holds outside the "very hard" triples (Corollary Z1′) and is otherwise reduced to one counting statement (VH) about a quadratic congruence; the loose end of C4.7 at pinned b = 26 is closed (ours; written; four reports by one author, each refereed once with the referee's own programs; NEITHER a proof NOR a refutation of conjecture 4; not in Lean) (2026-12-25; author 02:21–02:59 UTC, then three legs of about 18, 7 and 7 minutes; referee 03:00–03:17, 03:40–03:47, 03:50–04:02 UTC and a fourth job of about 5 minutes; `W3/C4-M.md`, `W3/C4-M2.md`, `W3/C4-M3.md`, `W3/C4-M4.md` with files `W3/c4m/`, `W3/c4m2/`, `W3/c4m3/`, `W3/c4m4/`; referee reports `W3/C4-M-REFEREE.md`, `W3/C4-M2-REFEREE.md`, `W3/C4-M3-REFEREE.md`, `W3/C4-M4-REFEREE.md` with files `W3/c4m-ref/`, `W3/c4m2-ref/`, `W3/c4m3-ref/`, `W3/c4m4-ref/`)

- **Limits first.** Conjecture 4 is open in both directions; the statement (Q) is untouched; nothing here bears directly on
  conjecture 4. Everything proved here is at e = 0. At composite bases the statement (VH) is open (the author's and the
  referee's [J]: plausible; exact counts to b = 2310 show no growth with the number of primes) [2026-12-25: (VH) is settled, see C4.10]. At e = 1 nothing is covered: the
  author's diagnosis is that the block argument fails at its first step (Theorem S0 (a)), and the referee notes that the same
  counting gives only b^(s+e) there [2026-12-25: current state at e = 1, see C4.9]. One author, one referee, no Lean. What the line is for (C4.5 to C4.7): a rectangle beating
  b^(s+e/3) would reopen the sampling route towards a conditional refutation; at e = 0 and prime-power bases that door is now
  closed for every rectangle on which the reduction applies.
- **The loose end of C4.7** (the referee's sentence): "at pinned b = 26 the 326 × 2 rectangle (Y = {0, 338}) contains no carry
  (one cube class per column; a (C\*) but not a (C) rectangle); the 26 × 3 rectangle Y = {0, 225, 226} contains carries (26
  classes in two columns)." Author and referee each with its own program; Theorem T\* covers the 326 × 2 rectangle and (J2)'s
  constant is not affected. The author: the largest carry rectangle at pinned b = 26 is 26 × 3 (exact); the referee confirmed
  that it carries, not that it is the largest.
- **First report, `W3/C4-M.md`** (the referee: "Lemma 0, Lemma LY, Lemma AF, Lemma AB, Corollaries C0, C0′, Proposition LT,
  Theorems G0, S0, S0+: proved as stated (LY and the congruence part of AB at every e; the rest at e = 0); Corollary LY0 with "≤"
  in place of "=""). In one line each: **Lemma 0**, the canonical lift H_y(x) of the cube term, defined for every pair; **Lemma
  LY** (any e): along any three prefixes the second difference of the lifts is B·z′ with z′ ≡ BQS + 3Qy (mod U), |z′| < P·b^e;
  **Corollary LY0** (e = 0): |Y| ≤ g(2⌊(P − 1)/g⌋ + 1) ≤ 2(P − 1) + g, g = gcd(3Q, b^s); **Lemma AF**: if g ≥ P the lifts are
  collinear; **Theorem G0**: |X||Y| < 12·b^s + |X|·g for a short consecutive triple of X; **Theorem S0**: prefixes closer than
  |Y|/6 lie in blocks on which every column lift is affine, fewer than 1 + 6b^s/|Y| blocks; **Lemma AB** and **Corollaries C0,
  C0′**: on an affine set of content M the slope is ≡ 3My² (mod b^s), and at e = 0 a column of two prefixes with equal windows
  has a carry iff b^s ∤ 3(x − x′)y²; **Proposition LT**: a carry-free rectangle with |X| ≥ 2 has |Y| ≤ 3^(2/3)·M(X) + 1;
  **Theorem S0+**: |X||Y| < 17.1·b^s + Σ_j (|X_j| − 1)·|Y_j^c| over the blocks of at least three prefixes; and (the referee)
  "(M0-cc) with constant C implies (M) at e = 0 with constant 17.1 + C (exact)".
- **Second report, `W3/C4-M2.md`** (with dated repair notes). **Lemma K**: for a collinear triple (gaps hα, hβ, P = α + β), every
  common suffix is y = (b^s/g)·z, z ∈ [0, g), g = gcd(3h²αβP, b^s), and its slope is (b^s/g)²·ν(z), ν(z) ≡ 3h·z(z + c·g) (mod g²),
  |ν(z)| < g²/(P·b^s); proved (for a fixed choice of u, v; ν mod g² independent of it; kub(c), the count of such z, an upper
  bound). **Theorem NB1 as repaired** (the referee's sentence): "a block triple at e = 0 has g ≥ P and g² > P·b^s·gcd(3h, g²); a
  triple with g ≥ P and g² ≤ P·b^s·gcd(3h, g²) has no carry column and |Y(triple)| ≤ 3^(2/3)h + 1; a triple with g < P has
  |Y(triple)| ≤ 2(P − 1) + g (not 3^(2/3)h + 1)." **Corollary NB1′**: without a hard block triple, |X||Y| ≤ 12·b^s + 2|Y| ≤
  14·b^s. **Where hard triples occur**: they need h_b·(αβP)_b > P (h_b the part of h made of primes of b); at prime-power bases
  p | h.
- **Third report, `W3/C4-M3.md`.** **Proposition R** (the director's relaxation, proved by the author and confirmed by the
  referee): "at e = 0, if every hard triple has max_c kub(c) ≤ C₀·D for some C₀ ≥ 6, then every triple has |Y(triple)| ≤ C₀·D
  and every (W\*) rectangle has |X||Y| < 2|Y| + 2C₀·b^s" (D = h·max(α, β)); it uses NB1 only in its true clause. **Lemma R** (two
  unit classes for odd p; four residues for p = 2 under "4 | c′ or E ≤ 2", false without it), **Lemma W**, **Theorem KP**:
  for b = p^k, kub(c) ≤ C₀·D with C₀ = 20.41 (p = 2), 9.24 (p = 3), 8.41 (p ≥ 5). **Theorem MP** (the referee's sentence, in
  full): "for every prime-power base b = p^k at e = 0 (pinned or virtual), every (W\*) rectangle of valid prefixes and
  suffixes, with or without a carry, has |X||Y| < 2|Y| + 2C₀·b^s < (2 + 2C₀)·b^s, with C₀ = 20.41 (p = 2), 9.24 (p = 3), 8.41
  (p ≥ 5): below 42.82·b^s, 20.48·b^s, 18.82·b^s. Hence (M), (T′_carry) and (T′_W\*) hold at e = 0 for prime-power bases. It
  rests on Lemma 0, LY0, AF, S0 (a) and LT of `W3/C4-M.md`, Lemma K and the TRUE clause of NB1 of `W3/C4-M2.md` (that is: a
  triple with g ≥ P and g² ≤ P·b^s·gcd(3h, g²) has |Y(triple)| ≤ 3^(2/3)h + 1), all refereed." Pinned bases covered: the prime
  powers with L even, e.g. 7, 8, 9, 17, 27, 37, 49.
- **Fourth report, `W3/C4-M4.md`.** **Lemma Z** (the second difference of ν over any three points of Z(c) is 3hQ′ − jg² with
  j ≥ 0, |S| < 2P′V); **Theorem Z1**: if g² ≤ (3/2)·h·P·b^s, then kub(c) < 5 + (12hg)^(1/3) ≤ 9.17·D; **Corollary Z1′** (the
  referee's sentence): "for every base, every (W\*) rectangle in which no three consecutive prefixes with both gaps below
  |Y|/9.2 form a very hard triple satisfies |X||Y| < 2|Y| + 18.4·b^s" (very hard: g ≥ P and g² > P·b^s·max(gcd(3h, g²), 1.5h)).
  **The open statement (VH)** [2026-12-25: (VH) is settled, see C4.10], in the referee's quantified form: "there is an absolute C₀ such that for every e = 0 parameter set
  (b, s) and every shape (h, α, β) with gcd(α, β) = 1, P = α + β, g = gcd(3h²αβP, b^s) ≥ P and g² > P·b^s·max(gcd(3h, g²), 1.5h),
  max over c ∈ [0, g) of #{z ∈ [0, g) : |3hz(z + cg) mod± g²| < g²/(P·b^s)} ≤ C₀·h·max(α, β); it would give (M) at e = 0 for every
  base with constant 2 + 2·max(C₀, 9.2). It is needed only at composite bases (Theorem KP covers prime powers)."
- **Defects found by the referee and repaired.** (1) Corollary LY0's "|Ω| =" is only "≤" (b = 7, s = 1, prefixes 1, 2, 6: the
  formula gives 9 > B = 7); the bound on |Y| holds. (2) The clause of Theorem NB1 for g < P was false: b^s = 256, prefixes 181,
  228, 240 (h = 1, g = 4 < P = 59), Y = {0, 169, 170, 171}, 4 > 3^(2/3) + 1; the true bound for g < P is 2(P − 1) + g < 6D.
  (3) "≤ h·(αβP)_b" must read h_b. (4) Two data attributions in the second report's text were wrong (the hard-shape lines belong
  to the parameter line after them). Each repaired as a dated note and confirmed by the referee. Also: the referee found that
  blocks of three or more prefixes occur nowhere in its exhaustive ranges (every triple at s = 1 to b = 675, s = 2 to b = 45,
  s = 3 to b = 12, s = 4 to b = 6), which turned the first report's missing statement into the question the later reports answer;
  and the director's relaxation (any absolute bound C₀·D on hard triples suffices) was proved by the author as Proposition R.
- **[computed], the author's.** Exact largest carry rectangles: |X||Y| ≤ 4.03·b^((s+e)/2) in every run (also at virtual s = 3);
  no block triple in any range searched (b = 2 with s ≤ 20, b = 3 with s ≤ 13, b = 4 with s ≤ 10, b = 6 with s ≤ 8, and others,
  through an exact upper bound); Theorem KP's bound tested at 30 prime-power sets (largest kub/bound 0.9999); composite data to
  b = 2310: the largest kub/D over hard shapes ≤ 1.0, not growing with the number of primes. The author's caution: Theorem MP
  was not tested on rectangles by the author.
- **[computed], the referee's own** (no code of the author's): every statement of the first report on every maximal (W\*)
  rectangle at 27 parameter sets (up to 5.8·10⁷ triple-columns per set), 0 failures; the exhaustive block search above; Lemma K
  and NB1 on every triple at 18 sets (up to 1,326,400 triples per set); Lemma R exhaustive for p ≤ 13, p^E ≤ 4096; Theorem KP with
  kub recounted by brute force at 17 prime-power sets; **Theorem MP directly on rectangles** at 35 prime-power parameter sets
  (largest |X||Y|/b^s 1.80 at b = 5, s = 1; 0 failures; the data at least a factor 10 below the bound); Lemma Z and Theorem Z1 at
  24 parameter sets, composite bases to b = 2310 included (up to 1.8·10⁸ triples per set; 0 failures; at (2310, 1) the
  program skipped 1,982 shapes with g > 2000); Corollary Z1′ on all 38,889 maximal rectangles at composite b = 6 (s ≤ 3), 10, 12,
  15 (s ≤ 2), 30, 42, 60, 210 (s = 1): no close very hard triple in any of them, 0 failures of the bound, largest |X||Y|/b^s
  1.00; six larger sets gave no result (five stopped at a 150-second limit, one by the program's table overflowing). The
  two runs ended after the fourth hand-back (about 04:08 and 04:17 UTC), and the referee then made its report final; no
  verdict changed. Mutation tests: each
  mutant that should fail fails, and the referee names those that test nothing in range (several of G0's constants, LY0 with
  gcd(Q, B), C0 without the 3, LT with M + 1).
- **Not covered by the referee** (its four lists, shortened): the largest carry rectangle at pinned b = 26 and two of the author's
  maxima; pinned s ≥ 3; e = 1 beyond Lemma LY and the congruence of Lemma AB; the author's large search ranges of the second report;
  Theorem MP on rectangles at (3, 7), (4, 5), (4, 6), (27, 2) and s = 1 for b ≥ 32; Theorem KP for g > 4096; composite bases
  beyond its tables; (VH); "nothing else changed" in the second report, checked by reading, not by a diff.
- **Who checked what.** One referee for all four reports (the referee of C4.6 and C4.7), its own programs; the director
  compared each referee report's "read whole" with the session's log: they agree. Slips (both agents, in one clause each):
  child PIDs read with `ps` rather than recorded at start; drivers stopped to free slots; short runs on ivory; the author's first
  Lemma R for p = 2 lacked its proviso (found by its own run and repaired before hand-back).

## F12S.22 Conjecture 12 in Lean, round 15: the other half of the hypothesis `c12_41` (no nice two-run number in base 3·2^i + 1 for i ≥ 58) proved in Lean from its written proof, and with round 14 the WHOLE hypothesis `c12_41` (i ≥ 23), as stand-alone theorems, audited (independent rebuild from empty, own statement comparison at the level of kernel terms, second kernel on the closure of the whole field): VERIFIED WITH RESERVATIONS; NOT in the integrated tree. This is not a Lean proof of conjecture 12. (2026-12-25; design audit phase 1 to 00:48 UTC; three builders 00:51–01:31 UTC; audit phase 2 01:32–02:09 UTC; eventeo; `F12S/r15-work/AUDIT-R15.md` ("Phase 2"); the sources, notes, design and the auditor's evidence folder are not published)

- **The theorems:** `F12S.R14.c12_41b_R15 : Half41b`: no nice two-run number in base 3·2^i + 1 for i ≥ 58 (the other half); and
  `F12S.R14.c12_41_R15 : Field41`: the same for every i ≥ 23, as `c12_41_of_halves c12_41a_R14 c12_41b_R15`. `Field41` is
  term-equal to the field `c12_41` of `Remaining11` and of `Remaining18` in the integrated tree. Axioms of both exactly [propext,
  Classical.choice, Quot.sound]; no placeholder left under the top. **So the hypothesis `c12_41` is proved in Lean as a stand-alone
  audited theorem, resting on rounds 14 (F12S.21) and 15.**
- **How it was made:** a design with every statement frozen in a stub module (29 statements); an independent audit of the design
  before the build ("the design may be built as frozen"); three builders; the round is the argument of round 12 (the field
  `c12_39`, F12S.18) with other constants. Built as frozen: no statement changed. Deviations, as the audit states them: one leg
  (`R15W2MThree`) proved by the builder's own route, read whole by the auditor ("it proves the frozen statement"); heartbeat
  option lines at the models' places with the models' values, except one in `R15C6Seven` with no counterpart in its model ("a
  heartbeat limit bounds elaboration only"); the reported added imports (to `R15K5aSetup`, `R15V3Hit`, `R15W2MThree`), none
  removed.
- **The rebuild:** a new tree from empty in the auditor's own folder; 36 sources, sha256 equal on both machines; 36 of 36 modules
  exit 0, 01:32:51–01:39:16 UTC, 383 s of wall time in all, the heaviest `R15V3Hit` 34.8 s, peaks 6,557–6,903 MB. The five
  generated files regenerated byte for byte. All 29 frozen statements alpha-equal and strictly equal to their frozen types (29 of
  29); core's power instance in none. Greps: no forbidden construct.
- **The second kernel accepted:** nanoda on the closure of the whole field `c12_41_R15` (export 439,863,570 bytes), 3 threads,
  exactly the three standard axioms permitted: exit 0 at 01:52:27 UTC after 738.8 s of wall time, peak 1,575 MiB; its last line,
  verbatim: "Checked 56185 declarations with no errors". The closure contains both halves, so round 14's kernel runs were
  replayed as well. No defect was found.
- **The reservations.** **R1:** the eight new or generalised modules were read whole and eleven adapted legs as whole diffs; the
  diffs of those eight against their round-12 models, and the generated table, check and dump files, were not read line by line
  (covered by regeneration, compile and the kernels). **R2:** rounds 8 and 10 to 13, the library and the conjectures' author's
  package were taken from their audited from-empty trees and round 14 from its auditor's tree, not rebuilt. **R3** (the whole
  field only): its lower half carries round 14's verdict (VERIFIED WITH RESERVATIONS there), not re-audited beyond the second
  kernel's pass over its closure.
- **The audit's own correction:** the first version of the report's reading section claimed a reading in full that had not been
  done; the director found this in the session's log, and the auditor then did the reading and rewrote the section (its
  correction note and slip 4).
- **Not covered** (the auditor's list): line-by-line reading of every adapted leg beyond its diff against the model, and of the
  generated table beyond regeneration and compile; rebuilding rounds 8 to 14, the library and the conjectures' author's package;
  the content of the kernel runs beyond their acceptance by two kernels; the integration itself.
- **State: NOT integrated; the count stays 13 [2026-12-25: integrated and audited in INT13, 11 hypotheses: see F12S.23].** The package's integrated and audited tree is still INT12 (F12S.19):
  `conj12_of_remaining18`, 13 hypotheses, `c12_40` and `c12_41` among them; the published package stays pinned at the INT12
  snapshot. The package is a Lean check of the assembly of the written proof from hypotheses, not a Lean proof of conjecture 12.
- **Next:** the integration of rounds 13, 14 and 15 is being built and will have its own audit; nothing of it is claimed [2026-12-25: integrated and audited in INT13, 11 hypotheses: see F12S.23].

## F12S.21 Conjecture 12 in Lean, round 14: one HALF of the hypothesis `c12_41` (no nice two-run number in base 3·2^i + 1 for 23 ≤ i ≤ 57) proved in Lean from its written proof as a stand-alone theorem, audited (independent rebuild from empty, own statement comparison at the level of kernel terms, second kernel on the whole closure): VERIFIED WITH RESERVATIONS; the field `c12_41` is NOT proved; NOT in the integrated tree. This is not a Lean proof of conjecture 12. (2026-12-24/25; design audit phase 1 to 23:09 UTC; three builders 23:11–23:40 UTC; audit phase 2 23:40–00:52 UTC; eventeo; `F12S/r14-work/AUDIT-R14.md` ("Phase 2"); the sources, notes, design and the auditor's evidence folder are not published)

- **The theorem:** `F12S.R14.c12_41a_R14 : Half41a`: no nice two-run number in base 3·2^i + 1 for 23 ≤ i ≤ 57; axioms exactly
  [propext, Classical.choice, Quot.sound], no `sorryAx`. **It is one half of the hypothesis `c12_41` (i ≥ 23); the field is NOT
  proved by this round** (the half i ≥ 58 is a later round). `Field41` is term-equal to the field `c12_41` of `Remaining11` and of
  `Remaining18` in the integrated tree; `c12_41_R15 : Field41` typechecks from the two halves, and its only placeholder is the
  other half's stub (`sorryAx`).
- **How it was made:** a design with every statement frozen in a stub module; an independent audit of the design before the build
  ("the design may be built as frozen"; no frozen statement false); three builders; the round is the argument of round 13
  (F12S.20) with other constants. Built as frozen: no statement changed, no limit raised (the one `set_option` is the frozen
  linter line of the check file), one added import (`import R14Defs` in `R14S0Eq`, as the design audit's note N1 asked).
- **The rebuild:** a new tree from empty in the auditor's own folder; 114 sources, sha256 equal on both machines; the checker
  `R14Chk` compiled once and used throughout. The 51 kernel-run modules, 23:41:28–23:55:19 UTC: every one exit 0, none killed;
  2,461 CPU-seconds in all, the longest `R14Run6_23_0` 119.7 s, the highest peak 948 MB. Phase A (`R14Defs` and the 19 legs) and
  phase B (35 glue modules and the final, check and dump files): all exit 0, peaks to 6,651 MB. The 90 generated files regenerated
  byte for byte. Coverage counted from the sources: 576 kernel theorems in 51 modules, every exponent 23 to 57 covered exactly, no
  gap and no overlap. All 23 frozen statements alpha-equal and strictly equal to their stubs' types (23 of 23); in every `2 ^ i`
  the power instance is the library's, so round 13's reservation R1 does not recur. Greps: no forbidden construct.
- **The second kernel accepted:** nanoda on the whole closure of `c12_41a_R14` (export 361,376,101 bytes), 3 threads, exactly the
  three standard axioms permitted: exit 0 at 00:19:01 UTC after 617.9 s of wall time, peak 1,446 MiB; its final line, verbatim:
  "Checked 53395 declarations with no errors". The closure contains the 576 kernel-run theorems, so the runs were replayed by
  the second kernel. "No defect was found: no false or weakened statement, no gap in the certificates' coverage, no failed run, no
  rejection by the second kernel."
- **The reservation.** **R1:** as in rounds 10 to 13, the proof bodies were read in full only for the modules the report names and
  for the eight legs compared line by line with their round-13 models; the glue, the final, check and dump files are covered by
  regeneration, compile and kernel-term checks; rounds 8, 10, 11 and 12 are taken from their audited from-empty trees and round 13
  from its auditor's tree, not rebuilt.
- **Not covered** (the auditor's list): line-by-line reading of the glue, `R14Fin` and the check files; rebuilding rounds 8 to 13,
  Mathlib and the conjectures' author's package; the ends count; the kernel runs' content beyond their acceptance by two
  kernels; round 15 entirely; the integration of round 14 into the package tree.
- **State: NOT integrated; the count stays 13 [2026-12-25: integrated and audited in INT13, 11 hypotheses: see F12S.23].** The package's integrated and audited tree is still INT12 (F12S.19):
  `conj12_of_remaining18`, 13 hypotheses, `c12_40` and `c12_41` among them; the published package stays pinned at the INT12
  snapshot. A half of a hypothesis removes no hypothesis. The director's decision: rounds 13 and 14 are integrated together with
  the round for the other half of `c12_41`, in one integration with one integration audit, once that round is audited; if it
  fails, rounds 13 and 14 are integrated with `c12_41` narrowed to its open half. The package is a Lean check of the assembly of
  the written proof from hypotheses, not a Lean proof of conjecture 12.
- **Next:** see F12S.22.

## F12S.20 Conjecture 12 in Lean, round 13: the hypothesis `c12_40` (no nice two-run number in base 9·2^i + 1 for 21 ≤ i ≤ 57) proved in Lean from its written proof as a stand-alone theorem, audited (independent rebuild from empty, own statement comparison at the level of kernel terms, second kernel on the whole closure): VERIFIED WITH RESERVATIONS; NOT in the integrated tree. This is not a Lean proof of conjecture 12. (2026-12-24; four builders about 17:26–17:52 UTC; audit phase 1 to 14:40 UTC, phase 2 17:54–22:45 UTC; eventeo; `F12S/r13-work/AUDIT-R13.md` ("Phase 2"); the sources, notes, design and the auditor's evidence folder are not published)

- **The theorem:** `F12S.R13.c12_40_R13 : Field40`: no nice two-run number in base 9·2^i + 1 for 21 ≤ i ≤ 57; axioms exactly
  [propext, Classical.choice, Quot.sound], no `sorryAx`. `Field40` is term-equal (alpha and strict) to the field `c12_40` of
  `Remaining11`, and of `Remaining18` in the integrated tree. 92 source files, 169 generated kernel-run modules and 37 generated
  glue modules.
- **The rebuild:** a new tree from empty in the auditor's own folder; the checker `R13Chk` compiled once and used throughout;
  sources hash-checked (92 of 92), none of the builders' or the director's compiled files used. The kernel runs: 169 modules,
  17:57:42 to 19:55:37 UTC, every one exit 0, none killed; run time 20,856 s in all, the longest `R13Run3_57` 248.0 s, the highest
  peak 1,372 MB. The proof modules in two phases: phase A, 52 modules, 18:00:23–18:06:57 UTC, all exit 0, peaks to 6,653 MB;
  phase B, 42 modules, 20:12:01–20:16:51 UTC, all exit 0, peaks to 6,739 MB. The 211 generated files regenerated byte for byte.
  Certificate coverage counted from the sources: 4,228 kernel theorems, every row and exponent covered exactly, with no gap and
  no overlap. Of the 40 frozen statements, 37 are alpha-equal and strictly equal; `nest_sum` is alpha-equal and differs in a binder
  name only; `chkT_sound` and `chkU_sound` are not alpha-equal (R1). Greps of the sources: no forbidden construct.
- **The second kernel accepted:** nanoda on the whole closure of `c12_40_R13` (export 374,478,885 bytes), 3 threads, exactly the
  three standard axioms permitted: ended 22:03:13 UTC, exit 0, 5,948.3 s of wall time, peak 1,531 MiB; its final line, verbatim:
  "Checked 67990 declarations with no errors". The closure contains the 4,228 kernel-run theorems, so the runs were replayed by
  the second kernel. "No defect was found: no false or weakened statement, no gap in the certificates' coverage, no failed run, no
  rejection by the second kernel."
- **The reservations.** **R1:** `chkT_sound` and `chkU_sound` are proved with a type that is definitionally, but not
  syntactically, the frozen one (in `2 ^ i`, core Lean's power instance against Mathlib's); the proposition is the same, and every
  use is kernel-checked, now by two kernels; the DONE rule's "verbatim type" holds only up to instance unfolding. The director's
  decision: no repair; it stands as a reservation. **R2:** as in rounds 10 to 12, the proof bodies were read in full only for the
  modules the report names; rounds 8, 10, 11 and 12 are taken from their audited from-empty trees, not rebuilt.
- **Not covered** (the auditor's list): line-by-line reading of the sampled modules; the ends count; rebuilding rounds 8 to 12,
  Mathlib and the conjectures' author's package (trusted pinned builds).
- **State: NOT integrated [2026-12-25: integrated and audited in INT13, 11 hypotheses: see F12S.23].** The package's integrated and audited tree is still INT12 (F12S.19): `conj12_of_remaining18`, 13
  hypotheses, `c12_40` among them; the published package stays pinned at the INT12 snapshot. The director's decision: round 13 is
  integrated together with round 14 and the round for i ≥ 58 of `c12_41`, in one integration with one integration audit (see
  F12S.21, F12S.22).
  The package is a Lean check of the assembly of the written proof from hypotheses, not a Lean proof of conjecture 12.
- **Next:** see F12S.21.

## C4.7 Conjecture 4: every rectangle on which the window is a function of the suffix alone carries the reduction of Theorem P (Corollary P\*); the size bound holds for every rectangle with the translated congruence (C\*) (Theorem T\*, both sides at least 2); what stays open is the bound for rectangles that contain a carry ((T′_carry), equivalent to the statement (M)); no family beating b^(s + e/3) in an exact search at small parameters; the two inequalities tried for the carry case cannot reach the exponent (ours; written; two reports by one author, each refereed once by the referee of C4.6 with its own programs (about 8 minutes of work on the first report, about 2 on the second); NEITHER a proof NOR a refutation of conjecture 4; not in Lean) (2026-12-24; first report 21:05–21:21 UTC, referee 21:23–21:31 UTC; second report 21:24–21:29 UTC, referee 21:32–21:34 UTC; `W3/C4-QW.md`, files `W3/c4qw/`, referee `W3/C4-QW-REFEREE.md`, files `W3/c4qw-ref/`; `W3/C4-QX.md`, files `W3/c4qx/`, referee `W3/C4-QX-REFEREE.md`, files `W3/c4qx-ref/`)

- **Limits first.** Conjecture 4 is open in both directions; the statement (Q) is untouched. (T′_carry) is NOT proved; the
  author's (J2), that rectangles containing a carry obey 4.1·b^((s+e)/2), is a judgement from data. The searches are exhaustive
  only at small parameters (pinned b ≤ 24, b = 25 and 26 for one row each, and the virtual sets below); nothing at pinned s ≥ 3.
  No [P] statement extends C4.5's conditional verdict on Proposition E. One author, one referee, no Lean. Both referees: no
  defect of truth; the points of wording are in dated director's notes at the head of each report's State section.
- **Definitions (`W3/C4-QW.md` §1).** For a rectangle X × Y: (W) the window of (x, y) is that of (0, y); (W\*) for each y the
  window is the same for all x ∈ X; (C\*), the translated congruence: for each y, (xB + y)³ mod b^(L+s) is the same for all
  x ∈ X. (C) ⇒ (C\*) ⇒ (W\*) and (C) ⇒ (W) ⇒ (W\*), with the window w(x, y) = ⌊(T + y³/B)/U⌋ mod B, T = (n³ − y³)/B (the referee:
  proved as stated).
- **Corollary P\*** (the referee's sentence): "Theorem P's reduction holds on every rectangle of valid entries on which, for each
  suffix, the window is the same for all prefixes (W\*), with that common window in place of win(y)." The condition on y is
  single-entry once X is fixed.
- **Theorem T\*** (the referee's sentence): "Every rectangle of valid entries with both sides ≥ 2 on which, for each suffix, the
  cube (xB + y)³ mod b^(L+s) is the same for all prefixes satisfies |X|·|Y| ≤ 4·3^(2/3)·κ·b^(s+e/3) < 18.72·b^(s+e/3)
  (4·3^(2/3)·b^s when e = 0), at every b ≥ 7 and every virtual (b, s, e) with s ≥ 1; it contains Theorem T′ for rectangles with
  both sides ≥ 2. Both sides ≥ 2 are needed (b = 13824, X × {0})." The proof translates to differences, D = {x − x₀} and
  Ỹ = {x₀B + y}, on which the congruence of Theorem C holds; Theorems C and R never use the ranges. The referee's wording defect:
  the report's "it contains Theorem T′" holds only for rectangles with both sides ≥ 2 (T′ also covers |X| = 1), and |Y| ≥ 2
  cannot be dropped.
- **Lemma A** (a carry): if (W\*) holds and T(x, y) ≢ T(x′, y) (mod N), the difference is a nonzero residue δ with |δ| < U, so
  gcd(T(x, y) − T(x′, y), N) < U, and = gcd(x − x′, N) when gcd(3y, b) = 1; the constant U is sharp (0.9999·U seen by the
  referee). **Lemma B:** if gcd(3y, b) = 1, x ↦ T(x, y) is a permutation mod N and preserves v_p(x − x′); it bounds nothing alone.
  **Corollary D:** |X|·|Y| ≤ 18.72·m·b^(s+e/3), m the number of (C\*)-classes of X; needs |Y| ≥ 2; m is not bounded in the data.
  **The equivalence** (the referee): "The size bound for all (W\*) rectangles with both sides ≥ 2 holds iff it holds for those
  containing a carry triple (constants max(C, 18.72)); the latter, (T′_carry), is open; (J2) is a judgement from data."
- **[computed], the first report's author** (`W3/c4qw/rectw.c`, exact; checked against a subset brute force at 14 parameter
  sets). Largest rectangles with both sides ≥ 2 for (W), (W\*), (C\*) at every pinned b in [7, 24] and at virtual (s, e) = (1, 0)
  b ≤ 300, (1, 1) b ≤ 103, (2, 0) b ≤ 40, (2, 1) b ≤ 22: the largest |X||Y|/b^(s+e/3) is 1.80 (virtual b = 5), 1.14 (pinned b = 7),
  otherwise at most 1.00; no growth in b or s; the maxima are translated separated families. Rectangles containing a carry are
  below 4.1·b^((s+e)/2) in the rows up to b = 25 (largest 4.0·b^((s+e)/2) at virtual b = 5); m reaches 50 ((1, 1), b = 50), but
  large m occurs only with |Y| = 2 and classes of one prefix.
- **[computed], the first report's referee** (`W3/c4qw-ref/wstar.c`, from the pinned definitions): every suffix set with
  2 ≤ |Y| ≤ 3 (s = 1) or |Y| = 2 (s = 2) at pinned b = 7 … 22 and at virtual sets: Theorem T\* 0 failures; (C\*) classes of kind
  (R-L) after translation up to 11,988 (virtual b = 63), largest ratio 0.47; m up to 81 (virtual b = 91); Lemma A on every carry
  pair (e.g. 5.09·10⁷ at pinned b = 22); Corollary P\* on 22,427 (W\*) rectangles that are not (W) (109,592 pairs, 0 mismatches);
  its largest ratios equal the author's wherever the author's best has |Y| ≤ k. Every mutant fails (T\* without the translation;
  Corollary D without one-prefix classes; |δ| < U/b; Lemma B for every y; P\* with window(0, y)). Not covered (its list): suffix
  sets with |Y| ≥ 4 (≥ 3 at s = 2); pinned b = 24 for the rectangles and virtual (2, 1) at b = 26 (stopped unfinished); pinned
  s ≥ 3; (T′_carry) and (J2) beyond their labels.
- **From `W3/C4-QX.md`.** **Lemma Q:** for x ≠ x′ (d = x − x′), y₁ < y₂ < y₃, D = (y₂ − y₁)(y₃ − y₁)(y₃ − y₂) and r_i ≡ T(x, y_i) −
  T(x′, y_i) (mod N): 3d·D ≡ (y₃ − y₂)r₁ − (y₃ − y₁)r₂ + (y₂ − y₁)r₃ (mod N); in a (W\*) rectangle the r_i can be chosen with
  |r_i| < U, so the least absolute residue of 3dD mod N is < 2U(y₃ − y₁). **Proposition L** (the referee's sentence): "if leads 1
  and 2 hold with absolute constants as per-pair size bounds on (W\*) rectangles, they give |X||Y| ≤ C·b^(13s/9+2e/3), and as
  such bounds cannot give less than b^(19s/15+2e/3); so they do not suffice for (T′_carry)." It does not rule out using the
  first lead through the sets it bounds (the referee's defect 1). **Proposition K:** at e = 0, |X| < U = b^s, so |Y| ≤ K is
  trivial. [computed]: the first inequality held within 1.23 of its bound in the data (unproved); the second is FALSE with
  constant 1 (virtual b = 120, s = 1, e = 0: the suffix pair 50, 70 is shared by all 119 prefixes; the referee confirmed it from
  the definition, ratio 1.743); the pinned b = 25 rows of the first report's search: best (W\*) rectangle 67 × 2, ratio 0.073;
  best (W) 24 × 5, 0.066. The referee's tests of Lemma Q: 15 parameter sets, 12.1 million triples, 0 failures; two mutants fail.
- **The pinned b = 26 rows** (the author's run ended after its hand-back; `W3/c4qx/runA.final.out` and the director's second
  note in `W3/C4-QX.md`): mode W\*: "best 652 = 326 x 2 ratio 0.32557 | best with a non-(C) pair 652 = 326 x 2 ratio 0.32557"
  (Y = {0, 338}); mode W: "best 324 = 162 x 2 ratio 0.16179 | best with a non-(C) pair 18 = 9 x 2 ratio 0.00899". Both are below
  b^(s + e/3). The 326 × 2 rectangle contains no carry (one cube class per column; checked by an author and a referee, C4.8), so
  the constant 4.1 of (J2) is not affected.
- **The open statement (M)**, in the referee's quantified form: for every b ≥ 7 (or every virtual (b, s, e) with s ≥ 1) and an
  absolute C, ν(Y)·|Y| ≤ C·b^(s+e/3) for every set Y of suffixes with |Y| ≥ 2 whose maximising class contains a carry, where
  ν(Y) is the maximum over window tuples (v_y) of #{x ∈ [U/b, U) : w(x, y) = v_y for all y ∈ Y}. Given Theorem T\*, (M) and
  (T′_carry) imply each other (constant max(C, 18.72)). What is missing, in the author's words: "a count of the triples (or of
  the y) satisfying this SIMULTANEOUSLY for all pairs of a large X — an incidence bound between the differences of X and the
  cubic expressions D of Y, which lead 1 (one pair at a time) cannot provide". [2026-12-25, C4.8: proved at e = 0 for every
  prime-power base (Theorem MP); open at composite bases with e = 0, where it reduces to (VH), and at e = 1.]
- **Who checked what; not covered; slips.** One referee for both reports, its own programs, no code of the author's; its working time, measured by the director from the session's log: 21:23:46–21:31:25 UTC on the first report (43 tool results) and 21:32:25–21:34:40 UTC on the second (9 tool results): the check of the second report is short, in keeping with its three small statements; the
  second report's referee covered its [P] statements and the b = 120 example only, not the leads' data. Not covered by anyone:
  (T′_carry), (M), (J2), pinned s ≥ 3 [2026-12-25: the b = 26 rectangle was checked since, C4.8]. Slips: the author stopped one of its own
  runs to free a slot and corrected a summary sentence before hand-back; both agents read child PIDs with `ps` by parent rather
  than recording them at start; one shell command of the author's contained a zero-length sleep.
- **The director's leads.** Of the four leads given for the carry case, the second is false as stated, and the first two cannot
  reach the exponent as per-pair size bounds. The director's decision: the line stops here.

## C4.6 Conjecture 4: the pairs and rectangles with the cube congruence (C), classified prime by prime (Theorems C and R); the size bound of Proposition T holds for EVERY congruence rectangle with a nonzero suffix, with an explicit constant (Theorem T′): the hole of C4.5's second reading is closed for the congruence; a new kind of rectangle outside every separated family, from b = 35, on which the reduction of Theorem P also holds (Corollary P″); open: the same bound for rectangles with equal windows WITHOUT the congruence (ours; written; one author, refereed once, slowly, by the second referee of C4.5 with its own programs; NEITHER a proof NOR a refutation of conjecture 4; not in Lean) (2026-12-24, author 20:11–20:42 UTC, referee 20:44–21:19 UTC (final report); `W3/C4-QT.md`, files `W3/c4qt/`; referee report `W3/C4-QT-REFEREE.md`, files `W3/c4qt-ref/`)

- **Limits first.** Conjecture 4 is open in both directions; the statement (Q) is untouched. The size bound is NOT proved for
  rectangles on which only the windows agree (the author's (T′_W), open [2026-12-24, C4.7: proved for the translated congruence (Theorem T\*); the reduction holds under the
  weaker condition (W\*); open: rectangles containing a carry, (T′_carry)]); Part 2 shows by an explicit family that rectangles with
  both sides at least 2 do not force the congruence. Neither source extends C4.5's conditional verdict on Proposition E to the new
  kind of rectangle in a [P] statement; the referee's sentence is about the size bound: "Proposition T's trade-off therefore covers
  every rectangle on which the window depends on the suffix through the congruence (the repair of my defect 3 of
  `W3/C4-QCE-REFEREE-2.md` is complete)." One author, one referee, no Lean. The referee: "No defect of truth found in any [P]
  statement."
- **Theorem C** (the referee's sentence): "For every base b and every prime p | b, the congruence (b^s x + y)³ ≡ y³ at p holds iff
  (S1)–(S3) hold at p (with v_p(3)), or, only when e = 1 and p ≡ 1 (mod 3), (L)_p holds: 3v_p(x) < v_p(b), v_p(y) = s·v_p(b) +
  v_p(x), and n/y (after removing p^(v_p(y))) is a primitive cube root of unity mod p^(v_p(b) − 3v_p(x)); the two never hold
  together. In particular, if e = 0 or b has no prime ≡ 1 (mod 3), the congruence is exactly (S1)–(S3), and Lemma T0's gloss holds
  with Lemma S's conclusion." In the report's form, (L)_p is: e = 1, p ≡ 1 (mod 3), y ≠ 0, 3ξ < a, η = a·s + ξ and
  Q(c_p·x′, y′) ≡ 0 (mod p^(a − 3ξ)), with a = v_p(b), ξ = v_p(x), η = v_p(y), Q(u, v) = u² + 3uv + 3v², c_p = (b/p^a)^s; at p = 2,
  p = 3 (with the factor 3), p ≡ 2 (mod 3), and at every p when e = 0, the congruence at p is exactly (S1)–(S3) at p. The referee:
  the clause 3·v_p(x) < v_p(b) of (L)_p serves only the exclusivity; dropping it leaves the "or" unchanged.
- **Theorem R** (the referee's sentence): "At each prime, a rectangle with the congruence is either separated (the valuation
  minima meet the family inequalities) or of kind (R-L) (one suffix valuation as + ξ₀, prefix valuations ξ₀ or ≥ a − 2ξ₀, unit
  classes with (prefix classes + 1)·(suffix classes) ≤ 4, a bound that is attained)." In the report: (R-L) exists only for e = 1,
  p ≡ 1 (mod 3) and 3ξ₀ < a; the unit parts lie in at most 2 classes mod p^(a−3ξ₀) on each side, and two suffix classes force one
  prefix class. The referee: the class bound "is proved, not observed", and it is attained.
- **Theorem T′** (the referee's sentence): "For every b ≥ 7, every nonempty set X of valid prefixes and every set Y of suffixes
  containing a nonzero one with the congruence on X × Y: |X|·|Y| ≤ 4·3^(2/3)·κ·b^(s+e/3) < 18.72·b^(s+e/3), κ = 27/(7·13·19)^(1/3);
  with no (L)-pair the constant of Proposition T." That constant is 4·3^(2/3) < 8.33 (always when e = 0), and the factor 3^(2/3)
  may be dropped when 3 ∤ b; 4·3^(2/3)·κ = 18.717. The referee: κ arises in the case with (L)-pairs only and does not grow with the
  number of primes ≡ 1 (mod 3) (only q = 7, 13, 19 give a factor above 1); every rounding checked. Why Y = {0} is excluded: X × {0}
  with X = {x : b^e | x³} is a congruence rectangle that can exceed the bound. The report's example is b = 2¹⁸ (valid); the
  REFEREE's smallest base beyond 18.72 is b = 13824 = 2⁹·3³ (ratio 24.0; X the multiples of 24), and Proposition T's constant is
  exceeded from b = 1372 = 2²·7³ (ratio 8.81).
- **Corollary P″** (the referee's form): "Theorem P holds on every rectangle of valid entries on which the windows agree pair by
  pair (condition (W)); in particular on every congruence rectangle." The report states it for congruence rectangles; the
  referee: its proof uses only the window equality, so it holds on every rectangle with (W) (tested). So the rectangles of kind
  (R-L), which lie in no separated family, are a new kind of family for (Q) on which the reduction holds, and by Theorem T′ they
  obey the same size bound up to the constant.
- **Part 2** (the referee: "W0–W3 as stated"). Lemma W0: (W) holds iff T = (n³ − y³)/b^s lies mod b^(2s+e) in an interval of
  length U containing 0, and (C) is T ≡ 0 (mod b^(2s+e)). Proposition W1: for y = 0, (W) ⟺ (C) ⟺ b^e | x³. Proposition W2: with
  X_W = {x valid : b^e | x³, b^(s+e) | 3x², 3x·b^s ≤ b^L − 2}, (W) holds on X_W × {0, 1} and (C) fails on every (x, 1); |X_W| ≥ 3 at
  every b in [12, 41]. Proposition W3: (W) without (C) gives gcd(T, b^(2s+e)) < b^(s+e), so b^e | x³, b^(s+e) | 3x²y and
  b^(s+e) | 3xy² already force (W) ⟺ (C). The open statement, as the author states it: "(T′_W) there is an absolute C with
  |X|·|Y| ≤ C·b^(s + e/3) for every rectangle of valid prefixes and suffixes with |X|, |Y| ≥ 2 on which (W) holds for every pair."
  The missing step: for a fixed Y with |Y| ≥ 2, a bound on #{x ∈ [U/b, U) : T(x, y) mod b^(2s+e) ∈ J_y for every y ∈ Y} in terms of
  the valuations of Y; (W) is membership in an interval, not a union of classes, so the carries couple the primes and the method of
  Theorem T′ does not apply. [J] (the author): (T′_W) holds, with a much smaller constant for the rectangles with (W) only.
- **[computed], the author's** (`W3/c4qt/`). Theorem C against the definition on every pair at every b in [7, 26] (40.2 million
  pairs, 0 mismatches; pairs with an (L)_p: 6 at b = 14, 489 at b = 26); random structured pairs at 214 bases (10,104) and a test
  aimed at (L)_p (792 pairs, 407 with (L)_p), 0 mismatches; Theorem R on 6,448 local maximal rectangles of kind (R-S) and 291,600 of
  kind (R-L), 0 failures. Largest congruence rectangles at every b in [7, 300], exact THROUGH Theorem C and CRT counts (checked
  against a definition-only search at b ≤ 26 and by direct scans of the witnesses at b = 35, 42): the largest |X||Y|/b^(s+e/3) with
  both sides ≥ 2 is 0.9967 (b = 300; for e = 1, 0.8860 at b = 24); rectangles with both sides ≥ 2 outside every separated family
  first at b = 35, at 54 bases ≤ 300, largest ratio 0.1484 (b = 126), always smaller than the best separated one at the same base;
  with a single suffix up to 0.4608 (b = 273). Part 2: exhaustive at b ≤ 26 (largest ratio of a rectangle with (W) only at s = 2:
  0.076, b = 24); W0 on random pairs at b < 400, W1 on every valid x at b ≤ 40, W2 on every prefix of X_W at b ≤ 41, W3 on every
  pair with (W) and not (C) at b ≤ 24 (largest gcd 12288 against U = 13824 at b = 24). Every mutant fails.
- **[computed], the referee's own** (`W3/c4qt-ref/`; from the pinned definitions, no code of the author's). Theorem C by
  definition on every pair at the pinned b ≤ 26 and b = 35 (every one of the 6.25·10¹⁰ pairs, 16,081 by (L)_7), at virtual bases
  including 1729 = 7·13·19, (91, s = 2) and (98, s = 2), and in the confirmation run at 4802 = 2·7⁴ (every one of the 1.107·10¹¹
  pairs, 239,617 with (C), 2,400 by (L)_7; 1 of 6 maximal rectangles outside every separated family; largest ratio 0.044): 0
  mismatches and never both at every run. At b = 35 by definition alone: 38 maximal rectangles, 30 outside every separated family;
  the largest with both sides ≥ 2 is 1666 × 5 (0.0594), the largest outside every separated family 3332 × 2 (0.0475), exactly the
  author's row. One prime at a time from the definition (p ∈ {2, 3, 5, 7, 13, 19}, a ≤ 5; the confirmation run for p = 19 at a ≤ 3
  and a = 4 with e = 0, up to 5.8·10⁸ pairs per case): 0 mismatches, never both. The class lemma over units mod p^k for
  p = 7, 13, 19, 31, 37, p^k ≤ 4000: every unit has exactly two roots, and two suffix classes share at most one prefix class
  (attained). Theorem R at one prime: every maximal rectangle of exactly one kind. Theorem T′: largest ratio with a nonzero suffix
  0.40; one-entry sides at most 0.40 and 0.06. Part 2: W0 on every pair at b ≤ 20 (466,734), W1 at b ≤ 40, W2 at b ≤ 41, W3 at
  b ≤ 20; P″ on every pair at b ≤ 16. Mutants, each failing as it must: (L) without η = as + ξ (first b = 14, (32, 1)); modulus
  p^(a−3ξ−1) (b = 14, (16, 7)); (L) dropped (b = 14, (32, 7)); Theorem R's (ii) with a − 2ξ₀ + 1 and the class bound 3; W0 with the
  right end b^(L−1) (1,724 failures); W1 with b^(e+1) (8.7 million); W2 without the size condition (9,565); W3 with K < U/b (554);
  P″ on pairs without (W) (first b = 7, (1, 3)).
- **Who checked what; not covered.** The referee checked every [P] step line by line and with its own programs (above). Not
  covered (its list): (T′_W) and every [J] part; the author's §5 table beyond the bases it ran; "no rectangle outside every
  separated family with both sides ≥ 2 at b ≤ 34", checked only for b ≤ 26; Theorem C at p^N ≥ 2⁶² in the one-prime test, and
  residues beyond its box when p^a > 2600; no Lean. Slips: the author stopped its own slow test twice and corrected a first
  Y = {0} example (b = 2¹², ratio 16) and a draft sentence before hand-back; the referee stopped a driver by its outer shell only
  (its children found and stopped), ran one comparison that tested nothing (replaced), and removed a cache folder it had written.

## C4.5 Conjecture 4: separated families, on which the cube window depends on the suffix alone and the join test is single-entry conditions plus one disjointness of digit sets; an implication from a sampling statement to "conjecture 4 as pinned fails under the Orthogonal Vectors conjecture"; a trade-off that rules that sampling statement out on every separated family UNDER TWO MODELLING ASSUMPTIONS; the exact largest all-pass rectangles at b = 17 to 32 (ours; written; four reports by one author, reports 1 and 2 refereed once, reports 3 and 4 twice, each time by a referee with its own programs; NEITHER a proof NOR a refutation of conjecture 4; the statement (Q) stays open; not in Lean) (2026-12-24, author 18:05–19:24 UTC, referee from 18:50 UTC, repairs confirmed 19:22–19:25 UTC; `W3/C4-Q.md`, `W3/C4-QS.md`, `W3/C4-QC.md`, `W3/C4-QE.md`; referee reports `W3/C4-Q-REFEREE.md`, `W3/C4-QS-REFEREE.md`, `W3/C4-QC-REFEREE.md`, `W3/C4-QE-REFEREE.md`; second referee of reports 3 and 4, 19:46–20:01 UTC, `W3/C4-QCE-REFEREE-2.md`; files `W3/c4q/`, `W3/c4qs/`, `W3/c4qc/`, `W3/c4qe/`, the four `-ref` folders and `W3/c4qce-ref2/`; amended 2026-12-24 with the second reading)

- **Limits first.** Conjecture 4 is open in both directions. Proposition E is unproved by anyone and, under the two modelling
  assumptions of the fourth report (both [J]), does not hold on any separated family. Nothing here gives an algorithm or a lower
  bound for the pinned statement. One author; reports 1 and 2 refereed once, reports 3 and 4 twice (the second time slowly, by a
  second referee with its own exhaustive programs and mutation tests, its verdicts written before it read the first referee's);
  no Lean. The referee's first line on the second report:
  "The implication of Theorem I is proved (after two small repairs below). It does NOT refute conjecture 4".
- **Report 1, `W3/C4-Q.md` (refereed; repaired; repairs confirmed).** Proved as stated (the referee's table): **Lemma S** (if
  b^e | x³, b^(s+e) | 3x²y and b^(2s+e) | 3xy², then n³ ≡ y³ (mod b^(L+s)) and the window of (x, y) is the window of (0, y)); the
  family conditions imply (S1)–(S3) WITH the factor 3 of 3x²y, 3xy² kept (the referee's defect 1: at p = 3 it gives one unit of
  slack); **Theorem P** (on F_x × F_y every condition of `JoinPasses` becomes a condition on one entry, except the disjointness of
  D(x) and S(y) = E(y) ∪ window(y)) and Corollary P′; **Proposition F** (explicit families for every b = P·Q with gcd(P, Q) = 1; the
  sizes count VALID entries, not live ones; the bound e^(Θ(b ln b)) for b = 3Q is asymptotic, as b → ∞ along b = 3Q, 9 ∤ b; b alone
  fixes s, e, L); **Proposition PP** (prime-power bases have no separated family with live entries); the single-entry statement
  (Q_S), its equivalence with (Q) inside one separated family, and "(Q_S) gives a yes to (Q)".
- **[computed], report 1.** Largest all-pass rectangles of complete lists: max min(|X|, |Y|) = 2, 2, 3, 5, 5, 7, 5, 5, 6, 6 at
  b = 17, 18, 20, 22, 24, 25, 28, 29, 30, 32; exhaustive at every base except 32, where 6 is a lower bound (run cut); the referee
  reproduced b = 17, 18, 20 exactly with its own program. The extremes come from shrinking the forced sets, not from control of the
  window. The frontiers agree with the independent-window model at every base up to 30 (not run at 32). Inside one separated family
  each at b = 30, 33, 34, 38, exhaustively: at most 2 × 1. From measured single-entry rates the predicted sides are 2^(−13) to
  2^(−25) at b = 57–300; [J] extrapolated, the families give large rectangles only from about b ≈ 3,000 on (a judgement; the
  referee checked its labelling only).
- **The referee's reading of the record (report 1, §5): C4.4 is NOT contradicted.** Its §6.1 is untouched (the model does not
  describe separated families, which §6.1 itself allows for); §5.3 is true as written; §8's sentence on equidistribution is true as
  an implication; Proposition Q is correct and its rate hypothesis is not met by encodings inside separated families; one sentence
  of §6.2 needs "with the window left to chance".
- **Report 2, `W3/C4-QS.md` (refereed; repaired; repairs confirmed).** **Proposition E** stated in full as a HYPOTHESIS (an
  encoding of Orthogonal Vectors into one separated family, with markers): a constant κ ≥ 1 and ε(d) → 0 such that for every
  d ≥ 2 there are, computable in d^κ operations, a base 5d − 3 ≤ b ≤ κd, moduli (Mx, My) satisfying the family conditions,
  residues, digits a₁, …, a_d and digit sets Z_D, Z_S, and randomized procedures PRE and SUF whose outputs satisfy (P1)–(P3) and
  (S1)–(S3), each succeeding with probability at least 2^(−ε(d)·d) on every input. **Theorem I** (proved after the referee's
  repairs: error 1/2 → 1/3 and a rational δ′): Proposition E and the pinned `conj4` together contradict the Orthogonal Vectors
  conjecture; the referee checked the quantifiers, the valid inputs, pass ⇔ orthogonal, the read-back, the cost cut and the
  simulation against the pinned text. Also proved: the variant E_det; the remark "a sampler of success 2^(−o(b)) at b = O(d)
  suffices" (the proviso b = O(d) is needed); remark (2) of Proposition E, repaired (b ≥ 5d − 3 for even d, b ≥ 5d + 2 for odd d);
  **Proposition G** (family G: P^(2s+e)·Q^e | x and Q^s | y); **Lemma Z and Corollary GZ** (if y³ < b^L the window is s zeros; for
  b^(1/3) < P < b^(1/2) family G has e^(Θ(b ln b)) suffixes with zero window); **Lemma R2** (a prefix whose D(x) begins with a given
  square string, in poly(b) operations; repaired hypothesis: every prime of Mx divides b). Where it stops: the statements (C) (prefix
  side, the cube list) and (E) (suffix side, the forced carries); the referee: precise enough to attack after fixing quantifiers;
  (C) at 2^(−o(b)) is implausible under the random-digit model (which gives 2^(−Θ(b))), (E) plausible.
- **Report 3, `W3/C4-QC.md` (refereed twice; the referees' points in director's notes dated 19:29 and 20:02 UTC at the head of its
  State section).** Proved: the bookkeeping (s ∈ [(b − 6)/10, (b + 3)/10], fixed by b; d ≤ (b + 3)/5; in family G the top-down design
  leaves (2s + e)·log_b P + O(1) levels undesigned, o(b) exactly when log_b P → 0 and Θ(b/ln b) for bounded P; the cube list is
  asserted there and true by the same estimate; "Lemma Z then fails" reads "Corollary GZ leaves only y = 0" [Second reading 2026-12-24, `W3/C4-QCE-REFEREE-2.md`: true for P ≤ b^(1/3 − ε) and large s, not at
  every finite b: "Lemma Z needs P > b^(1/3)" is false when e = 1, the threshold is b^(1/3 − e/(3s)); b = 33, P = 3, Q = 11:
  y = 1331 and 2662 have zero windows]); **Lemma A** (over
  all children of a node the newly final entry takes at most ⌊W/b^p⌋ + 2 consecutive values); **Lemma L** (the idealised line
  count; the referee: exhaustive over every κ and ℓ at 17 odd bases up to 101); **Corollary L′** as a statement about the
  IDEALISED one-step law only: its hypothesis is never met by the true digits (in 1,493 sampled nodes 3σ − 2τ was never constant
  over the children). [computed], not covered by the referee: random walks reach full depth in 6–35 % of walks at b = 101, 1–24 % at
  151, 0–7 % at 199; depth-first search with disjoint zones of 40 % each finds full prefixes at b = 100 and 200 (divisibility and
  markers ignored); [J] with the carry windows inside the free zone the worst case reaches only depth about 0.04·b < s. The missing
  carry-resolution statement (K) is "not yet precise enough to attack" (the referee: it needs a quantifier on b, the Mx-grid with
  the residue and the interval, a bound for the look-ahead, and the mechanism separated from the conclusion). The suffix sentence
  ("only P pairs on a line") is true (the referee's two-line proof). **Second reading (2026-12-24, `W3/C4-QCE-REFEREE-2.md`): every
  [P] statement confirmed, in sharper forms:** the undesigned levels exactly s − r = ⌈log_b(3(Mx(b − 1) + 2))⌉ − e (the O(1)
  below 2.57); the cube list proved with the same depth r, by concavity of the cube root (the first referee's constant falls
  slightly short; its conclusion is right); Lemma A with at most ⌈W/b^p⌉ + 1 values; Lemma L with −1/2 in place of −6
  (exhaustive over every odd b ≤ 1001); Corollary L′'s "b ≥ 94" reflects only the constant (the exact counts meet the need at
  every b prime to 6 in [5, 3001]). Correction: "the joint design controls both lists on the same levels" holds per list, not
  jointly (r free digits against 2r prescribed values).
- **Report 4, `W3/C4-QE.md` (refereed twice; the referees' defects in director's notes dated 19:29 and 20:02 UTC at the head of its
  State section).** Proved: the exact parameters (s and e fixed by b, e ≤ 1; a prefix has exactly s + e digits, a suffix AT MOST s, the
  referee's defect 1); **Lemma T0** (every rectangle on which Lemma S holds for all pairs lies in some separated family [Second reading 2026-12-24, `W3/C4-QCE-REFEREE-2.md`: read "on which
  the HYPOTHESES (S1)–(S3) of Lemma S hold for all pairs"; with the conclusion of Lemma S in their place it is false: b = 14,
  L = 3, s = 1, e = 1, X = {32}, Y = {7}]) in the form
  WITH v_p(3), for X, Y of nonzero entries inside the valid ranges, and false without v_p(3) (b = 30: X = {10449, 12393},
  Y = {20000}); **Proposition T** (α + γ ≥ (s + 2e/3)·v − 2t/3 at every prime, t = v_p(3); hence Mx·My ≥ b^(s + 2e/3)·3^(−2/3)
  and |F_x|·|F_y| ≤ 4·3^(2/3)·b^(s + e/3) unless one side has at most one entry: the family conditions remove about s + 2e/3 of the
  2s + e free digits, whatever the family; the referee's enumeration over every b in [7, 400]: 0 failures). **The conditional
  verdict, under TWO assumptions, both [J]:** (A), in the referee's precise form "for every sampler of cost poly(b) on F_x (resp.
  F_y), Pr[output good] ≤ b^O(1)·ρ^(2s − 2f_x − O(1)) (resp. ρ^(2s − 2f_y − O(1)))" (its design half fits Lemmas A, B1 and R2, none
  of which proves it; its probability half is pure model), and |D(x₀)| ≥ 2s − O(1) (the referee's defect 3: the first report's
  extremal rectangles use short D(x), so this assumption does real work). Under both: about 4s entries must be good, at most
  2s + O(1) can be designed, the two sampler densities multiply to at most 0.81^(2s − O(1)), and one of them is 2^(−Θ(b)), against
  the 2^(−o(b)) that Theorem I needs; more primes, prime powers and the zero-window option do not change the sum. What would evade
  it (the report): digits forced explicitly by the divisibility itself (none known), an encoding on rectangles where Lemma S fails
  but the window is controlled by other means, or a refutation of (A) [Second reading 2026-12-24, `W3/C4-QCE-REFEREE-2.md`: and rectangles with the congruence of Lemma S
  but without (S1), below] [2026-12-24, C4.6: such rectangles are classified and obey the same size bound (Theorem T′, refereed); what remains open is rectangles with equal windows without the congruence (see C4.7)]. (Q) itself is untouched: the restated (Q_S), with
  Mx = P^(2s+e)·Q^e and My = Q^s, is "a" sufficient statement for (Q), not equivalent to the first report's (Q_S) (it fixes family
  G); its model counts are [J]. **Second reading (2026-12-24, `W3/C4-QCE-REFEREE-2.md`): every [P] statement confirmed.**
  Proposition T's factor 4 is enough, with no hidden O(1); its tests: the valuation inequality over every v ≤ 8, s ≤ 40
  (56,946,440 points), every family at b ≤ 300 (1,711,135 exponent vectors; the largest |F_x|·|F_y|/b^(s + e/3) seen: 0.997);
  the smallest counterexample to T0 without v_p(3) is b = 9, X = {3}, Y = {3}. **Correction of scope (its defect 3):** with
  the congruence n³ ≡ y³ (mod b^(L+s)) of Lemma S's conclusion in place of (S1)–(S3), T0 is false (b = 14, X = {32}, Y = {7}).
  The mechanism: a prime p ≡ 1 (mod 3) with p ∥ b and e = 1, where z² + 3zy + 3y² factors mod p and gains one valuation in
  place of the condition of (S1). Every such pair found has a single suffix (exhaustive for b ≤ 26: only at b = 14 and b = 26);
  the referee's [J] that such rectangles cost one factor p more is NOT proved. So Proposition T as proved covers the rectangles
  that satisfy (S1)–(S3), and what would evade the conditional verdict has one more item: rectangles with the congruence but
  without (S1) [2026-12-24, C4.6: such rectangles are classified and obey the same size bound (Theorem T′, refereed); what remains open is rectangles with equal windows without the congruence (see C4.7)].
- **Who checked what.** One referee for all four reports, with its own transcription of the pinned definitions and no code of the
  author's. The referee's working time, measured by the director from the session's log: about 11 minutes on report 1,
  5 on report 2, 3 on the confirmation of the repairs and report 3 together, and 2.5 on report 4: the checks of reports 3 and 4
  are short, and "refereed once" means no more than that for them. (The heading "Repairs confirmed (… 19:22–19:30 UTC)" in two
  referee reports carries a typed end time; that turn ended at 19:25 UTC.) Not covered: report 1, §2 beyond b = 17, 18, 20, the window sweeps and model rows, §5's rates and extrapolation (labelling
  only), the §6 leads; report 2, the author's [computed] runs and §5; report 3, the walks and searches, the slope remarks, the [J]
  parts; report 4, the model counts of §3 (labelling only) and the [J] claim that shortening a list costs a digit. **The second
  referee of reports 3 and 4** (19:46–20:01 UTC; its own transcription of the pinned text; verdicts written before it read the
  first referee's): exhaustive tests of Lemma A (every node at every depth for b in [7, 40] with the pinned parameters, 867,318
  nodes, and 540,230 nodes with virtual parameters), Lemma L (every odd b ≤ 1001, every ℓ and κ), Corollary L′ (every b prime
  to 6 in [5, 3001]), T0 (every valuation profile at b in [7, 40], sets of at most two profiles), Proposition T (above) and the
  bookkeeping (every b ≤ 10⁵; every split with b ≤ 3000); sampled only in the square and cube design test for large b^r. Its
  mutation tests each fail as they must (Lemma A with +1, first at b = 12; Lemma L with −0, first at b = 9, ℓ = 8; T0 without
  v_p(3), at b = 9; Proposition T without −2t/3, at b = 36 for the valuations and b = 72 for the product; the design depth
  r + 1, first at b = 57). Not covered by it: Proposition E and its assumptions, (K), the model counts, the walks and searches,
  a proof that Proposition T extends to the rectangles of its defect 3, the true digits in Corollary L′. Against the first
  referee (its §5): agreement on every verdict of truth; the Proposition T numbers agree (0.120 of the bound in both); the first
  referee's tests of Lemma A and T0 were random samples, and it ran no mutation tests.
- **Leads of the director that were wrong.** The first brief's premise that an equidistribution theorem would answer (Q) with no
  (it cannot be used where the window digits are constant along x, as on separated families); and the joint design of the top
  digits of x² and x³ digit by digit, wrong in the places the third report lists (the count per node is not uniform over offsets;
  the slopes are 2m and 3m², not 2c² and 3c³; the leading digits tie the zones to the mantissa range; the claimed depth is below s;
  the sharper form holds only for the idealised law). The director's decision: no fifth leg; the line stops here.

## F12S.19 Conjecture 12 in Lean, integration INT12: rounds 11 and 12 integrated; `conj12_of_remaining18`, 13 hypotheses; audited (independent rebuild from empty, own statement comparison at the level of kernel terms, second kernel on the WHOLE integrated tree): VERIFIED WITH RESERVATIONS. A Lean check of the ASSEMBLY of the written proof of conjecture 12 from 13 named hypotheses; NOT a Lean proof of conjecture 12. (2026-12-24; builder 11:17–11:43 UTC; audit run of record 12:05–14:48 UTC, second kernel 14:48–17:18 UTC, report closed 17:27 UTC; eventeo; `F12S/conj12s/AUDIT-INT12.md`, `F12S/conj12s/NOTES-INT12.md`; the auditor's evidence folder is not published)

- **What it is.** The final theorem `F12S.conj12_of_remaining18 : F12S.Remaining18 → Niceness.conj12` (closed, one binder; axioms exactly
  [propext, Classical.choice, Quot.sound]). `Remaining18` has exactly 13 fields, each Expr-identical to the `Remaining11` field of its name:
  `c12_1`, `c12_9`, `c12_44`, `c12_15E`, `c12_16`, `c12_13`, `c12_64`, `c12_65o`, `c12_67`, `c12_68`, `c12_41`, `c12_35`, `c12_40`. The two new
  discharges: `c12_34 := F12S.R11.c12_34_R11`, `c12_39 := F12S.R12.c12_39_R12` (`Field34`, `Field39` term-equal to the fields they fill);
  every other argument of the stage maps is a bare projection. In Lean, audited and integrated: six hypotheses proved (`c12_69`,
  `c12_55s`, `c12_62`, `c12_32`, `c12_34`, `c12_39`) and one DERIVED (`c12_63i`, from `c12_67` and `c12_68`, which remain hypotheses) [2026-12-25: integrated and audited in INT13, 11 hypotheses: see F12S.23].
- **The builds.** The builder's incremental build: the 153 round modules, the two stage files and `CheckAll`, 11:17:20 to 11:43:02 UTC.
  The audit's run of record: 1,097 modules from empty in its own folder, 12:05:03 to 14:45:48 UTC, each exit 0, no error and no sorry,
  none of the builder's compiled files used; the heaviest compile `MixedLedger` (9.44 GiB peak); the axiom checks 18 of 18 OK (`CheckAll`:
  167 lines, 161 exactly the three, 3 a proper subset, 3 none, all as in INT11 or the exact three). The auditor's own check file: 48
  checks true and the four negative controls false. The 153 round modules byte-identical to the round audits' lists and to the rounds'
  sources; against the INT11-audited snapshot: 1,123 files identical, 12 changed (each judged), 184 new, 0 gone.
- **The second kernel, verbatim: "Checked 74264 declarations with no errors"** (nanoda, one thread, 14:48:02 to 17:18:08 UTC, exit 0,
  on the export of the run of record, sha256 39202dbd706bd87f14dd1754b5a5951f6341b393ec3c4d4455aed80967d61af8); it printed the final
  theorem and admitted exactly the three axioms. **This closes INT11's reservation 5**: INT11's final theorem `conj12_of_remaining16` lies
  inside the closure checked, and every INT11 file is byte-identical in this tree. What stays trusted is nanoda itself.
- **The reservations that remain** (the audit's 2 to 6): (2) 24 raised-limit `set_option` lines of rounds 11 and 12 (`maxHeartbeats` up
  to 10,000,000, `maxRecDepth` up to 100,000), resource limits only; (3) round 12's false frozen inner statement K1 `count2` (false at
  P = 1; its negation and the corrected `count2'` are proved, `count_end` uses `count2'`; the final theorem does not use the false
  statement); (4) the rounds' route deviations and the sampled reading of bodies (rounds 11 and 12); (5) INT11's reservation 3, unchanged:
  the round-9 draft hash is not recorded; (6) the round files are elaborated with bare `lean`, not with `autoImplicit` off (the two new
  stage files were). INT11's wording reservations 1, 2, 4 are repaired in this tree.
- **What it rests on** (trusted, not audited here): the round audits for the mathematics behind each discharged field; Mathlib; the
  conjectures' author's package at the pinned revision; the Lean 4.36.0 kernel. **Not covered:** the truth of the 13 hypotheses; the proof
  bodies of rounds 11 and 12 beyond kernel acceptance; the faithfulness of the round Lean to the written texts; the `autoImplicit`-off
  elaboration of the 153 round files; the generators of rounds 11 and 12 (not run by the auditor); nanoda's own correctness.
- The builder's slip (a first start reached INT11's folder on the build machine; only a log there changed, its hash equal to the
  package copy): confirmed harmless by the auditor.
- **The published package** is now this audited tree (a snapshot of 1,319 files; every manifest row matches). Its README status paragraph
  was brought to the audited state by the recorder (status text and the generator's "integration not yet audited" labels; no `.lean`
  file, manifest or report touched). Still not a Lean proof of conjecture 12.

## Z12.5 Odd admissible prime powers (N2): the ten lemmas that replace the outside package's uses of b = 2^k are proved and refereed; the existence statement for odd prime-power bases is NOT proved, and the list of what is missing stands (ours; written; one referee with its own exhaustive checks; not in Lean) (2026-12-24, referee 12:24–12:34 UTC; `Z12/N2-ODD-PRIME-POWERS.md` (§§0, 2, 4), `Z12/N2-REFEREE.md`, `Z12/n2-ref/`; of `Z12/n2/` only our programs and the check output are published)

- **Limits first.** N2's statement (there are c > 0 and B with #nice(b) ≥ c·M(b) for every odd admissible prime power b ≥ B) is not
  proved by anyone. Every statement about the outside Lean package and the outside paper in the report is [L] (read as text; nothing was
  compiled for odd p). Missing, as the report's §4.2 lists them: M1, odd-p versions of the regenerated layer's statements D1 to D6 with
  checkable proofs (D4 and the bulk of D6 not checked line by line by anyone here for any p); M2, which further statements of that layer
  are needed (D7 to D10), undetermined by text; M3, the sizes expressed through s, not re-derived; M4, the archive's own pass-through of
  the dyadic hypotheses, not re-read with p; M5, the constant, not re-derived. In the referee's judgement these, not the ten lemmas, decide
  N2: above all the second sub-digit-scale argument with q⁶ | b (the report's D10), which for b = p or p² has no analogue and no
  replacement yet; the sizes; the regenerated layer D1 to D6. Who checked what: one author, one referee; no Lean for odd p.
- **The verdict:** all ten lemmas, every part and Corollary 2.9′ "proved as stated"; "No lemma is 'not proved' and none needed a repair of
  substance." Two editorial points: u₁, u₂ are read as natural numbers in Lemma 2.5; b = p² (9, 49, 169, …) is the other case without a
  scale besides the primes. The lemma numbers run one ahead of the section numbers (§2.6 holds Lemma 2.7, and so on).
- **The lemmas that carry weight** (in the referee's sorting): **Lemma 2.7** (the count by valuations that replaces the package's low
  initialisation, which needs a scale q with q³ | b; the only new argument of substance; it costs a factor 2); **Lemma 2.10** (the net of
  dual functions with uneven blocks: no arithmetic condition on b beyond a threshold, as in the package); **Lemma 2.2** (the bands: a
  fourth band, len n² = 2L, len n³ = 3L, exactly when b ≡ 0 mod 5, and the only band for b = 5^a); **Lemma 2.9 and Corollary 2.9′** (root
  counts for the low transfer; the constant √12 at p = 3, absorbed: the package's constant 2 survives); **Lemma 2.6** (the alphabet sum
  without the even split, b ≥ 2 only). **Lemma 2.1:** which odd prime powers are admissible: p = 3 only with a ≡ 2 mod 4; every power of
  5; an odd prime p is itself a base iff p = 5 or p ≡ 9, 13, 17 mod 20. Bookkeeping: Lemmas 2.3 (a non-empty digit-sum class), 2.4
  (|A_b| ≥ b^(L−2)), 2.5 (denominators prime to p), 2.8 (valuation facts for p-scales).
- **[C] The referee's enumerations** (own program, exact integers unless stated), "0 failures" everywhere: Lemma 2.1 on 40,080 pairs
  (p, a); Lemma 2.2 at every 2 ≤ b ≤ 1200 (brute force to b = 16); Lemma 2.3 on 50,000 bases; Lemma 2.4 at 228 bases 64 ≤ b ≤ 1200
  (smallest |A_b|/b^(L−2) = 5.38); Lemma 2.5 with exact fractions; Lemma 2.6 on a grid (2,461,304 points, the equality case attained);
  Lemma 2.7 at 24 odd prime powers (658 cases); Lemma 2.8 (a)–(h); Lemma 2.9 and 2.9′ (123,248 and 457,192 cases); Lemma 2.10's steps 1, 2
  on instances. Four mutation tests are rejected, as they must be (three bands only; the wrong cube fibre; the p ≥ 5 bound at p = 3; the
  wrong residue in Lemma 2.3).
- **Not covered by the referee:** every [L] and [J] item of §2 (among them whether each Lean consumer goal is the inequality the table
  writes); §2.9 (sizes) entirely; §§1, 3, 4; the outside package and paper. Lemma 2.10 is an existence statement with a non-explicit N.
- The judgement of `Z12/CONSEQUENCES.md` §3 (N2: "yes in writing, with work; not in Lean without a new base layer") stands as a judgement.

## TL.4 The exact one-step law of the tree at b = 2q (Propositions S and G: ours; proved; refereed once with the referee's own enumeration); the attempt to carry the tail law above 0.085·b did NOT close: no new range (not in Lean) (2026-12-24 12:11–12:21 UTC, referee 12:24–12:26 UTC; `W3/TL-2Q-JC.md` (a dated director's note at the head of its State section carries the referee's D1 to D3), `W3/tl2q-jc/`, `W3/TL-2Q-JC-REFEREE.md`, `W3/tl2q-jc-ref/`)

- **Limits first.** Nothing above d ≤ 0.085·b is proved; TL.3 stays the range. §§4 and 5 of the report (the budget table, the
  inequality (SPLIT)) are accounting and judgement and were NOT refereed as proofs. Who checked what: one author, one referee for §§1, 2
  only; no Lean.
- **Proposition S (the one-step law)**, clause by clause as the referee lists it, each "proved as stated": (a) the digits i of the child,
  y ≡ α·x + γ (mod q), α = 3r₀/2 a unit (from depth i = 1); (b) unit nodes: the forced parities, the bijection t ↦ (x mod q, t mod 2), the
  count c(w) = Σ_(π′)(q − u_(π₂) − u_(π′) + r_(π₂π′)(γ)) − D_w; even nodes: c(w) = 2(q − u_(π₂) − u_(π₃) + r_(π₂π₃)(γ) − [π₃ = π₂]·D_w), the form
  of §1 (§0 printed it without the factor [π₃ = π₂], which is false: D1); the diagonal D_w ∈ {0, 1} for α ≢ 1, and D_w = f_(π₂)·[γ ≡ 0]
  when α ≡ 1; (c) the mean of the overlap r over γ; (d) for i ≥ 2, the next forced square and cube parities (it needs i ≥ 2); the twins
  (for a unit node, t and t + q have the same square letter and opposite next square parity).
- **Proposition G** ("proved as stated", for i ≥ 3; it fails at i = 2, as the statement excludes): the shift γ of the child t′ of a node of
  depth i − 1 is 3r₀ρ₁t′ + κ₃(t′) − ακ₂(t′) mod q, with ρ₁ the digit 1 of N mod q and κ₂, κ₃ explicit carries.
- **[C]** The author's enumerations (full trees at b = 10, 14, 22; Proposition G in random checks) and the referee's own program on full trees
  at b = 10, 14, 22, 26, 34 (from 337 to 23,636 nodes, up to 803,624 checks per clause, "0 failures"; the author's node counts reproduced);
  the two mutation tests fail as they must (the even-node count without the factor; Proposition G at i = 2).
- **The director's leads, as the referee judges them:** lead 1's correction is true (under the sequential measure the new square letter
  is not uniform on its free set); lead 2's correction is true (the two sets are all used letters of a parity, square and cube letters
  together); the report's statement that the shift γ is not close to uniform is NOT established (its one structural reason is false, D2:
  on the subtree ρ₁ ≡ 0 the shift depends on the new digit through the carries); what remains is data at small q and a judgement.
- **[J], labelled:** the author's accounting: the bottleneck is the split of a node's children by the next forced square parity; with a
  fair split and the crude overlap the parity count would close to y₁ = 0.218, d ≤ 0.109·b; with the exact overlap to y₁ < 1/3 (d < b/6);
  b/5 fails by far. The open inequality **(SPLIT)**: "for every θ > 0 there is q₀(θ) such that for q ≥ q₀(θ), every λ in a compact range
  and every 2 ≤ i ≤ y₁q: Σ_(w∈N_i) e^(λΔ(w))·|D(w)| ≤ θ·Σ_(w∈N_i) e^(λΔ(w))·c(w)" (with the quantifier on q, D3), which the author does not
  claim to be simpler than (P_par).
- **Not covered by the referee:** §§4–5 as proofs; the budget script; the author's programs; Proposition G beyond the depths of its
  full trees.

## TL.3 The weak tail law at b = 2q for every depth d ≤ 0.085·b, by counting the parity-unbalanced nodes (ours; written proofs; refereed in two rounds by one referee with its own enumerations; large bases only: ln b ≥ 2,760; a PARTIAL range: the depth b/5 that an existence proof needs is NOT reached, and this method cannot reach it; not in Lean) (2026-12-24, report to 11:50 UTC (repairs 11:13–11:36 UTC), referee round 1 to 11:12 UTC, round 2 11:51–11:56 UTC; `W3/TL-2Q-BP.md`, `W3/tl2q-bp/` (without the superseded copy of the report kept there by the referee, not published), `W3/TL-2Q-BP-REFEREE.md`, `W3/tl2q-bp-ref/`)

- **Limits first.** Large bases only (ln b ≥ 2,760; nothing for smaller b). A partial range: d ≤ 0.085·b; the method's own limit is
  near 0.09·b (c < 0.0878 recomputed by the referee; c < 0.0901 with the distinctness bound, the author's computation, not
  recomputed); b/5 is not reached, and **no existence statement for bases 2q follows.** **Not proved:** the range above 0.085·b up to
  b/5; the hypotheses of Corollary B‴ and (B″); the two inequalities (W1), (W2) of the weight route; the arithmetic of §5 and §8.4 is
  [J] (each "fails" follows from a stated accounting and is not a proof that no route closes); the author's judgement that b/5 needs a
  joint control of square and cube letters, [J]. Who checked what: one prover, one referee (two rounds, its own programs for Lemma C″,
  Lemma P1 and Proposition P2); no second referee; no Lean. False statements met on the way, for the record: the first report's premise
  in §5 (the referee's D1, repaired); two statements of a lead on Lemma P1 (the case i = 1; an exact formula for the distinctness of
  the letters, refuted by enumeration).
- **Theorem P** (the referee: "proved as stated"): |T_d(2q)/M_d(2q) − 1| ≤ 4·q^(−0.0158) for every 1 ≤ d ≤ 0.17q = 0.085·b once
  ln b ≥ 2,760, with the referee's corrected numbers (D7: F = 0.004195, not 0.004200, the room condition holding from q ≥ 6,458; D8:
  δ₃ = 0.015782, written rounded up as 0.0158, the proof having room). It rests on Theorem A′ (hence TL.2's Theorem A, Theorem R′ and
  Proposition TV) and on Lemma P1, Propositions P2, P3, Corollary C♮1, Proposition U♮ and Corollary B^par. **New in kind**, in the
  referee's words: "it is the first range in this line beyond the worst-case limit (2 − √3)/4·b, and it gets there by bounding the
  number of parity-unbalanced nodes through a large-deviation count over all residues (the digit parities of N², N³ form a nearly fair
  chain given the 2-adic part, Lemma P1), not by a bound valid for every letter set." TL.2's bound 3·q^(−1/6) remains the better one for
  d ≤ b/16.
- **Lemma P1** (proved as stated; q ≥ 5 prime, b = 2q, e ∈ {2, 3}, μ mod 2^j fixed, ρ uniform on the units mod q^j, N = CRT(μ, ρ), d_i the
  base-b digits of N^e mod b^j, π_i their parities): (a) π_i is determined by μ and the lower digits; (b) for 1 ≤ i ≤ j − 1, given the
  lower digits, d_i is uniform on the q letters of parity π_i; (c) for 2 ≤ i ≤ j − 1, π_i is flipped by bit 1 of the previous letter
  (π_i = β_i ⊕ (k_(i−1) mod 2)), so it is 0 with conditional probability (q ± 1)/(2q). The exclusions i = 0 in (b) and i = 1 in (c) are
  necessary (the referee's mutation test fails there, 16 + 16 failures). **Proposition P2** (proved as stated): the two Chernoff bounds
  for the signed parity sum S, P(S ≥ s) ≤ m(λ)^(j−2)·e^(−λ(s−2)) and, with the distinctness of the letters, the same times
  exp(−κ_q(λ)·[(j² + s²)/4 − 3j/2]/q). **Proposition P3** (proved as stated): for 3 ≤ j ≤ y₁q, #{v ∈ N_j : |u₀ − u₁| > aq} ≤ 4e^(2λ+2)·
  e^(−f₁q)·M_j when F(y₁, a, λ) = f₁ > 0 (the constant could be 4e^(2λ+1)).
- **The reductions and tools, each "proved as stated"**: Proposition W (Theorem R′ with weights below the top block and a forbidden list
  on it); Lemma C″; Proposition U (the one-step relation in additive form, no lower bound on T); Corollary B″ with
  **(B″) #{v ∈ N_j : I_h(S(v)) > q/1600 for some 2 ≤ h ≤ n″} ≤ q^(−2)·M_j for b/16 − n″ < j ≤ b/5 − n″** and "(B′) implies (B″)" (after a
  notational repair); **Theorem A′**: |T_d/M_d − 1| ≤ 3·q^(−1/30) for every d ≤ 0.066·b, PE's worst-case method at its limit
  (2 − √3)/4; Lemma C♮; Corollary C♮1 (parity alone suffices below depth q/3); Corollary C♮2; Proposition U♮; Corollary B^par (the weak
  tail law for d ≤ y₁q from the one count (P_par)); **Corollary B‴, CONDITIONAL**: if **(B‴) #{v ∈ N_j : |u₀ − u₁| > q/50, or I_2(S(v)) >
  q^(0.7), or I_3(S(v)) > q^(0.7)} ≤ q^(−3)·M_j for ⌊0.066·b⌋ − n < j ≤ 0.4q − n**, then |T_d/M_d − 1| ≤ 4q^(−1/30) for every d ≤ b/5 (at most
  eleven linear statistics); Lemma C^ω.
- **[C]** The reach of the method: y₁ < 0.1757 (c < 0.0878), recomputed by the referee; with the distinctness bound y₁ < 0.1803
  (c < 0.0901), the author's computation, NOT recomputed. Lemma P1 and Proposition P2 enumerated by the author and by the referee's own
  program (written from the statements only): every μ mod 2^j and every unit ρ mod q^j at (q, j) = (5, 6), (7, 5), (11, 4), (13, 4),
  (17, 3) and further small pairs, "0 failures"; P2's bounds against the exact tails, "0 violations" (largest ratio 0.857); the mutation
  test fails as it must. The referee's Lemma C″ checks (small parameters and n = 3 at b = 34, 38: 0 failures). The author's exact counter
  at b = 22, 26, 34 equals the recorded counts; its balance statistics (§6) were not recomputed.
- **Not covered by the referee:** the F_κ route and its reach; the scripts of §8.4 and their outputs; the model bound of §8.2 in detail;
  §9.4's own enumeration and the ratios of the false formula; §9.5 (leads); §6's balance statistics; Hoeffding's inequality [L]; an
  explicit b₀ beyond "ln b ≥ 2,760 and large enough".

## F12S.18 Conjecture 12 in Lean, round 12: the hypothesis `c12_39` (no nice two-run number in base 9·2^i + 1 for i ≥ 58) proved in Lean from its written proof as a stand-alone theorem, audited (independent rebuild from empty, own statement comparison at the level of kernel terms, second kernel): VERIFIED WITH RESERVATIONS; not in the integrated tree. This is not a Lean proof of conjecture 12. (2026-12-24 09:14–10:36 UTC (four builders), audit phase 2 10:40–11:11 UTC; eventeo; `F12S/r12-work/AUDIT-R12.md` ("Phase 2"); the sources, notes, design and the auditor's evidence folder are not published)

- **The theorem:** `F12S.R12.c12_39_R12 : Field39`, no hypothesis, axioms exactly [propext, Classical.choice, Quot.sound]; `Field39`'s
  body is Expr-equal (alpha and strict) to the type of the package's field `c12_39` (∀ i, 58 ≤ i → no two-run nice root in base
  9·2^i + 1). 89 modules, 11,532 lines.
- **The rebuild:** a new tree from empty, 90 modules (the 89 and the package's `LayerSin`, compiled from source), every one exit 0,
  10:40:53 to 10:54:22 UTC; sources hash-checked; none of the builders' compiled files used. Of the 36 sketch theorems 35 are IDENTICAL
  as text and Expr-equal (alpha and strict) as compiled; the 36th is K1 (below). Grep of the sources: no forbidden construct.
- **The second kernel accepted:** nanoda on the closure of `c12_39_R12`: "Checked 54387 declarations with no errors", exit 0, with
  exactly the three standard axioms.
- **The reservations.** **R1: one frozen statement is false and is not proved.** The inner statement K1 `count2` of the frozen
  design is FALSE as frozen (at P = 1) and is not proved as frozen; the builder proved its negation (`k1_count2_false`, Expr-equal to
  ¬ the frozen statement) and the corrected `count2'` (the frozen statement with one added hypothesis `0 ≤ Bq`), which is what the
  written text's step states and needs; its only user, `count_end`, calls it with P = 2^kcnt ≥ 2^55 and discharges `0 ≤ Bq`. "The
  written text is not false": it states the bound with a nonnegative explicit error; the freeze generalised it and lost the
  nonnegativity. The auditor's own slip: its phase-1 reading had judged K1 true, by a derivation that assumed `Bq ≥ 0` without
  checking it. "The final theorem is unaffected." Every other frozen statement is proved exactly as frozen. **R2: raised limits:** 12
  `set_option` lines, not the seven the builders' notes name (two file-level in the contributed `R12Local`, ten scoped to one
  declaration each: `maxHeartbeats` from 400,000 to 10,000,000, `maxRecDepth` 10,000); all finite resource limits, none weakens
  checking. **R3: routes:** several legs take routes other than the text's; each is inside a proof whose statement is frozen and
  kernel-checked twice, so none changes what is proved. **R4: sampled reading:** as in rounds 10 and 11, the proof bodies were
  sampled, not read line by line; the earlier rounds' compiled modules come from their audited from-empty trees, not rebuilt.
- **The deviations, as the audit judges them** (each "no change" to what is proved): C4 and C5 compute r = m/gcd(hX, m) (the same
  number); C5 uses the grid's values directly; L5 and L8 import round 11's modules (audited); L4 restates two round-8 lemmas and
  proves them; L14, L17, V2 import modules of this round (acyclic); L28 uses `c7_pairs` with `five` (the same content); L16, L18, L20
  import audited round-10 modules; K3 uses a weaker sine bound with a different constant that still closes (margin .0036 against
  the text's .0074); V3 `arc_hit` takes another route to the same frozen statement (a hit within m/500 of the midpoint instead of
  .001m); the N1 tables are kernel evaluations.
- **What it rests on:** rounds 8 and 10 (audited, integrated); four modules of round 11 as proved lemmas (`R11Y1Cert`, `R11M2Cross`
  with `R11M1Seg7`, `R11M1Quad`; audited as part of round 11's stand-alone theorem, NOT integrated; the field `c12_34` is not used);
  the package's `LayerSin`; Mathlib and the conjectures' author's package (the pinned builds, trusted, not audited here); Lean's
  kernel, cross-checked by nanoda for this closure.
- **Not covered:** a line-by-line reading of the proof bodies; rebuilding rounds 8, 10, 11, Mathlib and the author's package; the
  builders' own comparison scripts; elaboration with `autoImplicit=false` (all statements are strictly Expr-equal to the sketch);
  the README wording after an integration (none was done).
- **The wording that holds now:** six hypotheses proved in Lean as stand-alone theorems (`c12_69`, `c12_55s`, `c12_62`, `c12_32`,
  `c12_34`, `c12_39`) and one DERIVED (`c12_63i`, from `c12_67` and `c12_68`, which remain hypotheses), each audited. The integrated and
  audited tree (F12S.16) is the one before rounds 11 and 12: it has 15 hypotheses, `c12_34` and `c12_39` among them; integrating both
  rounds would leave 13, and that is not done. [Superseded 2026-12-24: integrated and audited, see F12S.19.]

## TL.2 The weak tail law at b = 2q for every depth d ≤ b/16 (ours; written proofs; refereed once with the referee's own enumeration, three wording defects repaired and confirmed; the one outside ingredient replaced by a base-free estimate of ours, written by the referee and read a second time by an independent reader; large bases only: ln b ≥ 2,760; the range b/16 < d ≤ b/5 that an existence proof needs is NOT covered; not in Lean) (2026-12-24, report repaired 09:40 UTC, referee 09:25–09:41 UTC, second reading of Proposition TV 09:51 UTC (tests completed by 10:18 UTC); `W3/TL-2Q-PE.md`, `W3/tl2q-pe/`, `W3/TL-2Q-PE-REFEREE.md` (§§1–9), `W3/tl2q-pe-ref/`, `W3/TL-2Q-TV-READER.md`, `W3/tl2q-tv-reader/`)

- **Limits first.** Large bases only: ln b ≥ 2,760, a base of about 1,200 decimal digits; nothing is claimed below it. The threshold
  comes from Proposition TV's hypothesis τ(P) ≤ b^(m/16) and the constants of the chain, not from an attempt to make it small; every
  base of TL.1's tables is far below it, so the data and the theorem do not overlap. Depths d ≤ b/16 only. **Not proved:** the
  inequality (B′) (the count of nodes whose letter set is not balanced); hence the tail law for b/16 < d ≤ b/5, and b/5 is what an
  existence argument needs: **no existence statement for bases 2q follows.** [Superseded 2026-12-24: the proved range is now
  d ≤ 0.085·b, see TL.3; TL.2's bound stays the better one for d ≤ b/16.] Also not proved: the tail law in form (a) with the
  constant (b − 4)/(b − 1) seen in TL.1's data; items 1 (beyond the Laplace identity), 2, 3, 4 of the report's §5 (judgements and routes,
  read, not refereed). Only bases b = 2q with q ≥ 5 prime. Who checked what: one prover, one referee with its own programs, one second
  reader for the referee's own proposition; no Lean; no second referee for Lemma C and Theorem A.
- **Theorem A** (the referee: "proved as stated"; with Proposition TV without [L]): for every prime q with ln(2q) ≥ 2,760 and every
  1 ≤ d ≤ b/16 (b = 2q), |T_d(2q)/M_d(2q) − 1| ≤ 3·q^(−1/6): the weak tail law on a linear range of depths (TL.1 had it for d = o(√b),
  Lemma Z, which covers the depths below 12·log₂ q here). The threshold 2,760: the reader's §4 recomputation with Proposition TV's
  constant (2,759.7 at d = 41, the maximum over 41 ≤ d ≤ 10⁵).
- **Lemma C (the contraction)** (proved as stated): for n ≥ 2, |U| = 2j, F′ = b − 2j − 2(n − 1), f_min ≥ 2n and every class c mod 2^n,
  g_n(U; c) = g_(n−1)(U; c mod 2^(n−1))·(F′(F′ − 1)/b²)·(1 + θ), with |θ| ≤ Λ·(2D/F′ + max(D², F′)/(F′(F′ − 1))), Λ a product of n − 1
  factors, one per level 2^h, each of size (imbalance of the free letters between sibling classes mod 2^h)/(number of free letters);
  proved by a sign-reversing involution on the lower digits. The referee's own enumeration (written from the statement only): every
  even-size U and every class at b = 10, n = 2 (416 cases) and b = 14, n = 2 (35,968), adversarial cases at b = 14, 22, 26 with n = 3, 4:
  0 failures, |θ|/bound ≤ 0.60; a mutation of the involution fails in 20 of 20 cases, so the checks are not vacuous.
- **Theorem R′** (TL.1's Theorem R with any block length 1 ≤ n ≤ m − 1), **Corollary A1** ((PE) of TL.1: |η_(j,n)| ≤ 7·q^(−1/6) for
  42 ≤ j + n ≤ b/16), **Corollary A2** (for d ≤ b^(1−δ) the ratio T_d/M_d is frozen from depth 12·log₂ q on, up to b^(−A) for every A):
  proved as stated. **Theorem B and Corollary B′ (i), (ii)**: proved as stated, as CONDITIONAL statements: given
  **(B′ on J) #{v ∈ N_j(2q): U(v) is not κ-balanced} ≤ q^(−2−2log₂(1/ε))·M_j(2q) for every j ∈ J and all b = 2q ≥ b₁**
  (quoted from the report), on J = [b/16 − n_κ, (1 − ε)q], the bound |T_d/M_d − 1| ≤ 4·q^(−1/6) holds for every 1 ≤ d ≤ (1 − ε)q (and
  (PE) with 9·q^(−1/6)); "(B′) is the missing inequality of this route, not shown to be necessary". The exact Laplace identity: proved.
- **Proposition TV** (the referee's, its §3): let b ≥ 3, m ≥ 1, 5m ≤ r ≤ 5m + 5, B = b^m, P = b^r, x uniform in [0, P), a = x mod B,
  C(x) = (⌊x²/P⌋, ⌊x³/P⌋) mod B; if τ(P) ≤ b^(m/16), then the total-variation distance of (a, C(x)) from uniform on (ℤ/B)³ is at most
  16·b^(−m/16); at b = 2q this holds for every m ≥ 1 once ln b ≥ 77. The outside paper on conjecture 3 proves an estimate of this kind
  in its prime-power section only and uses the prime power only in a divisor count. Written by the referee of this line and READ A
  SECOND TIME, line by line, by an independent reader: "Proposition TV: proved as stated [P]. Every step holds as written; the
  constants are right, and the final 16 is reached (the sum is 15.43). No repair is needed." (The reader remarks that about 10.8
  would do; it does not propose to change the statement.) The reader's tests (own programs, 0 failures): exact energies two ways at
  b = 6, 8, 9 (= 3 with m = 2), 10, and 14 (formula only; the report's b = 14 row is filled, no per-(h, l) violation); the Gauss bound for every P ≤ 400 (21,413,400 cases) and sampled larger P, with a mutation
  that fails; gcd facts, the Fejér tail, the constants. The final inequality cannot be tested where it is non-vacuous.
- **The effect on TL.1:** the statements labelled "[P given L]" there (Theorem R, Corollary R, the chain) hold without [L], with the
  thresholds of the reader's §4 (Corollary R: ln b ≥ 10,106 for d ≥ 12, ln b ≥ 2,586 for d ≥ 42). The labels inside the reports stay
  "[P given L]" (the director's dated notes at their heads say why); the record says proved, with who read what above.
- **Not covered by the referee:** §5 items 1 (beyond the identity), 2, 3, 4; the model estimate of the (B′) paragraph; Lemma Z with a
  forbidden list; the author's programs; η_(j,n) on exact trees at n = 3, 4; an explicit b₀ for Theorem B and Corollary A2; a numerical
  test of Theorem A (impossible at b ≥ e^2760). Not covered by the reader: the rest of Theorem R/R′, Lemma C and the rest of Theorem A.

## F12S.16 Conjecture 12 in Lean, round INT11: the stand-alone theorems of rounds 6 to 10 integrated; `conj12_of_remaining16`, 15 hypotheses; audited: VERIFIED WITH RESERVATIONS. A Lean check of the ASSEMBLY of the written proof of conjecture 12 from 15 named hypotheses; NOT a Lean proof of conjecture 12. (2026-12-24; audit written by 09:36 UTC; eventeo; `F12S/conj12s/AUDIT-INT11.md`, evidence `F12S/conj12s-audit7/`)

- **What it is.** The final theorem `F12S.conj12_of_remaining16 : F12S.Remaining16 → Niceness.conj12` (one binder, closed, axioms
  exactly [propext, Classical.choice, Quot.sound]); `Niceness.conj12` is the conjectures' author's constant at the pinned revision.
  `Remaining16` has exactly 15 fields, each Expr-identical to the `Remaining11` field of the same name: `c12_1`, `c12_9`, `c12_44`,
  `c12_15E`, `c12_16`, `c12_34`, `c12_13`, `c12_64`, `c12_65o`, `c12_67`, `c12_68`, `c12_41`, `c12_35`, `c12_40`, `c12_39`.
- **Four fields PROVED** by closed theorems whose types are the fields' types: `c12_69` by `F12S.R6.c12_69_M3`, `c12_55s` by
  `F12S.R8.S.c12_55s_M3`, `c12_62` by `F12S.R9.c12_62_M3`, `c12_32` by `F12S.R10.c12_32_R10`. **One field DERIVED:** `c12_63i` :=
  `F12S.R7.c12_63i_M3 R.c12_67 R.c12_68`, from the hypotheses `c12_67` and `c12_68`, which stay fields. Each was audited before as
  a stand-alone theorem (F12S.15); here the round definitions are identical to the fields, every stage is the previous one minus one
  field, and all 796 modules of rounds 6 to 10 are byte-identical to what their stand-alone auditors audited.
- **The build of record:** from an empty `build/`, 942 of 942 modules exit 0; no sorry and no error in the log; the axiom check passed
  for 16 of 16 logs; the sources unchanged after the run. The axiom lines that are not exactly the three standard axioms all name
  fewer, none another: `[propext]` (ledger row facts of rounds 6, 7, 8), `[propext, Quot.sound]` (`F12S.R9.l6_cover`), and no
  axioms (further ledger facts of rounds 7 and 8): "All are kernel facts of the ledgers."
- **Second kernel: the closure is NOT replayed.** The independent exporter produced the whole closure of `conj12_of_remaining16`
  (772 MB); nanoda was stopped twice by resource limits (run 1: the 12 GB address cap; run 2: the 40-minute limit at 5.8 GB peak,
  no message printed). "Neither stop is a verdict on the proofs." What stays covered: the first kernel (Lean 4.36.0) checked every
  declaration in the auditor's from-empty build (942 of 942), and the axioms of the final theorem and of the five discharges are
  the standard three. What stays open: an independent re-check by a second kernel. [Superseded 2026-12-24: a second kernel accepted the
  closure of INT12's final theorem, which contains INT11's; see F12S.19.]
- **The reservations** (the audit's; "none affects the theorem or its statement"): (1) the README line names the generator
  `gen_readme11.py`, it was generated by `gen_readme12.py`; (2) `CheckAll.lean`'s doc comment says "sixteen forms", the file prints 18;
  (3) the audited round-9 draft has no recorded hash (the stage file is checked at the Expr level, so nothing rests on it);
  (4) NOTES-INT11 says "11 round-8 S modules", there are 10; (5) the second kernel, above; (6) `autoImplicit` is not switched off for
  the 796 round files (the six stage files were elaborated with it off; the final statements are compared at the Expr level).
  The three wording reservations (1), (2), (4) are open: a change of a file of the audited tree would break the byte identity the
  audit rests on; they go to the next integration. [Superseded 2026-12-24: repaired in INT12, see F12S.19.]
- **Not covered:** the truth of the 15 hypotheses; the mathematics inside the five round theorems beyond the kernel accepting them;
  whether each round's Lean says what its written text says; the generated data files (not regenerated); the `autoImplicit`-off
  elaboration of the 796 round files; the trusted components (Mathlib, the conjectures' author's package, the Lean kernel with its
  GMP arithmetic, nanoda); INT10 and the earlier package files beyond their bytes; the cause of the build machine's reset during the
  builder's first run.
- **The published package** is now this audited tree (1,135 files), integrated and audited (INT11); it is not a Lean proof of
  conjecture 12.

## F12S.17 Conjecture 12 in Lean, round 11: the hypothesis `c12_34` proved in Lean from its written proof as a stand-alone theorem, audited (independent rebuild from empty, own statement comparison, second kernel): VERIFIED WITH RESERVATIONS; not yet in the integrated tree. This is not a Lean proof of conjecture 12. (2026-12-24 06:34–08:32 UTC (four builders), audit phase 2 08:33–09:07 UTC; eventeo; `F12S/r11-work/AUDIT-R11.md` (phase 2 from its line 300); the sources, notes, design and the auditor's evidence folder are not published)

- **The theorem:** `F12S.R11.c12_34_R11 : Field34`, no hypothesis, axioms exactly [propext, Classical.choice, Quot.sound]; its type is
  the constant `Field34`, whose body is Expr-equal (alpha and strict) to the type of the package's field `c12_34`
  (∀ P, P prime, 2000000 ≤ P → no two-run nice root in base 8P + 1). 64 modules (35 proof, 29 check).
- **The rebuild:** a new tree from empty; the 64 sources hash-checked before and after; 65 compiles (the 35 proof modules, the
  auditor's check file, the 29 check modules), every one exit 0; no error; the only `sorry` is in the auditor's own restated sketch
  statements used for comparison. The 28 sketch theorems IDENTICAL as text and Expr-equal (alpha and strict) as compiled; no primed
  statement. Grep of the sources: no forbidden construct.
- **The second kernel accepted:** nanoda on the closure of `c12_34_R11` and `pair_final`: "Checked 54282 declarations with no
  errors", exit 0, with exactly the three standard axioms.
- **What it rests on:** round 10's modules (audited, `F12S/r10-work/AUDIT-R10.md` phase 2, its from-empty tree) and round 8's (audited,
  `F12S/r8-work/AUDIT-R8.md` phase 2, 197 modules) taken from their audited trees, not rebuilt; Mathlib and the conjectures' author's
  package, the pinned builds, not audited here; Lean's kernel trusted.
- **The reservations:** R1: the builders' report of raised limits is incomplete (`maxHeartbeats` raised in six places, not three;
  `maxRecDepth 100000` at file scope in three files); all are resource limits, none weakens checking. R2: as in round 10, the
  faithfulness of the proof bodies to the text is sampled, not read line by line; the earlier rounds' compiled modules are taken from
  their audited from-empty trees, not rebuilt. R3: several legs take routes or constants other than the text's; each is inside a
  proof whose statement is frozen and kernel-checked, so none changes what is proved.
- **The deviations, as the audit judges them** (each "harmless"): O3 in one chain through round 10's `o3_num_final`; L14's tools
  (a Gauss-expansion bound, a mod-8 separation lemma, a sharper coefficient bound) with the text's table and constants kept; imports
  that differ from the leg table, all audited round-10 modules; L24's window width and cube index (a change of constants and
  parametrisation, same argument); L21 and L3 reuse round-10 lemmas; L22 replaces the text's "−5α numerator" step by a parity
  argument; the builder's own form of A.2 is not used by the chain; `count_hit` proves the arc room in integer form; extra modules
  and imports, all audited; two lemmas follow the contributor's, compiled here from source.
- **Not covered:** a line-by-line reading of the proof bodies; rebuilding rounds 8 and 10, Mathlib and the author's package; the
  builders' own check scripts; elaboration with `autoImplicit=false` (the 28 statements are strictly Expr-equal to the sketch).
- **The wording that holds now:** five hypotheses proved in Lean as stand-alone theorems (`c12_69`, `c12_55s`, `c12_62`, `c12_32`,
  `c12_34`) and one DERIVED (`c12_63i`, from `c12_67` and `c12_68`, which remain hypotheses), each audited. The integrated and audited
  tree (F12S.16) is the one before round 11: it has 15 hypotheses, `c12_34` among them; integrating round 11 would leave 14, and that
  is not done. [Superseded 2026-12-24 by F12S.18: six proved (with `c12_39`) and one derived, each stand-alone; the audited tree
  still has 15 hypotheses; neither round 11 nor round 12 is integrated.] [Superseded 2026-12-24: integrated and audited, see F12S.19.]

## TL.1 The tree at b = 2q: counts to b = 1006, a weak tail law without hypothesis for depths k = o(√b), and the reduction of the tail law to one unproved parity statement (PE) (ours; written proofs and exact counts; refereed once, twelve defects repaired and confirmed, one more repaired by the director; the tail law at b = 2q is NOT proved; not in Lean) (2026-12-24, report as repaired 07:57 UTC, referee's confirmation about 08:00 UTC, the director's repair 08:01 UTC; `W3/TL-2Q.md`, `W3/tl2q/`, `W3/TL-2Q-REFEREE.md` (§§12, 13), `W3/tl2q-ref/`)

- **Not proved:** the parity statement (PE); the tail law at b = 2q in any range beyond k = o(√b); the converse arrows of the chain
  below; §4 of the report was not refereed; the statement of §2 (form (a)) is a conjecture [J], with observed constants [C]. [Superseded 2026-12-24: [L] is proved here, see TL.2; (PE) is proved for 42 ≤ j + n ≤ b/16, and the weak tail law for every d ≤ b/16, for ln b ≥ 2,760.] In the
  referee's line: the report proves "exact one-step and twin identities for the tree at b = 2q, the reduction (given S3's
  total-variation estimate, [L]) of the tail law at b = 2q to the parity-equidistribution condition (PE) — form (a) ⇒ (PE) ⇒ weak tail
  law — and, unconditionally, T_k/M_k = 1 + O(k²/b); it does not prove the tail law at b = 2q in any range beyond k = o(√b), and it
  does not prove (PE)." (S3 = the outside paper on conjecture 3; M_k = (b)_(2k)/b^k, the model count.)
- **[C] The data** (the report's §1.2): full trees at b = 10, 14, 22, 26; b = 34 to depth 8, 38 to 7, 46 and 58 to 6; depth ≥ 4 at 29
  bases up to 298 besides the two full trees; depth 3 at the ten bases 398 to 1006. The ratio T_k/M_k is flat in k from depth 2–3 on,
  at c_b = 1 − θ_b/b with 2.58 ≤ θ_b ≤ 3.84 from b = 22 on (2.59 to 3.29 for 26 ≤ b ≤ 1006 at the truncated depths); almost all of the
  deviation is the first digit, T_1/M_1 = (b − 4)/(b − 1), and b·|T_k/M_k − (b − 4)/(b − 1)| ≤ 0.56 for 26 ≤ b ≤ 1006 (≤ 0.28 from 86, ≤ 0.18
  from 274; 0.74 from b = 14 on). The small bases 10 and 14 are noisy. Recounted by the referee's own program: b = 10, 14, 22 full;
  26 to depth 6; 34 to depth 5 (and the per-level data at 22, 26, 34); the rest spot-checked as arithmetic on the author's counts,
  not recounted (b = 34 depths 6–8, 58, every base from 134 on).
- **[P] Lemma Z** (the referee's lemma, checked line by line by the author and against all 195 exact counts): every pair of letters
  collides with probability below 6/b, hence 1 − 12k²/b ≤ T_k/M_k ≤ (1 − 2k²/b)^(−1) (the upper one where 2k² < b): the weak tail law
  T_k/M_k = 1 + O(k²/b) at b = 2q without any hypothesis, for k = o(√b). It gives nothing near k ≈ b/5, not the constant
  (b − 4)/(b − 1), and nothing about (PE).
- **[P] Exact identities:** Proposition A and Corollary A (the one-step identity T_(j+1) = m_j·T_j + Par_j + Off_j, m_j = M_(j+1)/M_j);
  the parity identity η_(j,1)·m_j·T_j = Par_j; the twin recursion (the parent's imbalance drops out of the next-level parity
  correlation over every complete twin pair). All "correct as stated".
- **[P] Lemma F:** why S3's section-3 argument fails at 2q: frequencies with 2-power denominators survive its average. In the report's
  words: S3's proof fails at 2q; S3's conclusion (a flat ratio) is not contradicted, and whether it holds is (PE).
- **[P given L] Theorem R, Corollary R** (with hypothesis (H)), the step count N ≤ 24·ln d + 13, and the chain exactly as the referee
  confirmed it: tail law in form (a) ⇒ η = O(1/b + b^(−T/300)) on every pair ⇒ (PE) ⇒ weak tail law (T_d/M_d = 1 + o(1) uniformly in
  T ≤ d ≤ q, b ≥ b₀). [L] = S3's total-variation estimate, taken as stated. [Superseded 2026-12-24: [L] is proved here, see TL.2; (PE) is proved for 42 ≤ j + n ≤ b/16, and the weak tail law for every d ≤ b/16, for ln b ≥ 2,760.]
- **(PE), as the report states it:** for every pair (j, n) met by the chains, Σ_(v∈N_j) 2^(−n) Σ_(s mod 2^n) [g_n(U(v); cl_n(v, s)) −
  ḡ_(j,n)] = η_(j,n)·T_j·ḡ_(j,n) with |η_(j,n)| = o(1/log b). "It is not proved here." In the data η_(j,1), η_(j,2) are of order
  10⁻³–10⁻⁴ from j = 3 on. S3's own averaging cannot prove it [J, §3.5].
- **How it sits beside P1:** the product bound at b = 2q (TB.11, TB.12) is an upper bound at every depth; TL.1 is two-sided at short
  depth only.

## Z12.4 The number of nice numbers in large bases b = 2^k (k ≥ 3, 4 ∤ k) is the model count M_b up to a factor 1 + O(b^(−1/9)) (ours; a Lean proof ON TOP OF the outside package of Z12.2: the package's open hypothesis `Joint.ExteriorEstimate` proved, and fed into the package's own reductions; audited by an independent rebuild and a second kernel; not in this repository as source [Superseded 2026-12-24: the proof files are published since recorder round 116, by the project owner's decision of 2026-12-24.]) (2026-12-24 05:24–06:35 UTC (written text and Lean build), audit 06:41–07:27 UTC; eventeo; `Z12/AUDIT-N4.md`, evidence `Z12/audit-n4/`; the written text `Z12/N4-EXTERIOR.md` with its working files `Z12/n4/`; `Z12/n4-lean/MANIFEST.txt`, `Z12/n4-lean/compile.sh`, `Z12/n4-lean/N4/Check.lean`)

- **Limitations first.** Everything is relative to the outside package as compiled and audited here (Z12.2; the audit's scope: "given
  the package's compiled modules"). The family b = 2^k, k ≥ 3, 4 ∤ k only; nothing for other bases, nothing for levels j ≥ 2. The
  threshold is not explicit: at least 2^120000 in every proof here; the bound of `count_rate` is below 1 only from about
  b = 2.6·10^113. Nothing numeric was checked. `mainTerm`, `UniformCount`, `swaps`, `profileCount`, `observedRatio` are the package's
  definitions; only `conj1` and `niceList` are pinned by the conjectures' author. One builder and one rebuild, on the same machine,
  toolchain and package build. The second kernel (nanoda) re-checked the closure of 22 roots: "Checked 59954 declarations with no
  errors". **The eight proof files are not in this repository; their sha256 are in the manifest; held until the question of reusing
  the package's text is settled** (about a third of their long lines repeat proof text of the outside package or of its regenerated
  layer, and the package states no licence). Published: the statements (`Z12/n4-lean/N4/Check.lean`), the manifest, the compile script, the
  audit with its check file and logs, the written text. [Superseded 2026-12-24: the proof files are published since recorder round 116, by the project owner's decision of 2026-12-24.] About a third of the long lines of the proof files (351 of 1,072)
  repeat text of the outside proof of conjecture 1 or of its regenerated layer (the package of the user perfperfperf, which states no
  licence of its own; it is hosted in the conjectures' author's repository, which is under the MIT licence); the files' headers name
  what is restated.
- **The audit's verdict:** "verified, relative to the package as compiled. The nine files compile from empty against the package
  oleans …, with axioms exactly [propext, Classical.choice, Quot.sound], and prove without hypothesis exactly the statements claimed."
- **The statements** (the audit's §1, in plain words, with their Lean names):
  - `N4.exterior_estimate`: for every guard density 0 < η ≤ 1/20, the package's `Joint.ExteriorEstimate p`: for every δ > 0, from
    some base on, the exterior count of every target is within δ of its expected value. **New**: the package has it only as a
    hypothesis; its own exterior result is at relative error 1/5.
  - `N4.uniform_count`: the package's `UniformCount`: for every ε > 0, from some base on, |#nice(b) − M_b| ≤ ε·M_b and
    |4·P_ij(b) − M_b| ≤ ε·M_b for every ordered pair i ≠ j, M_b = |A_b|·(b − 1)·b!/b^b (> 0 for every family base b ≥ 512). **New.**
  - `N4.conj1_and_ratio`: the pinned `conj1` (not new: the package's `conjecture_one`) and m(m − 1)·Q₀(b)/Q₁(b) → 4 along the family
    (**new**): a near miss is completed at the fair rate in the limit; conjecture 1 asks for at least a quarter of it.
  - `N4.count_rate`: for every family base b ≥ B (B not explicit), |#nice(b) − M_b| ≤ C·b^(−1/9)·M_b and |4·P_ij − M_b| ≤ C·b^(−1/9)·M_b
    for all i ≠ j, C = 4000000000012. **New.**
  - `N4.exterior_rate` (with `exterior_rate_base`): the exterior count at relative error ≤ 10^12·etaR(s) ≤ 3.7·10^12·b^(−1/9), with
    explicit thresholds s ≥ 120000, guard ≥ 3840. **New** as a stated theorem. `N4.actual_many` is not new (the author's
    `Corollaries.actual_many`).
- **What the package had:** the exterior estimate at relative error 1/5 and the count within 0.44 to 1.64 of M_b; `ExteriorEstimate`
  and `UniformCount` occur in it only as hypotheses; its own note says "The stronger vanishing relative error of
  `Joint.ExteriorEstimate` is outside the claim here."
- **How the proof is made** (the audit's §2): the package's exterior chain with its fixed numerals replaced by a parameter that tends
  to 0 with the base (`ready` with η = 10⁻¹³ → `ready_rate` with η = etaR(s); `bad_heads`, `head_initial`, `head_band`,
  `class_estimate`, `high_law`, `inventory_start`, `low_first`, `independent_bound`, `decouple_relative`, `exterior` → the `_rate`
  versions); the two transfers and `Progression.head_start` are the package's, unchanged; the new term is fed into the package's
  reductions (`from_three_estimates`, `uniform_of_projection`, `main_of_parts`, `pointwise_of_tokens`) with its own `Discrepancy`
  and `Mixing`; `count_rate` re-runs the bodies of `mixing_exponential`, `pointwise_of_tokens`, `main_of_parts`,
  `uniform_of_projection` at one base with the accuracies as variables (the module Rate, one of the held proof files [Superseded 2026-12-24: the proof files are published since recorder round 116, by the project owner's decision of 2026-12-24.]).
- **[verified] by the audit:** sources = manifest (9 of 9 sha256); ten compiles from an empty build directory, exit 0, no error, warning
  or `sorry`; the auditor's own check file (`N4Audit.lean`: statements typed from the definitions, closed by the builder's theorems;
  folded types alpha-equal, 8 of 8); 22 axiom lines all standard; the auditor's oleans byte-identical to the builder's; a text search
  of the sources (no forbidden construct); the second kernel above. **[judgement]** the written Theorem N4 of `Z12/N4-EXTERIOR.md`
  and `exterior_rate` are the same statement with a constant about 18× larger (the text's 2.2·10^11 against the Lean's
  about 3.7·10^12, stated as 4·10^12).
- **The written text** (`Z12/N4-EXTERIOR.md`) has had no referee; what is claimed is the Lean.
- **The audit's reservations** (all eight, in short): (1) the imported package oleans are audited (Z12.2), their non-pinned meanings
  are not; the package declarations the N4 proofs use outside Z12.2's eleven roots are replayed by the second kernel here; (2) the
  threshold B is not explicit; (3) "large" hides at least b ≥ 2^120000; (4) the constant: the bound beats 1 only above about
  2.6·10^113; (5) only the family; (6) one builder, one rebuild on the same machine, toolchain and package oleans; (7) `mainTerm`,
  `swaps`, `profileCount`, `observedRatio`, `UniformCount` are the package's definitions, not the pinned text's; (8) "the restated
  lemmas are the package's" and "the `_rate` lemmas follow the package's chain" are the builder's claims, sampled; the final types
  are fixed and kernel-checked.
- **Not covered by the audit:** the outside package's own audit (Z12.2); a line-by-line reading of every proof body; whether the
  imported oleans are the package's sources compiled (Z12.2's hash lists); an elaboration with `autoImplicit false`; numerics.
- This is not a statement about any base one can compute with; conjecture 1 itself is the package's theorem.

## C4.3 Conjecture 4, the proving side: the join test as four conditions, the dense regime reduced to one open window query, and explicit families of valid lists with empty output (ours; written; refereed once with the referee's own transcription of the pinned definitions and its own counts; seven repairs made and confirmed; NOT a proof or a refutation of conjecture 4; not in Lean) (2026-12-24, repairs 06:31 UTC; `W3/C4-PROVE.md`, `W3/c4a/`, `W3/REFEREE-C4-PROVE.md` (final table §10), `W3/c4a-ref/`)

- **Nothing here settles conjecture 4**, and the dense regime is not closed. The referee: "Nothing in the report claims conjecture 4,
  and nothing should be recorded as such."
- **Lemma 1.1** (proved as stated; matches the pinned objects exactly): `JoinPasses b x y` is the conjunction of four conditions:
  (i) n = xB + y lies in one interval; (ii) x + y lies in a set of residues mod b − 1; (iii) the digit lists D(x) and E(y) have no
  repeat and are disjoint; (iv) the window value W(x, y) = ⌊n³/b^L⌋ mod B has no digit in D(x) ∪ E(y).
- **Propositions 2.1, 2.2, Corollary 2.3** (proved): the trivial join and a mask join list the output at cost
  poly(b)·(1 + M + min(|X|·|Y|, 2^b·M + Q)), Q the number of pairs with (i)–(iii). These are operation counts in a word model, not
  statements about the pinned machine: a pinned statement would still need a fixed program uniform in b, set operations by
  arithmetic only, sorting and searches with their costs, and, for Theorem K, the window query as a subroutine (the referee's §4).
- **Propositions 3.1, 3.2, Corollary 3.3** (proved; Corollary 3.3 conditional on its two leads, the pinned `conj3`, proved and audited
  elsewhere, and Lemma 3 of `W2/C24-ASSESSMENT.md`, both used within their hypotheses).
- **Theorem K** (proved): a per-suffix window query WQ (for one suffix and a mask of digits, list the prefixes of a class whose window
  avoids the mask) at cost |A|^(1−δ₀) + output gives the pinned bound with δ = δ₀/2 on every input with M ≥ b²·4^b. It does not
  reduce conjecture 4 as a whole: the inputs with b^(k′/δ) < M < b²·4^b that have many forced-compatible pairs stay uncovered.
  **WQ is the open kernel of the dense regime.**
- **Lemma W, its corollary, Theorem W′, Propositions W″, W‴** (proved): an explicit product family of valid lists, of sizes about
  b^(s/2−2) each, on which every pair fails `JoinPasses` for one reason (a single digit is both the leading digit of n² and the top
  window digit); on sublists the output is empty while a pair-by-pair window test pays Q. The added sentence of §4.2 (proved): where
  ⌊b^(s/2−2)/108⌋ ≥ 2^(b/(1−δ)), the κ = 0 rectangle has room for lists of every size in regime (iii); this holds for all large b and
  at no base of the exhibits.
- **[computed]** The exact counts Q and Z (and the low-w columns, |A_b|): reproduced exactly by an independent program at every base
  7 to 34; at 37, 38, 40 counted by the author's program only. Exhibits at b = 64, 80, 97, 98, 100, 120, 128 (the seven rectangles'
  hypotheses re-checked exactly by the referee).
- **[judgement]** The window factor Q/Z grows like e^(0.051·b) (the model's); the routes of §5 for the window query and their stops.
- **Not covered by the referee:** the author's exhaustive Lemma W run and the window-identity run; the exhibits' Q columns; the counts
  at 35 to 40; C4.2's argument; the proofs behind the two leads; §5.

## C4.4 Conjecture 4, the refuting side: no reduction from Orthogonal Vectors was found; the failing condition is the window clause; what is proved about any such reduction (ours; written; refereed once, seven defects repaired and confirmed; a NEGATIVE result about our routes; nothing here bears on the truth of conjecture 4; not in Lean) (2026-12-24, repairs 07:22 UTC; `W3/C4-REFUTE.md`, `W3/c4b/`, `W3/C4-REFUTE-REFEREE.md` (final table §7), `W3/c4b-ref/`)

- The referee: "Nothing in the report claims a refutation of conjecture 4, and nothing should be recorded as one."
- **Proved** (the final table): Lemma B1, Corollary B2, **Theorem B3** (digit control at the bottom: for a unit y₀ the pair (digit i of
  y², digit i of y³) runs over one line mod b, so one of the two digits can be prescribed, never both freely; with the stated
  hypotheses a suffix whose 2s bottom digits are distinct and avoid a given set is found digit by digit); Lemma T1; Lemma W1; the
  smoothness bound of §5.3 (the inequality for all x; the conclusion on the window for b^h | x); **Lemma R** (a pointwise reduction
  needs a rectangle of 2^⌊d/2⌋ × 2^⌈d/2⌉ valid entries on which every pair passes); **Propositions Q, Q′** (replication on an encoding
  through clause 2 reaches only a bounded dimension: c < (21.3 to 23.0)·δ/(2 − δ), respectively (5.9 to 6.4)·δ/(2 − δ) with one
  marker per coordinate, with the measured window rate as hypothesis) [Note 2026-12-24: see C4.5: on separated families the window
  is not left to chance; Proposition Q is correct and does not apply there]; the scope count; the residue route (if the residue
  condition separates orthogonal from non-orthogonal pairs, writing the instance already costs more than N²).
- **[computed]** Orthogonal Vectors in dimension 5 carried by clauses 1 and 2, found by search at b = 57, 62, 82, 102: exactly the 243
  orthogonal pairs of 1,024 pass clauses 1 and 2; of them 12, 13, 5, 0 pass the window (the entries from the author's search, every
  pair evaluated by the referee's own transcription). The window rates on rectangles (0.161 … 0.008 at bases 42 to 102): arithmetic
  confirmed by the referee, the rates not re-run.
- **The narrowest open statement of this side** (stated correctly, the referee): *(Q) Are there c > 0 and infinitely many bases b with
  valid lists X, Y of at least 2^(b^c) entries each such that every pair of X × Y passes `JoinPasses`?* A "no" excludes pointwise
  reductions with b ≤ poly(d) (Lemma R), not replicated ones (those are Propositions Q and Q′, for clause-2 encodings only).
- **Where the two sides stop [J]:** (Q) is where the refutation side stops; the proving side (C4.3) stops at the window query WQ of its
  Theorem K and at the inputs with b^(k′/δ) < M < b²·4^b. The common object is the joint behaviour of the s window digits of
  (xB + y)³ on rectangles of prefixes and suffixes; an equidistribution theorem on rectangles would answer (Q) with no and would not
  by itself give WQ.
- **Not covered by the referee:** the rates of `exp_rect.py` and `b3_test.py` (not re-run); the [J] parts; C4.1 (not re-read); the
  Orthogonal Vectors literature statements.

## Z12.2 The outside Lean proof of conjecture 1, audited here: ACCEPTED (an audit of ours: our own compile of the unmodified published sources, the axioms, the statement against the pinned one, a second kernel; the same for the conjectures' author's corollaries, among them the refutation of conjecture 2 as posed) (2026-12-24 04:35–06:58 UTC; eventeo; `Z12/AUDIT-LEAN.md`, evidence `Z12/audit-lean/` (without the 39 regenerated third-party modules, whose hashes are listed))

- **This is not our result.** The audit accepts the Lean; it adds no mathematics. The verdict, as the report's first line has it:
  "`Niceness.conjecture_one : Niceness.conj1` compiles from the unmodified published sources (archive sha256 9ee9192e…, 39 modules
  regenerated by our own script from Nice3-proof 389b0ab) with Lean 4.36.0 and Mathlib fc4f59e5, axioms [propext, Classical.choice,
  Quot.sound], statement identical to the pinned `conj1`, re-checked by a second kernel; the conjectures' author's corollaries
  (`¬ conj2`; a nice number in every large base of the family) compile on top of it with the same axioms and pass the same re-check."
- **The theorem in one sentence** (the report): "There is a threshold B such that for every base b = 2^k with k ≥ 3, 4 ∤ k and b ≥ B,
  Q₁(b) ≤ (b/2)(b/2 − 1)·Q₀(b), where Q_j(b) counts the roots n of the sieve set A_b whose word (the digits of n² followed by those of
  n³) is pair-balanced at level j; Q₀(b) is the number of nice numbers of base b."
- **[verified]** The sources are the published ones (the archive's sha256 equals the author's; all 489 files of the zip byte-identical to
  the unpacked folder; the four statement files byte-identical to the author's head and, in code, to the pinned revision `7eb2feab`;
  the 39 regenerated modules reproduced by our own script with exactly the manifest's hashes). Our own rebuild: **498 compiles**, every
  one exit 0, nothing skipped or retried, no `sorry` and no error in any log, the sources unchanged before and after. **Axioms:** all
  222 `depends on axioms` lines list exactly [propext, Classical.choice, Quot.sound]. **The statement:** `Niceness.conj1 ↔` the pinned
  text re-typed in a fresh namespace, by `Iff.rfl`. **The author's corollaries**, compiled and with the same axioms, exactly as
  printed: `not_conj2 : ¬Niceness.conj2`; `nice_numbers_unbounded : ∀ B, ∃ b ≥ B, ∃ n ≥ B, Niceness.Nice b n`;
  `exists_other_nice : ∃ b n, Niceness.Nice b n ∧ b ≠ 10`; `every_large_base : ∃ B, ∀ b ∈ Niceness.powTwoFamily, B ≤ b → ∃ n,
  Niceness.Nice b n`; `many_nice : ∃ B, ∀ b ∈ powTwoFamily, B ≤ b → 11·mainTerm b ≤ 25·(niceList b).length`; `growth : ∀ B, ∃ b ≥ B,
  b^(2/3·rootLen b) ≤ (niceList b).length`; `SievePos.A_pos : b ∈ powTwoFamily → 2^7 ≤ b → 0 < (A b).card`. **Second kernel:** an
  export of the closure of eleven roots (`conjecture_one`, three statement checks of ours, the seven corollaries; Mathlib and core
  included) checked by nanoda with exactly the three axioms permitted: "Checked 59877 declarations with no errors". Our compiled files
  hold the submitter's replay counts module by module (494 of 494 modules equal).
- **[read]** The outside programs (`prepare.py` and its scripts, `build-serial.sh`, `Batch.lean`, `replay.sh`, `verify.py`): read and not
  run. **The threshold:** "B is not a number in the statement, and the proof does not supply a usable one: the witness it builds is at
  least 2^120000."
- **[observed]** The author's build log and `leanchecker` log, and the submitter's logs: seen, not reproduced (the author's
  `build-2026-12-23/` is a separate build by the conjectures' author; the "their logs" sentence of his README is about the submitter's
  three logs: consistent).
- **The seven reservations** (the report's): (1) the threshold is not a number (at least 2^120000 in the proof); in base 8 the
  inequality is false (Q₁(8) = 1, Q₀(8) = 0); (2) "large" hides one unnamed B; bases b = 2^k with k ≥ 3 and 4 ∤ k only; existence of n
  only; no second nice number is exhibited, nothing for bases below B, for 4 | k, or off powers of two; (3) `conj1` alone is the bare
  inequality and does not give a nice number; existence, `¬ conj2` and the count 11·M ≤ 25·#nice are theorems of the author's two
  files, outside the archive, covered here by our compile and the second kernel; (4) checked by machine only (nobody here read the
  100,462 lines; the reading of part of the mathematics is Z12.3); (5) some parts checked by one kernel only (the declarations outside
  the audited closures; statements written as `example`s; the Mathlib and core declarations by Lean's kernel only when Mathlib was
  compiled); (6) Mathlib's compiled files taken as built, not rebuilt; (7) the author's `leanchecker --fresh` run and the submitter's
  replay not reproduced, `Batch.lean` and the package's small check file not compiled.
- **Not covered** (the report's §11): the proof itself was not read; Mathlib not rebuilt; `Batch.lean`, the package's small check file and the
  outside programs not run; the guide and the package's notes read only in part; two constants marked unsafe or partial not
  identified; the difference of 868 declarations between the export and our closure count not itemised.

## Z12.3 The outside proof read against our record: what it proves instead of our H1, and which of our items it settles, supersedes or leaves untouched (ours; READINGS by two agents, of Lean statements and of the author's texts; nothing compiled by them; not refereed; the kernel facts are Z12.2's) (2026-12-24 04:53–06:55 UTC; `Z12/READING-MATH.md`, `Z12/CONSEQUENCES.md`)

- **The route** [R]: one complex variable per digit label; the number of nice numbers is a coefficient of a polynomial in them, and the
  level-one profile counts are coefficients too. The true count is compared, at relative accuracy 1/5 in each of three parts, with a
  projected count that keeps the exterior digits of each root and replaces the core digits by all strings weighted on rational
  frequencies: a coefficient error (the true digit products against the model on rational frequencies), a permutation part, an
  exterior part. `Joint.finite_bounds` turns the three into 11·M ≤ 25·(count) ≤ 41·M.
- **Does it prove H1?** In the reading's three lines: "the package proves neither our H1 nor (Δ-H1_K) and makes no comparison of the true
  cubes with resampled ones. It proves `Circle.ActualMany` (≥ λb positions anywhere whose single-digit masks are small in all Gowers
  norms up to a fixed order at a fixed threshold ⇒ every exponential rate) and `Circle.ActualFar` (a common mask far from every linear
  phase ⇒ some rate); its lemmas `Core.band` + `Core.common_far` give the H1-shaped bound at a small rate (my inference from the
  signatures); the contour lemma makes these suffice."
- **The two-sided bounds** [R, and [P] for one line of arithmetic]: for every family base above the threshold, 11·M ≤ 25·Q₀ ≤ 41·M and
  11·M ≤ 100·P_ij ≤ 41·M for every level-one profile; they are built inside the proof and exported only by the conjectures' author's
  corollaries; hence 0.44·M ≤ #nice ≤ 1.64·M. The threshold is at least 2^120000. The only field proved at fixed accuracy is the
  exterior; `Joint.ExteriorEstimate` is the one missing statement for the model rate.
- **Against our record** (the table of `Z12/CONSEQUENCES.md` §2.1, compressed; [L] for what the package states, [J] for the comparison):
  - *Settled or superseded on the family b = 2^k, k ≥ 3, 4 ∤ k:* P13 (settled elsewhere at 0.44 to 1.64 of the model count; open for
    odd admissible prime powers and for the rate 1 − o(1)); EX.3 (superseded on the family; still the only statement of our record
    for odd prime powers, and conditional on H1 there); H2 (superseded on the family); C1.3, C1.4, C1.5, P15 (superseded: conjecture 1
    is proved unconditionally elsewhere; our constant (676/625 + o(1))·M₁ is sharper and stays conditional); C2.3 (superseded:
    `not_conj2` is unconditional); the two rungs of P7's "first open rung" (settled for large family bases; 0.067·m(m − 1) ≤ Q₁/Q₀ ≤
    0.932·m(m − 1), [P] from the two-sided bounds); the readings R-sub, R-poly of conjecture 2 (now unconditional on the family); the
    tree bounds as upper bounds for #nice (superseded asymptotically on the family by #nice ≤ 1.64·M; at every finite base and off the
    family ours remain the bounds).
  - *Untouched:* H1, Lemma Q and the open statements of the EX line as statements (not proved, not refuted; superseded as the route
    to existence); EX.6, EX.8, EX.10–EX.14, EX.17; H3 as read; C1.1, C1.2 (rigidity), the calibration counts; C2.1 except that R4's
    existence clause is met; C2.2, W.1, C4.1, C4.2, conjecture 4, P10; P4 (SL.1–SL.4) as statements (their use as a ladder to
    conjectures 1 and 2 is gone); P1 at finite bases, P2, P3, P6, P8, P9, P11, P12, P14.
  - *Right about our routes, wrong about the problem's reach* (§2.2): the agenda's "shared obstruction" of conjectures 1, 2 and 4
    (wrong for conjecture 1 and the literal conjecture 2; it stands for conjecture 4 and every listing question); EX.5 and the parking
    of the line at (Δ-H1); P13's second kill criterion. In §2.2's words: "The routes fail for the reasons recorded; the problem did not
    need H1." The same pattern as conjecture 3.
- **What the outside result does not cover** (§3 of the consequences report, as problems, [J] on reach): odd admissible prime powers
  (yes in writing, with work; not in Lean without a new base layer); admissible bases that are not prime powers (not as it stands);
  the rate 1 − o(1) (reduced to one named statement, `ExteriorEstimate`); an explicit threshold (a useful one cannot be extracted); an
  explicit second nice number (none can be written down in the range the proof covers); 4 | k needs nothing (I_b = ∅).
- **The search** (§5, [C]): at bases 100 to 130 the model's expected count is M(b), which the outside theorem confirms to within
  [0.44, 1.64] only at large family bases; 88 % of it sits in bases that are not prime powers. The consequences report also lists
  candidates for a statement with content in place of conjecture 2 (its §4; our agenda, not recorded here).
- **Not checked** (the reports' own lists): the readers read statements, notes and a few proof bodies, not the proofs; every statement
  about what the package proves is [L] and stands with Z12.2 for compilation and axioms; the [J] items of §3 are judgements from
  statement shapes.

## Z12.1 Conjectures 1 and 2 settled elsewhere: an outside Lean proof of conjecture 1 and, from it, the refutation of conjecture 2 as posed; accepted by the conjectures' author; NOT YET READ OR AUDITED HERE (outside work; 2026-12-23 submission, accepted by 2026-12-24 about 04:11 UTC; recorded 2026-12-24 04:21 UTC; sources: the conjectures' author's repository `danstoyell/nice_numbers_research` at commit `df752abec56968393ce0c07ad56ade17a4b13774`: `conjectures/README.md`, `conjectures/submissions/1-perfperfperf/README.md`, `conjectures/submissions/1-perfperfperf/corollaries/README.md`)

- **This is not our result.** On 2026-12-23 the user perfperfperf submitted a Lean 4 package claiming conjecture 1:
  `Niceness.conjecture_one : Niceness.conj1`, with no hypotheses, against the author's statement files (494 modules, 39,088 lines
  of Lean in the archive, plus 39 modules regenerated from the outside proof of conjecture 3, `zeolite311/Nice3-proof` at
  `389b0ab`), and an argument against conjecture 2. "The package says it was developed with AI assistance."
- **Accepted by the conjectures' author** (about 04:11 UTC on 2026-12-24, his commit `df752ab`). By his submission page he built and
  kernel-checked the package: `lake build Audit` succeeds, `Exact.lean` reports only `propext`, `Classical.choice` and
  `Quot.sound`, the submitter's replay accepts all 494 modules, and Lean's standard `leanchecker` accepts each of the 494 modules
  separately. He compiled two files of his own on top (`corollaries/`): `not_conj2 : ¬ Niceness.conj2`, `nice_numbers_unbounded`,
  `exists_other_nice`, `every_large_base` (axioms `propext`, `Classical.choice`, `Quot.sound` only; `leanchecker --fresh`
  accepted).
- **What it proves, in the author's words:** "The proof does not compare Q₀ and Q₁ directly. It compares each with the random-digit
  main term M = |A_b|·(b−1)·b!/b^b. `Joint.finite_bounds` in `FiniteBound.lean` gives 11·M ≤ 25·Q₀, and `Joint.observed_ordinary`
  identifies Q₀ with the number of nice numbers in base b. So it also shows that every sufficiently large base 2^k with k ≥ 3 and
  4 ∤ k has a nice number. That makes 69 not the only nice number, and there are infinitely many. The threshold is not explicit,
  and no second nice number is exhibited." On conjecture 2: the corollaries give "#nice ≥ b^{2L/3} in arbitrarily large bases",
  and "Conjecture 2 fails because a program that lists the nice numbers spends at least one step per number
  (`niceList_length_le_cost`), and there are more of them than conj2's cost allows."
- **Our own state:** nothing of it is read or audited here yet. [Superseded 2026-12-24: audited, see Z12.2; read against our record, Z12.3.] An audit of the Lean package (in the manner of
  `Z3/AUDIT-LEAN.md`), a reading of its mathematics and an account of its consequences for our record are under way (`Z12/`, not
  published); nothing of them is recorded yet.
- **How it meets our record:** its consequences are exactly those our conditional existence theorem (EX.3) drew from its open
  hypothesis H1: existence at the model rate, the lower half of conjecture 1 (C1.3 to C1.5), and the refutation of the pinned
  conjecture 2 by counting (C2.3, where the argument is stated conditionally). Our record had H1 open, its routes closed one by one
  (EX.5 to EX.17), and no unconditional lower bound on the number of nice numbers. **Whether the outside proof proves H1 or goes
  around it is not known here yet.** [Superseded 2026-12-24 by Z12.3: it proves neither H1 nor (Δ-H1_K); it proves `ActualMany` and `ActualFar` instead.]
- **Existence:** the existence of nice numbers in large bases is thereby established elsewhere (in Lean, for bases 2^k with k ≥ 3
  and 4 ∤ k, no explicit threshold): "69 is not the only nice number" (the author). No second nice number is known explicitly. Our
  searches at reachable bases are unaffected.
- **Among the twelve after this:** open, conjecture 4 only; conjecture 12 as before (settled in writing and by computation on our
  record; its Lean package is a check of the assembly, not a Lean proof).

## BX.10 No further congruence for every admissible base from 101 to 809 (Part B): certificates for all root classes, verified by an independent program in exact mode; with it problem P6 has nothing open from base 12 on (ours; computed; the certificates verified by the referee's own program; the range from 7,022 rests on a written proof refereed once, not in Lean) (2026-12-23 runs 17:57–23:44 UTC; verification 2026-12-24 00:43–03:58 UTC, written after 04:05 UTC; the report `W2/P6-TEMPLATES.md` §§7c, 7c′ (status wording updated 04:08–04:09 UTC after the verification, line 3 of the file); the referee `W2/REFEREE-P6B-AB.md`, section "Part B: verification"; certificates `W2/p6b/cert_101_809_a.txt` (sha256 5088c8c8babb2a356cfcc26908b9b074e1f8595c604d6e956cec7dca21e76756), `cert_101_809_b.txt` (sha256 ad3c85cad406cf996e2a339b497f2ba4dbbc10544a20abf8e97018731926d0c0), `nocert_fix_1.txt` (sha256 048074c661684e6cc63a1b5a424ab19df3402cba6fa9c0443dc259e54b4d6ec0), their summaries, the program `W2/p6b/partb.py`; the referee's verifier `W2/p6b-ref/ab/verify_b.py` with `detp.c`, logs `verB_101_704.log.cut1`, `verB_705_809.log.cut1`, `verB2_g1.log` … `verB2_g4.log`, `rerun_done_cut1.txt`, `split_b.py`, `tally_b.py`, `tally_b_out.txt`, `RUNNING.md`)

- **The referee's verdict:** "Every root class of every admissible base 101 ≤ b ≤ 809 is certified, and P6(b, C) holds there":
  425 bases and 2,145 classes, counted by his own enumeration; every class verified by his own program in exact mode, 0 failures;
  0 missing, 0 extra, 0 duplicates; the class (364, 264) is certified by the CERTP line of `nocert_fix_1.txt` (8 exact determinants
  with gcd = m, c = 1, so BX.6 Lemma 3 alone suffices). "This is a computation, sound by BX.6 Lemma 3."
- **What the exact mode recomputes, per class:** the k members, regenerated by §7c's SHA-256 rule (I_b by bisection on the digit
  count); each member in I_b and ≡ r (mod b − 1), r a root; histograms and difference rows; for every stored subset the m × m
  determinant, computed exactly (residues modulo fixed primes in (2³⁰, 2³¹) whose product exceeds twice the Hadamard bound plus |D|,
  then Chinese remaindering), equal to the stored D_j and nonzero; gcd |D_j| = b − 1. Totals: 2,145 classes and 7,526 exact
  determinants. No random primes were used.
- **The two starts, plainly:** the first start of the verification (00:43 UTC) was cut by the power interruption at the machines'
  site (the M4 rebooted at 02:15:32 UTC; logs last written 02:14:47/48 UTC); its logs are kept as they were. The second start
  (02:42 UTC, four runs, the checking code unchanged) checked exactly the 500 classes without a complete pass line. Every one of the
  2,145 classes has **exactly one** complete `CLASS b r ok` line: 1,645 in the cut logs (1,477 + 168) and 500 in the second start
  (194 + 144 + 88 + 74); none has zero or two, none is outside the enumeration, no FAIL line (`tally_b_out.txt`).
- **The author's counts** (§7c, the `.summary` files): 300 bases, 1,487 classes, 1,486 certified, 1 not certified, (364, 264), in
  101–600; 125 bases, 658 classes, 658 certified in 601–809; the one NOCERT class settled by `nocert_fix_1.txt` (§7c′).
- **Shared and independent:** the referee's own digits (self-tested), I_b by bisection (the author uses a closed form), membership,
  histograms, his own C routine for determinants mod p with his own CRT and Hadamard bound, the gcd and Lemma 7 checks, the class
  enumeration. Shared: the certificate format, the member rule of §7c, the record's definitions. No code is shared.
- **Not checked by the referee:** the author's choice of subsets, seeds and the NOCERT search (not needed: a certificate is checked
  on its own content); the author's run logs; whether the closed-form I_b agrees with the bisection outside the members used (not
  needed: every member is checked directly).
- **State of P6** (the referee's sentence): "for every admissible base b ≥ 12 and every root class, the digit histogram of n², n³
  carries no congruence beyond the digit sum mod b − 1." It rests on exact computation for 12 ≤ b ≤ 100 (BX.6, refereed);
  certificates verified by a second, independent program for 101 ≤ b ≤ 809 (here), 810 ≤ b ≤ 3,201 (BX.9, which uses the proved
  Proposition 5(a′) for b ≥ 1,322) and 3,202 ≤ b ≤ 7,021 (BX.8); Theorem P6* for b ≥ 7,022 (BX.7: a written proof, refereed once,
  not in Lean). "Nothing is left open from base 12 on." P6 fails on root classes for every admissible b < 12 with A_b ≠ ∅ (b = 2, 4,
  8, 9, 10: "the classes have fewer than b members"; BX.6). Nothing of P6 is machine-checked in Lean.
- **Also closed:** the same check confirmed that the M4 copies of Part A's certificates have the hashes given in BX.9.

## F12S.15 Conjecture 12 in Lean, rounds 6 to 10: five hypotheses of the assembly proved in Lean as stand-alone theorems, each audited from a rebuild from empty; not yet integrated into the package. This is not a Lean proof of conjecture 12. (2026-12-23 to 2026-12-24; audits: round 8 23:41–23:45 UTC, rounds 6 and 7 00:40–00:42 UTC, round 9 02:01 UTC, round 10 03:06–03:40 UTC; eventeo; the auditors' reports `F12S/r6-work/AUDIT-R6.md`, `F12S/r7-work/AUDIT-R7.md`, `F12S/r8-work/AUDIT-R8.md`, `F12S/r9-work/AUDIT-R9.md`, `F12S/r10-work/AUDIT-R10.md`; the provers' folders, the designs, the briefs and the auditors' evidence folders are not published)

- **The wording that holds:** `c12_69`, `c12_63i`, `c12_55s`, `c12_62`: proved in Lean as stand-alone theorems, each audited from a
  rebuild from empty; not yet integrated into the package. `c12_32`: proved in Lean as a stand-alone theorem, audited from a
  rebuild from empty (verdict yes, with notes); not yet integrated into the package. `c12_63i` is DERIVED from the two fields
  `c12_67` and `c12_68`, which remain hypotheses (the round-7 auditor: "never 'proved'" for it in the package's README). The
  package (F12S.14) is unchanged: a Lean check of the ASSEMBLY of the written proof from 20 named hypotheses, not a Lean proof of
  conjecture 12; no hypothesis is discharged in it. [Superseded 2026-12-24 by F12S.16: the five are integrated, and the integrated tree
  (15 hypotheses) is audited (INT11).]
- **Round 6, `F12S.R6.c12_69_M3 : Field69`** (verdict **yes**): "The package's hypothesis `c12_69` may be replaced by
  `F12S.R6.c12_69_M3`." Type exactly the field's type (Expr-identical), no extra hypothesis; the three standard axioms only; the
  finite part is kernel evaluation (`decide +kernel`, no `native_decide`, no `Lean.ofReduceBool`). Rebuild: the 131 Mathlib-free
  modules 131 exit 0 (20:12–22:44 UTC), the other 91 manifest modules (`R6M3` as repaired) plus `R6IntH`, `R6IntM3`, `R6Link`,
  `R6CheckM3S` 95 exit 0 (22:49–23:55 UTC): 222 of 222 manifest modules; Mathlib and the package's 140 modules used read-only from
  the INT10 audit rebuild. The auditor's check file first failed through a syntax error of his own (corrected; exit 0 at 00:02 UTC).
  `#print axioms`: 24 results `[propext, Classical.choice, Quot.sound]`; `rows69_survData` is `[propext]`. 55 statement files
  elaborated with `autoImplicit` off: no statement changes meaning. 174 generated files regenerated byte for byte.
  **Not covered** (the auditor's list): "I did not read the analytic Lean proofs (`R6Trap` … `R6Final`) line by line; they are
  covered by the kernel. I did not re-derive the written proof PG §§1–6. I read the head, §3's table, §4 and §5 against the Lean
  data. §§1–2 and §6 I did not read in full. Lean's kernel and the GMP-accelerated `Nat` operations are trusted. The package's other
  modules are taken as audited at INT10."
- **Round 7, `F12S.R7.c12_63i_M3 : Field67 → Field68 → Field63`** (verdict **yes**, "conditional on the round-6 auditor's verdict on
  the 226 round-6 `.olean` files my tree took over", which is yes): "the package's hypothesis `c12_63i` may be replaced by
  `F12S.R7.c12_63i_M3 R.c12_67 R.c12_68`"; a function of exactly two arguments, the package's `c12_67` and `c12_68`; the numeric
  ledger is discharged inside `R7M3`. Rebuild 00:05:31–00:32:32 UTC: 91 `exit 0` lines (60 compiles, 31 elaborations with
  `autoImplicit` off), no other result line. Axioms: all 115 `#print axioms` lines within the three standard axioms (102 exactly the
  three; 5 `[propext]`; 8 "does not depend on any axioms": `cover63_rows69`, `pp9_eq`, `cls9_eq`). **Not covered** (the auditor's
  list): "The tactic proofs line by line (kernel-checked instead). I did not regenerate the generated files: `R7Data9`, `R7Tables9`,
  `R7Rows9_k*`, `R7Lines9_0/_1` are trusted through their kernel checks, not by `cmp` against a fresh run. The full written proofs of
  C12.66–C12.68 (headers and SL citations only). `R7CheckAll`/`R7CheckAllH` and the current `build-all.sh`, added after my phase-1
  read: read, not compiled. Round 6's closure (his audit)."
- **Round 8, track S, `F12S.R8.S.c12_55s_M3 : Field55s`** (verdict **yes**): "In a rebuild from empty in my own tree, that theorem
  has exactly the type `Field55s` of the field, no hypothesis, and only the axioms `[propext, Classical.choice, Quot.sound]`." 197
  distinct modules, every one exit 0 (from an empty `build/` at 21:22 UTC; the batched driver ended 23:34:49 UTC, `status 0`); the
  20 results' `#print axioms` all standard; the rule-5 corrections are discharged inside and not in the final type; 22 hand-written
  files elaborated with `autoImplicit` off. **Not covered** (the auditor's list): "The internals of the proofs (they are
  kernel-checked). Heavy-seven `PROOF.md` §§1–5, which I did not read. The faithfulness of W1/W2/T1/T2/S5–S8 to those sections is
  not audited: it bears on the description 'from its written proof', not on correctness. Round 6's and round 7's own audits. The
  round-6 modules in the closure are compiled here but audited by round 6's auditor. Track N (`R8N*`) and round 9."
- **Round 9, `F12S.R9.c12_62_M3 : Field62`** (verdict **yes**): "It has the field's exact type, it has no hypotheses, and it depends
  only on `[propext, Classical.choice, Quot.sound]`. It compiled from an empty build in the auditor's own tree, and no source needs a
  change." Rebuild 00:04:30–01:52:43 UTC: 455 modules compiled from source, every one exit 0 (incl. the 354 case files); 140
  modules (the package to `F12S.Remaining11`, Lumen, WeylTop, F12, `Generated`, round 6's base layers) taken from the round-8
  auditor's from-empty tree after a source-hash check; 72 hand-written files elaborated with `autoImplicit` off; all 18 frozen
  statements pass the auditor's own check. Axioms standard; `small_of_c12_65o`, `audit_follow_weaker`, `c12_65o_of_small` give
  `[propext]`. The follow-on (`c12_65o` narrowed to m < 10⁹) is a weaker hypothesis, not adopted. **Not covered** (the auditor's
  list): "The written texts (two-lifts PROOF.md §§1–5, C12.60 unit-arcs NOTES §§1–3, XII15 Lemma T): not read, here or in phase 1.
  The proof bodies of the analytic legs and of L11's 19 files: not read. Their correctness rests on the kernel check above. Whether
  each Lean statement is what the written text states: not established by me. The design's §2.3 tests are the builders' and the
  designer's. The `.olean` files taken from the round-8 audit tree: trusted as that audit's rebuild, with source hashes equal."
- **Round 10, `F12S.R10.c12_32_R10 : Field32`** (verdict **yes, with notes**): "proved in Lean as a stand-alone theorem, from a
  rebuild from empty"; type the constant `Field32`, no binder, no hypothesis, its body Expr-equal to the package field
  `Remaining11.c12_32`; axioms exactly the three standard ones. The rebuild: 38 compiles (the 36 R10 modules, `R10CheckM3`, the
  auditor's check file), every one exit 0; the non-R10 imports (the package to `F12S.Remaining11`, Lumen, F12, round 6's `R6Base`,
  round 8's `R8SFinal` and what they pull in) taken from the round-8 auditor's from-empty tree and NOT rebuilt, after a source-hash
  comparison. The 22 sketch statements compared: SAME for all 22. What round 10 uses from rounds 6 and 8: four round-8 lemmas
  (`KGe_mono`, `not_KGe_top`, `not_JGe_zero`, `not_JGe_top`) and `R6Base`; no final theorem (not `c12_55s_M3`). **The notes:** the
  argument for x = 1 and x = m − 1 (in O3) "is not the text's argument, and it is sound for the frozen statement" (end-of-range digit
  collisions from the [C12] definitions); constants that differ from the text: O2 uses L = 1.14 (text 1.17), O3 L = 1.29 (text 1.282;
  margin thin, 1.2 %), E1 uses |U| ≤ √m/T where the text has √P/T (median cost .14 instead of .065), E4 uses S = ⌊P/4⌋, R = ⌊P/7⌋,
  ⌊P/20⌋, H = ⌊P/40⌋ where the text has .249P, .14P, .05P, .025P; each changes a constant or a route, never a statement.
  **Not covered** (the auditor's list): "Line-by-line reading of the proof bodies. They are kernel-checked; the faithfulness to the
  text is sampled as in §3, not proved. A rebuild of the section-A′ modules. I took them from the round-8 auditor's from-empty tree,
  after the source-hash comparison in §1. An elaboration of the R10 files with `autoImplicit=false`. The 22 statements are
  Expr-identical to the sketch, which I read in phase 1 with explicit binders. An auto-bound implicit in a helper cannot enter the
  hypothesis-free final type. The 16 per-leg check files other than `R10CheckM3`. My `AuditR10` replaces them. The numeric
  tightness of the O3 margin beyond the builder's figures. The kernel checked the inequality itself."
- **The integration** of these five into the package (a round INT11) is under way and is NOT recorded: until it is, the package
  and its README stay as F12S.14 left them.

## SL.3 Single labels: one band digit jointly with the top digits; the two-sided bound up to about (ln b)³/ln ln b labels prescribed once (ours; written; refereed once with independent recomputation, repairs 1 to 7 applied; not in Lean; problem P4) (2026-12-24 01:02–01:06, referee 01:10–01:13, repairs 01:13 UTC; `W2/P4T2-BAND-JOINT.md`, `W2/p4t2/` (protocol `W2/p4t2/PROTOCOL.md`, fixed before the run), `W2/REFEREE-P4T2.md`, `W2/p4t2-ref/`)

- **Conditional on line E's E1, M1 and Lemma 1.2, each checked once** (and on the P4/P4T lemmas, refereed). In the referee's words
  (§6): "for every ε ∈ (0, 1/8] and c₁ < 1/(6√3·ln 3) ≈ 0.0876 there is b₄ such that for every b ≥ b₄ with b mod 5 ≠ 1 and every
  set J of q ≤ c₁(ln b)³/ln ln b labels, each prescribed exactly once, the number of roots of I_b in which each label of J occurs
  exactly once among the b digits of n², n³ lies between (1 − 2ε) and (1 + 3ε) times #I_b·P_b(1_J); explicit evaluation gives
  q ≈ 3.2·10³ at b = 2^100 and ≈ 4.1·10⁶ at 2^1000 for ε = 1/8."
- **Verdicts:** Lemma TOP-k, Lemma JT⁺, Theorem U3 (explicit bound), Corollary U3 (b₄ exists, not computed), Proposition 1.2
  (a)–(c), Lemma 2.1, Proposition 2.2, Corollary 2.3: each **proved as stated**. The explicit values (3,158 at 2^100 … 4,104,428 at
  2^1000) reproduced to within the 2 % grid [computed]. "(CF_η) ⇒ (TBA)": correct at the stated precision η ≤ b^(−3)P_b(1_J). The
  report: U3 extends Corollary U2 of SL.2 by a factor ≍ ln b/ln ln b (q = 3,158 at 2^100 against U2's 1,436).
- **Also proved** (the referee): "(CF_η) at precision b^(−3)P_b(1_J) implies (TBA); E1 and M1 with one marked position of any kind,
  relative error b^(−ρ)(1 + 2K_pX/N_p)."
- **Not proved, labelled as judgements:** "no inverse theorem can close it" and "even an optimal one would leave two thirds" (a
  judgement about this route); the b^(1/138) cap from C10U's proof (an extrapolation); "our chains stop near (ln b)³/ln ln b".
- **Tests [computed]** (the referee): "T1 'supports' and T2 'no evidence either way' are what the fixed rules give"; T1 tests the
  main term of TOP-k (a consistency check, not evidence for the proof); "T2 does not test JT⁺ as stated (the author says so)"; the
  shape deviation is declared (shape τ = 3 untested).
- **Open:** "(TBA) for c₁(ln b)³/ln ln b ≤ |J| ≤ b^(1/3−δ) (the narrowest open statement), and for multiplicities ≥ 2 also (BM)." [Superseded 2026-12-24 by SL.4: (TBA) holds with C_A = 6 for every q ≤ b^(1/3−δ), b ≥ b_A(δ).]
- **Not checked by the referee:** C10U's proofs (only the cited conditions); es_chain's proof (D2, taken as stated); line E itself;
  b₄; the composite-base absorption; run 2 of the author (`params_u3.py`) beyond the comparison of results; the author's T1/T2
  data beyond the per-base maxima.
- **Conjectures 1, 2 and 4: nothing moves.**

## TB.10 Conjecture T for b = 2q at level 5: the gap narrowed by exact counts at q = 41, 43, 47, 53, 59, 61, 67 (ours; COMPUTED by one program, one run per base; no proof; not refereed) (2026-12-23 18:45 to 2026-12-24 04:50 UTC, collected 02:41 and after 04:50 UTC; `W2/p1t-even/gap/` (`out_<q>.txt`, `progress_A.txt`, `progress_B.txt`, `progress_M.txt`), `W2/p1t-even/RUNNING.md`, drivers `W2/p1t-even/run_gap.sh`, `run_gap_m4.sh`; the program `W2/p1t5-ref/tree5.c`, mode F, K = 6)

- **The program** is the level-5 referee's counter of TB.6 (the one that served there as the independent recount), run once per base:
  q = 41 to 61 on eventeo; q = 67 on the M4 (its first run on eventeo was lost in the power interruption of 02:14 UTC and restarted
  there; it ended 04:50:52 UTC). Nobody has recounted these bases. Level 5 holds at q iff exc5 = (b − 10)·T₅ − T₆ > 0.
- **The seven lines** (as printed, without the family-check tail; each output ends `DONE rc=0`):
  - q = 41 (b = 82): T1=78 T2=6039 T3=442445 T4=30757917 T5=2026276556 T6=126320968039, exc5=19570943993; failclassfam=0 failviol=0
    min(Phi-(q-4E-3))=0.
  - q = 43 (b = 86): T1=82 T2=6638 T3=512855 T4=37687879 T5=2632034462 T6=174449027502, exc5=25585591610; failclassfam=46972
    failviol=0 min(Phi-(q-4E-3))=26.
  - q = 47 (b = 94): T1=90 T2=8007 T3=682258 T4=55568412 T5=4321360188 T6=320516044929, exc5=42478210863; failclassfam=0 failviol=0
    min(Phi-(q-4E-3))=0.
  - q = 53 (b = 106): T1=102 T2=10327 T3=1003907 T4=93761165 T5=8408475327 T6=723446132617, exc5=83767498775; failclassfam=0
    failviol=0 min(Phi-(q-4E-3))=0.
  - q = 59 (b = 118): T1=114 T2=12858 T3=1403787 T4=147896109 T5=15027688799 T6=1471694345111, exc5=151296045181; failclassfam=0
    failviol=0 min(Phi-(q-4E-3))=0.
  - q = 61 (b = 122): T1=118 T2=13840 T3=1566555 T4=171295232 T5=18087078436 T6=1843103823981, exc5=182648960851;
    failclassfam=354894 failviol=0 min(Phi-(q-4E-3))=32.
  - q = 67 (b = 134): T1=130 T2=16786 T3=2101050 T4=254885338 T5=29958567658 T6=3409911718437, exc5=304950671155;
    failclassfam=184342 failviol=0 min(Phi-(q-4E-3))=36.
- **exc5 > 0 at all seven**, so level 5 holds at q = 41, 43, 47, 53, 59, 61, 67 (computed). The other family checks printed (twocapviol,
  s1viol, Lbviol, Nviol, capviol, PhiltF) are 0 at every base.
- **The columns failclassfam, failviol, min(Phi-(q-4E-3))**, in the program's own comment: they concern "the four failing classes of
  Step 6 at i = 5: d = 3, (w,y) in {(3,1),(4,0),(4,1),(5,0)}, bad family o = 4 or 6"; failclassfam counts the families in those
  classes, failviol counts those with Φ/2 < q − 4E − 3, and the last column is the least Φ/2 − (q − 4E − 3) among them. At q = 43,
  61 and 67 such families occur (46,972, 354,894 and 184,342) with failviol = 0; elsewhere none occur.
- **Which evidence is which:** the per-level statement T₆ ≤ (b − 10)·T₅ at these seven primes rests on these counts alone. TB.11 (a
  written proof with two computed parts, refereed once) gives for every prime q ≥ 47 the product bound at every depth, which at depth 6
  is T₆ ≤ T₁·∏_(1≤i<6)(b − 2i): a consequence of level 5 with levels 1 to 4, not level 5 itself.
- **OPEN at level 5 after this:** the primes 71 ≤ q ≤ 139 (not started; the estimate in `RUNNING.md`: about 1,200 M4 core-hours).

## BX.9 No further congruence for every admissible base from 810 to 3,201: certificates for all root classes, verified by an independent program (ours; computation alone for 810 to 1,321; the proved template part (Proposition 5(a′), refereed) plus a computed check for 1,322 to 3,201; the certificates checked by the referee's own verifier; not in Lean) (2026-12-23 runs 18:14–18:36 UTC, verification 21:05–21:52 UTC; the report `W2/P6-TEMPLATES.md` §7b; the referee's report on §7b and §7c, section "Part A: verification" (not published yet: the report also holds a section on Part B, whose runs are not finished; the Part A section is quoted here); certificates `W2/p6b/cert_810_3201_a.txt` (1,179,376 bytes, sha256 48bf805cb67667b8d3bda8827f4c67dac2a250478e7c020c83630e7461263d12) and `cert_810_3201_b.txt` (6,285,512 bytes, over the 5 MB limit of the public copy and not published, sha256 50f4726b77c223ababc9b12bdd1c59457c133791abd13efc2b536791bdba4f20), their `.summary` files, the program `W2/p6b/parta.py`; the referee's verifier `W2/p6b-ref/ab/verify_a.py` with `common.py`, logs `W2/p6b-ref/ab/verA_a.log`, `verA_b.log`)

- **The referee's verdict:** "Every root class of every admissible base 810 ≤ b ≤ 3,201 is certified, and P6(b, C) holds there":
  1,435 bases and 9,452 classes, counted by the referee's own enumeration (the r ∈ [0, m) with r²(r + 1) ≡ b(b − 1)/2 (mod m), by
  brute force; the totals agree with his earlier independent count of the admissible bases and with `count_classes.txt`); every
  class verified by his own program, 0 failures, 0 missing, 0 extra, 0 duplicates.
- **810 ≤ b ≤ 1,321** (307 bases, 1,863 classes; `verA_a.log`): a computation only. Every τ check was rebuilt and passed (τ rebuilt
  1,863): for each t ∈ {4, 6, 7, 9, …, m}, two members in C, with the stored or default H, whose difference has Σ = 0, Σd·v = 0,
  ψ = 0, top label t and coefficient 1 (by the argument of the referee's §2 this gives T* ⊆ Λ_C); Φ(Λ_C) = M by the Φ check; so
  P6(b, C) "by computation alone, given §2's proof that the checks suffice". Wall time 1,443 s.
- **1,322 ≤ b ≤ 3,201** (1,128 bases, 7,589 classes; K ≥ 264; `verA_b.log`): T* ⊆ Λ_C for every root class by Proposition 5(a′)
  (proved, refereed); Φ(Λ_C) = M verified by computation (the stored members lie in I_b and in C, and the Φ-images of their
  differences have Hermite index 3); so Λ_C = Λ_triv by Implication*, i.e. P6(b, C). τ rebuilt 0 (every line is `tau=proved`,
  7,589 by count). Wall time 2,289 s.
- **The author's counts** (`W2/P6-TEMPLATES.md` §7b, the `.summary` files): 307 bases, 1,863 classes, 1,863 certified (all
  `tau=checked`, 690 of them with an alternative H) and 1,128 bases, 7,589 classes, 7,589 certified (all `tau=proved`); 0 not
  certified.
- **Independent and shared:** the two programs share no routine. The referee's own: the digit expansion (self-tested against plain
  division), I_b by bisection on the digit count, membership and class checks, histograms, the Φ map and the Hermite index in Z⁵,
  the τ rebuild and test, the class enumeration. Shared by necessity: the certificate format and the member rule A·b^K + Y; the
  τ-pair layout (the eight small pairs as data from `parta.py`, the families and the default H values from §7b's text); the
  alternative H values, read from the certificate lines; the definitions of class, admissible and ψ/Φ from the record.
- **The files:** the referee verified the copies on the machine that ran them; the copies here have the same sizes and the sha256
  above. He did not hash the copies on that machine.
- **Not checked by the referee:** for b ≥ 1,322 the τ part per class (it rests on Proposition 5(a′); the direct check at 1,322,
  1,324, 1,325, 1,328 and 2,334 supports it); the author's run logs and seeds; the hash of the copies on the machine that ran them.
- **State of item P6 after this** (the referee's list): P6 fails for every admissible b < 12 with A_b ≠ ∅ (classes too small);
  12 ≤ b ≤ 100 verified (BX.6); **101 ≤ b ≤ 809 (425 bases, 2,145 classes) OPEN: Part B is still running and is not collected;
  nothing of it is recorded**; 810 ≤ b ≤ 3,201 here; 3,202 ≤ b ≤ 7,021 by the certificates of BX.8; b ≥ 7,022 by Theorem P6*
  (BX.7; written proof, refereed once, not in Lean). "So once Part B is verified, P6 holds for every admissible b ≥ 12 and every
  root class." [Superseded 2026-12-24 by BX.10: 101 ≤ b ≤ 809 verified; nothing of P6 is open from base 12 on.]
- **Update (2026-12-24, BX.10):** the referee's report on §§7b, 7c is now published (`W2/REFEREE-P6B-AB.md`, with its Part B
  section), and the copies on the machine that ran the certificates were hashed and match the hashes above.

## SL.2 Single labels: the two-sided bound up to about (ln b)² labels prescribed once, and the upper bound for |J| ≤ b^(1/3−δ) reduced to one averaged open statement (ours; written; refereed once with independent recomputation, repairs 1 to 5 applied; not in Lean; problem P4) (2026-12-23 22:24–22:34, referee 22:40, repairs 22:41 UTC; `W2/P4T-TOP-BAND.md`, `W2/p4t/` (protocol `W2/p4t/PROTOCOL.md`, fixed 22:08 UTC before any run), `W2/REFEREE-P4T.md`, `W2/p4t-ref/`)

- **Conditional on line E's E1, M1 and Lemma 1.2, each checked once** (and on the lemmas of SL.1's report, refereed). Setting as in
  SL.1: n uniform on I_b, all b digits of n² and n³, E = E(J, m), the model P_b(m).
- **Theorem U2 and its corollary** (proved as stated; b₃ is not computed, existence only): for ε ∈ (0, 1/8] and
  c₀ < 1/(2 ln 2·ln 3) = 0.6566…, there is b₃(ε, c₀) such that for every b ≥ b₃ with b mod 5 ≠ 1 and every J with
  q = |J| ≤ c₀(ln b)², every label prescribed once (m ≡ 1): 1 − 2ε ≤ #E(J, m)/(#I_b·P_b(m)) ≤ 1 + 3ε. No top-band hypothesis is used:
  the top bands are handled by a chain over a ladder of top blocks and **Lemma JT** (joint hits of top digits at separated scales;
  proved as stated). Lemmas T′, TOP′ and BAND are proved as stated (BAND is used by no theorem).
- **Where the range comes from** (the referee): the tripling ladder has R = log₃ b − O(log ln b) steps; the last term costs
  2^q·3^(−R²/2), so the comparison (R(R − 1)/2)ln 3 against q ln 2 gives exactly c₀ < 1/(2 ln 2·ln 3) (ln 2 from the 2^q sub-vectors,
  ln 3 from the tripling ladder); b mod 5 ≠ 1 only makes I_b non-empty; "prescribed once" is used. U2 contains U1 (a) of SL.1 for
  large b.
- **Figures [computed]:** the largest q on a grid for which the explicit bounds give the ratio in [1 − 2ε, 1 + 3ε] (ε = 1/8, prime b):
  1,436 at b = 2^100, 8,318 at 2^200, 39,634 at 2^400, 279,029 at 2^1000, reproduced exactly by the referee's own program. The
  "7.9" at 2^100 is ε·log₃ b, the asymptotic range of U1 (a), not an explicit evaluation of Theorem U there (which gives a q of the
  same order).
- **Theorem S** (proved as stated): the averaged top-band statement (TBA) gives the upper bound #E ≤ (1 + 7b^(−δ/2))·#I_b·P_b(m) for
  m ≡ 1, q ≤ b^(1/3−δ), b ≥ b_S(δ), b mod 5 ≠ 1. **Proposition 5.2** (proved as stated, C_A = 2C): the fibre statement (TB*) implies
  (TBA). In the repaired wording: "(TB*) suffices for m ≡ 1 (Proposition 5.2 and Theorem S); (TB*) strengthens the report's (TB) in
  three ways (§5.3); **whether the report's (TB) itself suffices is not shown.**" For multiplicities ≥ 2 a second open input
  remains, the edge moment bound (BM). (TBA) and (TB*) are well posed and OPEN. [Superseded 2026-12-24 by SL.4: (TBA) holds with C_A = 6 for every q ≤ b^(1/3−δ), b ≥ b_A(δ).]
- **Tests [computed]:** the protocol fixed before the programs and runs; run A exhaustive at 12 bases 17 ≤ b ≤ 30 (the referee
  recounted b = 23: all 46 per-position counts match); run B with 3·10⁸ samples at b = 102, 128, 199, 200, with the two declared
  deviations from the protocol (3·10⁸ samples; model controls at 10⁸). By the rules fixed before the runs the verdict is **"no
  evidence either way"**: no refutation criterion is met anywhere, and the support rule fails. No support is claimed.
- **Judgements (labelled so):** §5.3 item 1's "does not visibly imply" and Remark 6.1's construction (sketches).
- **Not checked by the referee:** b₃, b_S beyond the grid evaluation; the composite-base absorption; §5.3 item 3; §6 (a); the C10.1
  comparison; Lemma BAND's use in §1; run B's sampled data, the block-level analysis and `analyze.py`; `jt_check.py`; line E itself.
- **Conjectures 1, 2 and 4: nothing moves** (the theorems control events of probability e^(−O(|J|)); the three conjectures concern all
  b labels at probability e^(−Θ(b))). Nothing is claimed about the existence of nice numbers.

## SL.1 Single-label counts over ALL digit positions: a lower bound at the model rate for up to b^(1/3−δ) labels, and a two-sided bound for a logarithmic number of labels (ours; written; refereed once with independent recomputation, repairs applied, second pass on the repaired parts; not in Lean; problem P4) (2026-12-23 20:13–20:24, referee 20:46, repairs 20:48, second pass 20:50 UTC; `W2/P4-SINGLE-LABELS.md`, `W2/p4/`, `W2/REFEREE-P4.md` with its "Second pass", `W2/p4-ref/`)

- **Setting:** n uniform on I_b (all residue classes; NOT A_b); positions = all b digits of n² and n³; for a label set J (|J| = q) and
  multiplicities m (M = Σ m_v, M̄ = max m_v), E(J, m) = the roots in which each v ∈ J occurs exactly m_v times; the model
  P_b(m) = b!/(m!(b − M)!)·b^(−M)(1 − q/b)^(b−M).
- **Theorem B and Corollary B1** (proved as stated, conditional on line E's E1 and M1 (`PUSH24/E/PROOF.md` §5), each checked once):
  for b ≥ 2^100 with b mod 5 ≠ 1 and the explicit size condition, #E ≥ (1 − Δ_B)·#I_b·P_b(m); M ≤ b^(1/3−δ) ⇒
  #E ≥ (1 − 7b^(−δ/2))·#I_b·P_b(m) for b ≥ b₁(δ); every base, with b₁ depending on ω(b) for composite b and at least exp(exp(5/δ))
  there.
- **Theorem U** (proved as stated): #E/#I_b ≤ [P_b(m)(1 + Δ_U) + 4b^(−1/3)]/(1 − M/R_b − M/R_t), with the additive 4b^(−1/3) term.
- **Corollary U1** (the second pass): **(a)** every label once, ε ∈ (0, 1/8], M ≤ ε·log₃ b, b large: the ratio #E/(#I_b·P_b(m)) lies in
  [1 − 2ε, 1 + 5ε]: proved as stated (bound 1.507 at ε = 1/8). **(b)** multiplicities ≥ 2: proved as stated, in the exact form: for
  M̄₀ ≥ 2, ε ≤ 1/8 with ε·log₃(M̄₀ + 1) ≤ 1/12 and ε(1 + ln M̄₀!) ≤ 1/4, there is b₂(ε, M̄₀) such that for every b ≥ b₂ with
  b mod 5 ≠ 1, M̄ ≤ M̄₀ and M ≤ ε·log₃ b the ratio lies in [1 − 2ε, 1 + 5ε]. **Caveat:** the repair of U1 (b) (top ladder capped at
  b^(5/6)) was proposed by the referee, written out by the author and checked by the same referee: one referee, and the idea is his
  own. Both corollaries rest on line E's E1 and M1, each checked once.
- **Proposition A:** the middle-only statement is already line E's Lemma M1; with the exact ν it is proved in the range
  q ≲ (b/(2.2·10⁴ log₂ b))^(1/2) (beyond it a judgement).
- **Lemma LOW** (bottom digits): at most 3/b per position for primes, attained (the referee: the maximum of b·π is exactly 3 for primes
  up to 199); Z₃ ≤ 6^ω·b^(2/3). **Lemma TOP**: the leading digit equals a small label w with probability up to ≍ b^(−1/6)·w^(−1/2) for
  n² and of the shape b^(−1/6)·w^(−2/3) for n³; sharp at b ≡ 3, 4 mod 5 (the referee's exact values are 0.77 to 0.95 of the bound).
- **What stops the exponent** (a judgement where the report labels it so): the leading-digit bias costs about √|J|·b^(−1/6) on the
  lower bound; two-sided beyond log b, the top band of about 5κ ∝ |J| positions just below the leading digits.
- **Computations:** exhaustive 17 ≤ b ≤ 30 (the referee's own exhaustive counts at b = 23, 25, 29 for three label sets identical);
  samples at 32 to 40, not checked by the referee; `params.py` as corrected (Δ_B = 0.0100 at q = M = 1, b = 2^100; the largest allowed
  log₂ q/log₂ b: 0.262 at 2^100 by the referee against the author's 0.258, 0.326 at 2^1000).
- **(TB)** (the top-band statement, as restated): well posed, OPEN, checked by nobody; "the one open input" is a judgement.
- **Conjectures 1, 2 and 4: nothing moves** (P4 at |J| ≤ b^(1/3) is a statement at precision e^(−O(|J|)); the three conjectures need all
  b labels at precision e^(−Θ(b))).
- **Not checked by the referee:** residue-class claims, the samples at b = 32 to 40, line E itself; in the second pass nothing was
  re-run.

## TB.9 Conjecture T for b = 2q above the proved range: the profile of the levels, and a sufficient condition for the top level (ours; three small statements written and refereed once with independent recomputation; no new range of levels proved; not in Lean) (2026-12-23 19:39–20:28, referee 20:31, repairs 20:32 UTC; `W2/P1T-HIGH-LEVELS.md`, `W2/p1t-high/`, `W2/REFEREE-P1T-HIGH.md`, `W2/p1t-high-ref/`)

- **No second range of levels is proved.** TB.8 stays the sharpest proved statement; TB.9 adds no level.
- **The profile [computed]:** full trees at q = 5, 7, 11, 13 and levels 1 to 6 at q = 17, 19: at every level μ_i = b(1 − ρ_i) ≈ 2i + 1,
  within 0.07 for q ≥ 11 and i ≥ 3 (the random-digit heuristic); the inequality is tightest at the bottom and loosest at the top (the
  reading for large q a judgement). The referee recomputed three levels at q = 11: 8.991, 12.999, 16.998.
- **Lemma 2.1 and Proposition 2.2** (proved as stated): the per-node bound ch ≤ 2m (m = q − i) fails only at even nodes with Π₂ = Π₃ whose
  parity class has more than m free letters; at the top level i = q − 1 the failing nodes are exactly at the residue 3s ≡ −1, each with
  four children.
- **Corollary 2.3** (with the referee's repair R1): Σ_(R_(q−1))(2 − ch) ≥ 0 is a SUFFICIENT condition for level q − 1, whose only negative
  terms are at the residue 3s ≡ −1; it is OPEN. Computed margins 1,136 and 1,006,528 at q = 7, 11, both reproduced by the referee's own
  program, and 55,569,024 at q = 13 (the author's only).
- **Judgements (labelled so):** that the i² of the thresholds is intrinsic to the cap relaxation (from three LP thresholds 49, 143, 285;
  R2); that averaging over the slope could reach further (computed only for a carry-free proxy at q = 1009; R3).
- **Not checked by the referee:** q = 13; the author's programs (read, not run).

## EX.17 A numerical adversary on the comparison (CT_K): no refutation and no evidence for it; two kinds of extremal family; the edge families and the digit marginals of cubes (ours; computed; refereed once with independent recomputation, seven repairs applied) (2026-12-23 from 18:21, referee 20:18–20:27, repairs applied 20:25 UTC; `EX/Q-CT-ADVERSARY.md`, `EX/q12/` (protocol `EX/q12/PROTOCOL.md`, fixed 18:26 UTC before the first runs at 18:31), `EX/REFEREE-Q12.md`, `EX/q12-ref/`)

- **No refutation and no evidence:** nothing reachable is in the regime of (CT_K), which needs ln b ≥ 5·10⁴(4K + 1) (about 5.6·10⁵ at
  K = 2.54).
- **Coverage:** full runs at b = 3 (L = 5 … 11, D = 1; L = 5, 6, D = 2), b = 5 (L = 4 … 6), b = 7 (L = 4); edge scans only at b = 3, L = 12,
  b = 5, L = 7, b = 7, L = 5, b = 9, L = 4.
- **Worst values and their class:** the worst |Δ| decreases overall with L (α ≈ 0.36 at b = 3), not monotonically (the period-3 pattern).
  Most worst families (the 0.757 at b = 7, L = 4 among them) are indicators or disk-valued and lie OUTSIDE the unimodular class the
  chain to H1 needs (`EX/Q-CT.md` Lemma U); for that class the worst values are the unimodular adversary's: 0.464, 0.260, 0.133, 0.077 at
  b = 3, L = 5 … 8; 0.286, 0.089 at b = 5, L = 4, 5; 0.289 at b = 7, L = 4.
- **The edge families** see the digit marginals of cubes at the window's ends: at b = 3 the exact digit deviations of n³ are
  3^(−(μ+2)/3), 2·3^(−(μ+4)/3), 0 for μ ≡ 1, 2, 0 (mod 3) (computed for μ ≤ 11 by the author, re-derived as exact rationals for μ ≤ 9 by
  the referee); the period-3 pattern; the decay by about a factor b every three steps within a residue class of μ mod 3 (computed, not
  proved). **The generic families** sit at the sampling floor and appear equally on randomised base points (the randomised null).
  Nothing extremal is near a character, a quadratic phase or the carry event.
- **Five proved statements** (with the referee's repairs): (1) one carry bit (already Q11 Lemma C1); (2) the carry excess has mean zero;
  (3) window characters give Δ = 0 exactly (already in Q10, the Q10 referee); (4) proved for the bottom position at b = 3, μ ≥ 1 (positions
  where the corners agree see only the modulus); its top-position sentence is computed and a judgement; (5) (CT_μ) ⇒ (CT_K) with
  L = ⌈b/5⌉, m clamped at 0, the true threshold C < (10⁴ − 4)c. **(CT_μ) is STRONGER than (CT_K): it is NOT the narrowest open statement;
  (Δ-H1_K) of EX.15/EX.16 stays the narrowest.**
- **The protocol:** the author's own refutation criterion is met by its letter twice in the L-clause (the period-3 plateaus) and once in
  the D-clause (windows above n³, impossible in the regime); the referee confirms the reading "criterion mis-calibrated, not a
  refutation"; at L = 12 the null is extrapolated, not measured.
- **Judgements (labelled so):** "exactly two kinds" (among the families found); "c ≤ 1/3 is forced"; "the edge part should follow from
  complete exponential sums of n³".
- **Not checked by the referee:** the Adam and null-1 runs, the k = 2 scans, b = 9 and b = 7, L = 5, the D = 2 cells, the fits, the carry
  bias, the ablations.

## TB.8 Conjecture T for b = 2q at every level up to about √(q/96), uniformly in the level (ours; written; refereed once with independent exact tests; no repair needed, four notes applied; not in Lean) (2026-12-23 19:16–19:29, referee 19:36, notes 19:37 UTC; `W2/P1T-ALL-LEVELS.md`, `W2/p1t-all/`, `W2/REFEREE-P1T-ALL.md`, `W2/p1t-all-ref/`)

- **Theorem H:** for b = 2q, q prime, level i holds, i.e. T_{i+1}(2q) ≤ (2q − 2i)·T_i(2q), (a) for every odd i ≥ 3 and every prime
  q ≥ 36i² − 18i, (b) for every even i ≥ 6 and every prime q ≥ 96i² + 16i (the proof gives 96i² + 16i − 64), (c) at levels 1 to 4 for
  every prime q ≥ 5 (TB.4, TB.5).
- **Corollary H′:** T_k(2q) ≤ T₁(2q)·∏_(1≤i<k)(2q − 2i) for every k with 96(k − 1)² + 16(k − 1) ≤ q, and for every k ≤ 5 at every prime
  q ≥ 5; for example k ≤ 11 at q = 10⁴ and k ≤ 102 at q = 10⁶.
- **New:** a diagonal-balance lemma (the four caps force |m₀₀ − m₁₁| ≤ 2A − N ≤ E + 1 in every family) gives a closed family bound
  σq + κ, σ ∈ {0, 1, 2}, κ ≥ −6δ(E + 1); the zero-pattern lemmas, proved for every i, say which families have slope 0 and that they
  never meet in a pairing; for even i the class 3s ≡ −1 is paid through Lemma 4, whose proof is uniform in even i.
- **The thresholds are about 3 to 12 times the computed ones** of TB.6 and TB.7 (odd i: 36i² − 18i against 12i² − 10i + 1; i = 6, 8:
  3,552 and 6,272 against 293 and 521); TB.6 and TB.7 stay the sharper statements at the levels they cover; TB.8 does not replace them.
  The author's computed levels 10 and 12 (q ≥ 813, q ≥ 1169) are computed only, not refereed.
- **The referee's independent exact tests** (his own code; tests, not proof): family-bound LPs at i = 3, 5, 9, 11 (2,160 at i = 9 and
  3,344 at i = 11), grandparent LPs at i = 6, 10, 12 (672, 2,400, 1,824), the zero-pattern enumeration to i = 80: 0 failures. His tests
  share with the author's code the definitions of Lb and E.
- **OPEN:** the levels between about √(q/96) and q − 1 (the tree has q − 1 levels; the method sets a slope of order q against
  constants of order i² and stops near i ≈ √q: the last clause a judgement) [Superseded 2026-12-24 in part by TB.11: the product bound T_k(2q) ≤ T₁(2q)·∏(2q − 2i) holds at every depth for every prime q ≥ 47; the per-level form above √(q/96) stays open outside the computed ranges of TB.11's Theorem 2]; level 5 at 41 ≤ q ≤ 139 [Superseded 2026-12-24: level 5 holds at q = 41, 43, 47, 53, 59, 61, 67 by exact counts (TB.10, computed); open at 71 ≤ q ≤ 139; the product bound for 2q holds at every depth for every prime q ≥ 47 (TB.11).]; the gaps below the thresholds at
  each level; every level ≥ 5 for b = 2q²; every level of every other composite base that is not a prime power. Conjecture T stays
  open in general.
- **Not checked by the referee:** the levels between √(q/96) and q/2 and above; the computed levels 10 and 12; the step from nice
  numbers to the tree; `closedtest.py` beyond its role; whether sharper closed constants are possible.

## EX.16 The open statement behind H1 as an exact sum of squares, and as a bilinear statement sufficient for H1; the identity of the four corners gives no inequality in the needed direction (ours; written; refereed once with independent recomputation, repairs applied; the referee's label EX.Q13) (2026-12-23 19:02–19:21, referee 19:28, repairs 19:29 UTC; `EX/Q-CORNERS.md`, `EX/q13/`, `EX/REFEREE-Q13.md`, `EX/q13-ref/`)

- **(Δ-H1_K) is NOT proved; nothing unconditional about existence follows.**
- **Theorem 1, Corollaries 1, 2** (proved as stated; the referee's own recomputation at (b, L, D) = (3,5,1), (3,6,1), (5,5,1) to
  1.1·10⁻¹⁵): the weighted average of 𝓑 is real and equals the sums of squares SOS1 and SOS2 (Schatten 4-norms of digit rectangles);
  the truncation to J(r,s) costs nothing; avg 𝓑 ≥ −1/(S − 1), so (Δ-H1_K) is an UPPER bound on a sum of squares.
- **(MS_K)** (the restatement): the mean square over r of the averages of f(n + r)·conj f(n) over b^D consecutive terms of n + b^μℤ is at
  most (e^(−4Kb)/(512b⁴))·Σ w_r. (MS_K) ⇒ (Δ-H1_K) at ε^Δ(1 + 2b^(−D)); (Δ-H1_K) ⇒ (MS_K) at ε^Δ + b^(−D), an ADDITIVE loss (the
  referee's repair), ε^Δ = e^(−4Kb)/(512b⁴).
- **The sandwich** (proved as stated), with θ_m the best correlation of f on a digit rectangle with a rank-one test function and
  E^π its weighted average: (E^π θ)² ≤ (avg 𝓑 + δ_D)/ρ ≤ E^π θ, ρ → 1, δ_D ≤ 3b^(−D). **The bilinear statement E^π θ ≤ ε^Δ/ρ is
  sufficient for H1 with no loss; E^π θ ≤ (2ε^Δ)^(1/2) is only necessary** (the referee confirmed; the sufficient statement is not
  trivially false).
- **Resampling:** 𝓓 = E_V 𝓑(f_V) (the common translate is an average of the same positive form); the constant block shift; **Lemma D″**
  (Theorem D for it, constant 5·(13π²/4)^(3/2) ≈ 908 ≤ 925) and (CT^(B,sh)_K)(h_b) ⇒ (Δ-H1_K) (proved by re-derivation).
- **Proposition 2** (the referee's wording): its instance is outside the class of (Δ-H1_K) (the n-weight is not a square-digit
  product); it refutes the principle "the true fibre is at most the fibre average plus ε" for positive identical-corner forms with an
  arbitrary weight; it does not contradict (Δ-H1_K). **Lemma T** (as repaired): the 16-term splitting leaves the same form evaluated at
  g = f − Pf, a wider class, not an instance of (Δ-H1_K). **N1 to N4** are all the function f ≡ 1 on J. **The two implications about
  single-copy bounds** (proved): (Δ-H1_K) gives an unweighted single-copy bound at e^(−Kb)/(2b) (Lemma P); (CT⁴_K) gives an
  f_J-weighted one at e^(−4Kb).
- **Computations:** the author's identities at b = 3 and 5 (to 1.5·10⁻¹⁵); the referee's own recomputation as above; exact in-class
  examples at b = 3 with both signs: L = 5 verified in exact rationals by the referee (±0.14); L = 6 (+436/6561, −503/6561) computed by
  the author, families now printed, not reproduced by the referee.
- **The author's judgement (recorded as a judgement):** what remains is cancellation along the cubic progressions, the Weyl-sum problem
  where Theorem L stops; nothing narrower than (Δ-H1_K) was found.
- **Not checked by the referee:** Lemma D″ numerically, the L = 6 and h = 2 rows, the unfrozen `mono` runs, `dsh_bound.py`, the case
  (3, 7, 2), one [J] of §2.3, anything of `EX/q12/`.

## TB.7 Conjecture T for b = 2q: the even levels 6 and 8 (ours; written proof plus exact LP-duality certificates; refereed once, the certificates independently re-computed; repairs applied; not in Lean) (2026-12-23 18:45–18:56, referee 19:09, repairs 19:10 UTC; `W2/P1T-EVEN.md`, `W2/p1t-even/`, `W2/REFEREE-P1T-EVEN.md`, `W2/p1t-even-ref/`)

- **Theorem G:** for b = 2q, q prime: level 6, T₇(2q) ≤ (2q − 12)·T₆(2q) for every prime q ≥ 293; level 8, T₉(2q) ≤ (2q − 16)·T₈(2q)
  for every prime q ≥ 521. With TB.4, TB.5 and TB.6 (Theorem F as repaired): T_k(2q) ≤ T₁(2q)·∏_(1≤i<k)(2q − 2i) for every k ≤ 9 and
  every prime q ≥ 521.
- **Method:** Lemmas 1 to 3 (the pairing at two depths and the grandparent flip) reduce each even level to bounds on families; the
  four-cap linear programs, certified by weak duality with a dual basis affine in q, remove every residue class except 3s ≡ −1. That
  class's negative bound is paid by the surplus of the plain residues through the count lemma (Lemma 4), with payment thresholds
  113 (i = 6) and 204 (i = 8).
- **The referee's check:** the setup re-derived, the count lemma and the payment read line by line; his own exact code
  (`evenref.py`) reproduces every threshold, all 168 + 352 pair polynomials and the payment thresholds 113 and 204, with the affine
  dual checked as inequalities in q; his own count T₇(38) = 6,787,529,486 equals the author's. The counts at small q (q = 7 to 19)
  are tests of the lemmas, NOT of the theorem, which starts at q = 293. His caveat (his §6): "My re-implementation follows the same
  mathematical route: the same LPs, and a dual taken at the same large q₀. It checks the arithmetic and the certificates, not
  alternative formulations. The two codes share the definitions of Lb (L5 Step 2) and E (L3 Step 3); an error in those definitions
  would be common to both."
- **OPEN:** level 5 at the primes 41 ≤ q ≤ 139 (a count for q = 41 to 67 is running on one program; nothing of it is recorded) [Superseded 2026-12-24: level 5 holds at q = 41, 43, 47, 53, 59, 61, 67 by exact counts (TB.10, computed); open at 71 ≤ q ≤ 139; the product bound for 2q holds at every depth for every prime q ≥ 47 (TB.11).];
  levels 6 and 8 below their thresholds; every even level ≥ 10 (a judgement that the structure continues); every level ≥ 5 for
  b = 2q²; every level of every other composite base that is not a prime power. Conjecture T stays open in general.
- **Not checked by the referee:** the step from nice numbers to the tree; i ≥ 10; the gap batch; the code of `fam6.c` and
  `classcheck.py` beyond comparing outputs; whether a sharper member bound would lower the special threshold.

## EX.15 The open comparison behind H1, narrowed: H1 follows from (Δ-H1_K), whose flatness-free core is (CT^B_K); proved obstructions (ours; written; refereed once with independent recomputation, repairs applied; the referee's label EX.Q11) (2026-12-23 18:21–18:51, referee 18:59, repairs 19:00 UTC; `EX/Q-CT.md`, `EX/q11/`, `EX/REFEREE-Q11.md`, `EX/q11-ref/`)

- **(CT_K) is NOT proved. Nothing unconditional about existence follows.**
- **Lemma P** (proved, under Lemma R's hypotheses L ≥ 8·10⁴, 8 ≤ D ≤ L/10⁴): the precision e^(−4Kb)/(1024b⁴) suffices for (CT_K); only
  J = I_b is used. **Lemma U** (proved): H1 follows from its unimodular case, at the cost of constants. **Lemma D′** (proved): Theorem D
  and Lemma I hold for partial translates that resample one block of base digits (𝓓♮: only the window digits; 𝓓^B: h base digits at a
  block). **Proposition S′** (proved): (CT^B_K)(h_b) ⇒ (Δ-H1_K) ⇒ H1 (for every K″ ∈ (2.53, K), with H2 and H3), h_b = ⌈50Kb/(c* ln ln b)⌉
  = o(b).
- **(Δ-H1_K)** (the repaired report's §8, quoted): "K > 2.53 fixed (e.g. K = 2.54). There is b₀ such that for every prime power
  b ≥ b₀ with b mod 5 ≠ 1 and b mod 4 ≠ 3, with L = ⌈b/5⌉, D = ⌈(4K+1)b/ln b⌉, μ = L − D − 3, ℓ₃ = 2L + 4D, ℓ₂ = L + 4D,
  M₃ = b^(ℓ₃−μ), M₂ = b^(ℓ₂−μ); R = S₀ = b^D, w_r = 1 − r/R, w_s = 1 − |s|/S₀, Ω = Σ_(1≤r<R, 1≤|s|<S₀) w_r w_s; J = I_b, N₀ = |J|,
  J(r,s) = J ∩ (J − r) ∩ (J − sb^μ) ∩ (J − r − sb^μ); h_b = ⌈50Kb/(c* ln ln b)⌉ with c* = 5·10⁻¹⁸; the following holds for every block B
  of h_b consecutive integers with B ⊂ [1.01L, 1.995L), and for all functions φ_j : [b] → ℂ (μ ≤ j < ℓ₃) and ψ_j : [b] → ℂ (μ ≤ j < ℓ₂)
  with |φ_j(d)| = |ψ_j(d)| = 1 for all d and ∏_(j∈B) sup_(β∈ℝ)|b⁻¹Σ_(d<b) φ_j(d)e(βd)| ≤ e^(−5Kb). With 𝔉(x) = ∏_(0≤i<ℓ₃−μ) φ_(μ+i)(d_i(x))
  and 𝔊(y) = ∏_(0≤i<ℓ₂−μ) ψ_(μ+i)(d_i(y)), |Ω⁻¹ Σ_(1≤r<R, 1≤|s|<S₀) w_r w_s N₀⁻¹ Σ_(n∈J(r,s)) ∏_(c=1..4) 𝔊^(c)(⌊(n+h_c)²/b^μ⌋ mod M₂)
  𝔉^(c)(⌊(n+h_c)³/b^μ⌋ mod M₃)| ≤ e^(−4Kb)/(512 b⁴), where h = (0, r, sb^μ, r + sb^μ), and 𝔉^(c) = 𝔉 for c ∈ {1, 4}, 𝔉̄ for c ∈ {2, 3}
  (likewise 𝔊)." (Δ-H1_K) is sufficient for H1; that it follows from H1 is not shown; "narrowest in this chain" is a judgement.
- **Route (a):** 𝓑 − 𝓓 splits exactly into a base-point part and a carry part from one bit (Lemma C1); what the measure of the carry
  event gives (Lemma C2: only 2b^(−m₀)); the carry part is not needed. **Route (b)** (hybrids) stops at a single-digit decorrelation
  stronger than (CT^B_K); **route (c)** (the transfer operator) is a restatement; their stopping points are labelled judgements.
- **Obstructions (proved):** N1, N2: (CT) fails for window functions that are not digit products (N2 with random signs and a small
  Fourier sup, with its bounds); N3: for block products with one block of L consecutive window positions (a variant, not (CT_K)
  itself); N4: for an arbitrary unimodular weight in place of the square digits; N5: (CT) with four independent corner functions
  implies an f_J-weighted single-copy bound on intervals of the O1/O2 type of `Q-CUBES.md`. "(SB_dig) ⇒ (CT⁴_K)". That a proof must
  use that the four corners carry the same function, or prove such a single-copy bound, is a JUDGEMENT. [Superseded 2026-12-23: vacuous as worded, see the update below.]
- **Computations:** the author's `dext.c` (Lemma D′ exact at b = 3, 5, 7, L ≤ 7); the referee's brute-force recomputation of both
  partial translates (20 cases, worst ratio 0.0715).
- **Not checked by the referee:** route (b)'s digit-sum paragraph, §4.3, the [J] parts, the author's programs, whether the f_J
  weight can be removed.
- **Update (2026-12-23 19:28 UTC; the referee of EX.16, `EX/REFEREE-Q13.md` §3 (c)):** the judgement above is vacuous as worded (its second
  branch is always taken). Corrected sentence (the referee's; proved for the two implications, a judgement for the last clause): "Every proof of (Δ-H1_K) proves an unweighted single-copy bound |E_(I_b) 𝔉(X³(n))| ≤ e^(−Kb)/(2b) for unimodular
  cube-window digit products with a flat block (Lemma P), and a proof of the four-independent-corner version (CT⁴_K), such as the
  moment route through (SB_dig), would prove an f_J-weighted one at e^(−4Kb); so the identity of the four corners is not needed to
  avoid a single-copy problem, and what it could buy is only precision (the exponent), which we judge not to change the kind of
  problem."

## TB.6 Conjecture T for b = 2q at the odd levels 3 to 17, and level 5 up to a finite gap (ours; written; refereed once with independent recounts; the referee's repair checked by the author; not in Lean) (2026-12-23 18:06, referee 18:40, repairs 18:42 UTC; `W2/P1T-LEVEL5.md`, `W2/p1t/level5/`, `W2/REFEREE-P1T5.md`, `W2/p1t5-ref/`)

- **Theorem F** (as it now stands): for every odd i with 3 ≤ i ≤ 17 and every prime q ≥ q₀(i) = 12i² − 10i + 1, with no congruence
  condition, T_{i+1}(2q) ≤ (2q − 2i)·T_i(2q). Thresholds 79, 251, 519, 883, 1343, 1899, 2551, 3299 for i = 3, 5, …, 17. At i = 3 it is
  Theorem E of TB.5 with the same 79.
- **Its two parts and their standing:** the author's proof (Lemma 6′, Steps 1 to 5, and a finite exact computation per i,
  `oddtable.py`), refereed once, the threshold re-derived by hand and by the referee's own script for every odd i ≤ 17; and the
  classes where ord_q(3s) divides i − 2, covered by the referee's two-cap argument (his §3: both caps on the bad diagonal give
  Φ ≥ 4N − 6A ≥ q − 16i + 9), checked line by line by the author and on 88,942 families (q = 7, 13, 19, 31 at i = 5, least margin 10).
  For i ≥ 19 the last step was not run (a judgement that the pattern continues).
- **Level 5:** proved for q ≥ 251 (Theorem F); holds for 149 ≤ q < 251 by the referee's exact four-cap linear program (thresholds
  49, 143, 285 for i = 3, 5, 7; the referee's computation, confirmed at the three thresholds by an exact script of the author;
  NOT refereed as a proof); exact counts for 7 ≤ q ≤ 37 (the author's to 31, the referee's independent counter throughout and at
  37); OPEN at the primes 41 ≤ q ≤ 139 (a count is running; no outcome is recorded). [Superseded 2026-12-24: level 5 holds at q = 41, 43, 47, 53, 59, 61, 67 by exact counts (TB.10, computed); open at 71 ≤ q ≤ 139; the product bound for 2q holds at every depth for every prime q ≥ 47 (TB.11).]
- **Recounts:** every count of the author reproduced by the referee's own counter; every family inequality checked on data at
  q = 7 to 37, no violation.
- **OPEN:** every even level i ≥ 6 for 2q (the flip is missing at the members and at their parents; with the referee's four-cap
  family bound only the class 3s ≡ −1 still fails at i = 6, a computation at one q; level 6 verified only at q = 7, 11, 13, 17);
  every level ≥ 5 for 2q²; every level for other composite bases that are not prime powers.
- **Conjecture M** (a conjecture): the consecutive ratios r_i = T_{i+1}/((b − 2i)T_i) are non-increasing in i for i ≥ 2; it rests on
  about 270 pairs (not 864: R5).
- **Not checked by the referee:** the author's code, i ≥ 19, the even-level linear program, 2q².

## EX.14 The two-sided question for cubes: what is proved, and the open comparison (CT) (ours, from an outside model's lead; written; refereed once with independent recomputation, repairs applied; the referee's label EX.Q10) (2026-12-23 18:19 referee, repairs 18:23 UTC; `EX/Q-CUBES-TWOSIDED.md`, `EX/q10/`, `EX/REFEREE-Q10.md`, `EX/q10-ref/`; the lead `ADVISOR/2026-12-23-cubes.md`)

- **Nothing unconditional about existence follows.** (CT_K) and (SB_dig) are open.
- **The exploration identity and Proposition W** (proved): on A_b, H1 ⇒ W3 ⇒ S3; W3 can replace H1 in step 3 of the
  conditional theorem as written there (`EX/CONDITIONAL.md` not edited). Whether K > 2.3322 carries over to W3 was NOT checked.
- **Lemma R and Theorem D** (proved as stated; the referee re-derived every carry, edge and constant): after two van der Corput
  steps on the cube box, the average 𝓓 over a uniform common translate satisfies |𝓓| ≤ 4(2 + ln H)·Γ^(1/2)·max|Â₁|, Â₁ the
  Fourier transform of the function of one block of h digits (H = b^h) of one corner, every other factor (all four corner words
  outside that block, and any bounded weight of n, the square factors) arbitrary. **Lemma I** (proved): Γ ≤ (13π²/4)³·Σ|Ξ|²
  (33,004 ≤ 3.4·10⁴; 4·√33,004 = 727 ≤ 740), for H ≥ 156; Γ → 1 for blocks in the interior of the window.
- **Proposition S** (proved): (CT_K) with K > 2.53 implies H1 with that K, for every c* and flatness threshold η_b → 0.
- **Theorem L** (proved, AS RESTATED after the referee): fix K > 0, ε ∈ (0, 1/16), D := ⌈(4K+1)b/ln b⌉; for every large prime
  power b and n on an interval J ⊂ [b^(L−1), b^L) with |J| ≥ b^(L−1)/2 or a class mod b − 1 inside it (including I_b, A_b): if the
  cube digit functions in the window [L − D − 3, 2L + 4D) have ∏W ≤ b^((1/16−ε)L) and some block of at most L/250 consecutive cube
  positions in [1.01L, 1.995L) has ∏F ≤ e^(−5Kb), then |E ∏| ≤ e^(−Kb), with arbitrary factors at every square digit and every
  cube digit outside the window. The first version allowed any D ≤ L/10⁴ and fails for ε below about 3.2·10⁻⁴. Coverage: dense
  terms with |I| ≲ 0.105L and leaves with few unexplored positions, NOT the bulk |I| ≈ L/2; two-sided only outside the window
  (inside it at most about L/8 heavy factors).
- **(SB_dig) ⇒ (CT_K)** (proved, with two repairs: block lengths in [δL, 2δL], "for every J"); (SB_dig) is at least as strong
  as (CT_K), not weaker.
- **The lower bound (61)** (proved) excludes only arguments that see the window functions through ‖G‖₂ alone. **The
  Rudin–Shapiro block version** (Proposition RS, proved): a base-2 comparison for four-corner block products implies the
  Rudin–Shapiro sequence along cubes; (CT_K) is not shown to imply it.
- **(CT) for window functions that are not digit products is false:** the referee's judgement with a sketch, turned by the
  author into a proof (the indicator of the attained window values: 𝓑 ≈ 1, 𝓓 ≤ b^(−5D−3)) after the referee's pass, NOT
  re-checked. So a proof of (CT_K) must use the product structure.
- **Numerical search** for a counterexample to (CT_K) at b = 3, 5, 7 (the referee's): worst |Δ| 0.37, 0.19, 0.10, 0.058 at b = 3,
  L = 5 to 8; 0.20, 0.057 at b = 5, L = 4, 5; 0.065 at b = 7, L = 4, decaying with L like sampling noise: not refuted, and no
  evidence of truth at large b.
- **Correction:** the report's correction of the lead's (46) was wrong and is withdrawn: (46) holds; no proved claim is affected.
- **Not checked by the referee:** the report's §5.4, the papers, Theorem D's Steps 2 and 4 numerically, whether K > 2.3322
  carries over to W3.

## BX.8 No further congruence for every admissible base from 3,202 to 7,021, by certificates verified with a second program (ours; computation + the written proof of BX.7; the certificates checked by the referee's own verifier) (2026-12-23 17:51–18:02 UTC; `W2/REFEREE-P6B-CERT.md`, `W2/p6b-ref/cert/`; the report `W2/P6-TEMPLATES.md` §7a; certificates `W2/p6b/cert_3202_7021.txt` (sha256 17a45bcdc79406c4c701a9bbd11288adb452ea652917005a15327f2e17a7351b), `cert_retry_3202_7021.txt` (sha256 90f04cd6d1766828d38881c392fa878f4ada4225bbc93ea899e507f1aabe1679), `cert_3202_7021_SUMMARY.txt`, `cert_sha256.txt`)

- **A certificate** is a list of explicit members of one root class whose images under Φ = (v_2, v_5, φ_1, φ_2, σ) span the
  index-3 lattice M. **Why the checks suffice** (the referee, proved): for K ≥ 640, Proposition 5(a) puts every template vector in
  Λ_C; every image lies in M; a rank-5 span of index 3 inside M is M itself; with Implication* this gives Λ_C = Λ_triv. His added
  checks: completeness of the classes, derived by himself (no class can be empty for K ≥ 640); K on each line; images in M; at
  least two members; no duplicates.
- **Counts:** 2,292 admissible bases; 17,691 classes expected (derived independently), present and verified; 0 failures, 0
  missing, 0 extra; the 724 classes of the author's declared second pass each have their certificate; wall time 596 s on one M4
  core; a tampered copy was caught three ways.
- **For the record (the referee's sentence):** "For every admissible base 3,202 ≤ b ≤ 7,021 (2,292 bases, 17,691 root classes),
  P6 holds: stored certificates (explicit roots per class), checked by a second, independent program, combined with the written
  proof that every template vector lies in the class lattice for these bases (refereed once, not in Lean)."
- **State of item P6:** verified for every admissible 12 ≤ b ≤ 100 (BX.6); proved for b ≥ 7,022 (BX.7); certified for
  3,202 ≤ b ≤ 7,021 (here); OPEN for the admissible bases 101 ≤ b ≤ 3,201 (1,860 bases, 11,597 classes), where two computations
  are running; no outcome is recorded. [Superseded 2026-12-24 by BX.9 and BX.10: 101 ≤ b ≤ 3,201 verified; nothing of P6 is open
  from base 12 on.]

## C1.5 Conjecture 1 on its family reduced to the open estimate H1 and statements of the outside paper: the exterior estimate EXT′ proved by the paper's transfer argument with a state (ours; written; refereed once with independent recomputation, repairs applied; not in Lean; problem P15) (2026-12-23 17:26–17:43, referee 18:00, repairs 18:00 UTC; `EX/P16-EXT.md`, `EX/p16/`, `EX/REFEREE-P16.md`, `EX/p16-ref/`)

- **Conjecture 1 is NOT proved: H1 is open.** What follows is a conditional theorem.
- **Theorem E** (proved, conditional on H3^int′): uniformly in r ≤ 2, R and W, Pr(X^R ∩ {W ⊆ D}) = (1 + o(1))·ν(R, W) for |W| = O(1)
  and ≤ e^(O(b/log b))·ν(R, W) for |W| ≤ b/20 + 2; hence EXT-a⁺ with C_X = 1 and EXT′ with C₁ = C₂ = 1.
- **Theorem P16** (the referee's statement as it stands): assume H1 (any fixed K > 1 + 2.2 ln 2): **open**; H2: a lemma of this
  program, checked once; H3⁺ = H3 + §4 (1)–(2) + §10 (1), (1t): statements of the paper, each read line by line by one reader;
  H3^int′ = the paper's lines 117, 71–75, 164 (with the Cauchy step of 170–172), (4) at 216, (5) at 236–240 (family size as a
  parameter), 244, §5 (1) with 266 and 307, §6 (1), §7 (1), each for lists of size ≤ b/20 + 4: statements of the paper used within
  their stated scope, each read line by line by one reader (§7 (1) by three); nothing new assumed. (The repaired report adds the
  collision part of line 182 to that list: the author's addition, after the referee's pass.) Then for all sufficiently large b in
  {2^k : k ≥ 3, 4 ∤ k}, Q₁(b) ≤ (b/2)(b/2 − 1)·Q₀(b); more precisely Q₁ ≤ (676/625 + o(1))·M₁ and Q₀ ≥ (1 − o(1))·M₀; the threshold
  is ineffective.
- **Proved outright:** Proposition S (the sign identity for prescribed labels), Lemmas T, F, Θ. **A step-by-step correspondence to
  the paper's proof, checked once:** Theorem J^R (the pattern version of §4 (1)–(2)) and the §8 chain. [Superseded 2026-12-23: checked by two referees, see the update below.]
- **The referee's finding on the hypothesis as first written (in his words):** "H3^int is NOT the paper as written": of its 18
  displays 8 are used within their stated scope, one ((5)) with a larger family than stated, its proof generic, and 8 are specific
  to the paper's distinctness setting and were replaced by the report's own proved arguments; and "line 182 is false as written for
  a forbidden label": for b = 2^k and the forbidden label 0 the units digit of n³ is 0 with probability at least b^(−1/3)/2, not
  O(b^(−1/2)) (Pr·√b = 1.41, 2.0, 2.83, 4.0, 5.66, 8.0 at k = 3 to 18). The paper's own results are unaffected (line 254 uses the low
  failure only for A = ∅). In the report this part is replaced by Lemma Θ. [Superseded 2026-12-23: see the correction in the update below.]
- **Negative results:** route (c) shows, over the class of all probability laws on exterior words, that no bound of the doubled
  mass by distinctness-and-avoidance probabilities on supersets of one fixed set holds (narrowed by the referee; ratio
  ≈ n_T³/(3n_e²)); route (b)'s figure 6.25 is a heuristic.
- **Recomputations (the referee's):** Proposition S by his own checker (9,165 configurations, a mutated kernel caught); b = 32 by his
  own counter: counts 4,717 and 3,038 identical, S₁ = 0.7531, S₂ = 0.7784, 10S₁ + 8S₂ = 13.76 (allowed 75); small bases cannot
  test the asymptotic claim.
- **Not checked by the referee:** the paper's displays in H3^int′ themselves (H8's and H27's re-derivations used); H1, H2, C1.3's
  Theorem C beyond the places changed; the report's `verify16.py` and `lowpat.c`; the outside Lean development.
- **Update (2026-12-23 18:42 UTC; second referee, `EX/REFEREE-P16-SECOND.md`, `EX/p16-ref2/`; the report repaired, R8 to R11):**
  Theorem P16 is proved with repairs, conditionally, no mathematical gap found; the pattern argument has been "checked by two
  referees at the depth of a step-by-step correspondence with the paper" (the second referee's wording). The hypothesis list as
  the repaired report states it: H1 (open), H2 (checked once), H3⁺ = H3 + §4 (1)–(2) + §10 (1), (1t), and H3^int′ completed by
  R9 = the paper's lines 117, 71–75, 164 (with the Cauchy step of 170–172), the collision part of 182, §2's continuous estimates
  through depth c with unequal word lengths (lines 50 and 248), §4.1's set-up (lines 224–232), (4) at 216, (5) at 236–240 (family
  size as a parameter), 244, §5 (1) with 266 and 307, §6 (1), §7 (1), and §8's separation of the outside tests (lines 627, 638,
  640), each for lists of size ≤ b/20 + 4: statements of the paper used within their stated scope, read by H8 or H27; the R9
  additions are not new assumptions. **Correction of the earlier sentence on the paper's line 182:** the line is false as written
  (confirmed by direct count: Pr(n³ ≡ 0 mod 2^k) = 2^(−⌈k/3⌉) for k = 3 to 20), and the paper itself states and proves the right
  rate at its line 751 (§9.1, the report's Lemma Θ) and uses the low start with a nonempty list at line 749; the earlier wording
  that this case was read by nobody is withdrawn. R10: the e^(−4b) of the report's §3.4 step 1 needs G larger than the paper
  needs; R11: the factor e^(0.3) holds for r + |W| ≤ 5, which covers EXT-a⁺ (ii). Q₁ ≤ (676/625 + o(1))·M₁ unchanged.
  The second referee reproduced the small-base tests with his own programs (b = 32 depths 1 to 5, b = 64 depths ≤ 4; Proposition S
  on 2,576 word pairs). Not checked by either referee: the H3^int′ displays beyond scope and wording (read once by this
  program), H1, H2, b = 64 at depth 5, the outside Lean development. Conjecture 1 stays OPEN: H1 is open.

## TB.5 Conjecture T at level 3 for the bases 2q, and for 2p² (ours; written; refereed once with an independent recount, repairs applied; the 2p² proof written by the referee and checked once by the author; not in Lean) (2026-12-23 17:27, referee 17:47, repairs and the check of the 2p² proof 17:48 UTC; `W2/P1T-LEVEL3.md`, `W2/p1t/level3/`, `W2/REFEREE-P1T3.md`, `W2/p1t3-ref/`, `W2/REFEREE-P1T3-R4.md`)

- **Theorem E** (proved; refereed once, every step checked): for every prime q ≥ 79 and b = 2q, Σ_(r∈R₃(b)) (Lb(r) − 6) ≥ 0,
  hence R₃ is good and T₄(2q) ≤ (2q − 6)·T₃(2q). **Level 3 for b = 2q:** T₄(2q) ≤ (2q − 6)·T₃(2q) for every prime q ≥ 5 (q ≥ 79
  by Theorem E; 5 ≤ q ≤ 73 by exact count, recounted independently by the referee to q = 199, with every inequality of the
  proof checked on data at those 44 primes). With TB.4 (levels 1, 2, 4): T_k(2q) ≤ T₁(2q)·∏_(1≤i<k)(2q − 2i) for k ≤ 5.
- **The method:** the depth-2 PARENTS are flipped (by the translation p ↦ p + 2q², which keeps the letters), and the sibling
  families are bounded as a whole, not node by node; the tight class is the non-special (0,0) family with w₁ = 0, paired
  with its image, which sets the threshold 79 ((q − 79)·n₀₀ + (q − 23)·n₁₁).
- **b = 2p²** (written by the referee, checked once by the author line by line with his own class table and exact counts;
  not in Lean): for every prime p ≥ 13, T₄(2p²) ≤ (2p² − 6)·T₃(2p²) (the threshold from p² − 6p − 73); b = 50, 98, 242 by exact
  count, also 338. So level 3 holds for b = 2p² for every prime p ≥ 5 as well, and with TB.4 (the repaired report's §7):
  T_k(2p²) ≤ T₁(2p²)·∏_(1≤i<k)(2p² − 2i) for k ≤ 5 and every prime p ≥ 5.
- **Corrected judgements:** levels ≥ 5: the parent flip exists at every odd level (also 7) and is missing at every even
  level ≥ 6 (repair R5); the counts as functions of q: T₂(2q), T₃(2q) are not polynomials of degree ≤ 3 (resp. ≤ 4) on any
  residue class of q modulo a divisor of 24 (only what was tested, R6); "not quasi-polynomials" in general is a judgement.
  The author's first judgement on 2q² (an obstruction) was wrong (R4).
- **Not checked by the referee:** the author's programs as code (compared by output); levels ≥ 5; 2p² beyond p = 13 by
  computation.
- Conjecture T stays open in general: at levels ≥ 5 for these bases and at every level for every other composite base that is
  not a prime power.
- **Pointer (2026-12-23):** level 3 for 2q is the case i = 3 of Theorem F (TB.6), with the same threshold 79.

## BX.7 No further congruence: a theorem for every admissible base from 7,022 (ours; written; refereed once with independent exact recomputation, repairs applied; not in Lean; problem P6) (2026-12-23 16:35, referee 17:38, repairs 17:39 UTC; `W2/P6-TEMPLATES.md`, `W2/p6b/` (certificate files not published yet), `W2/REFEREE-P6B.md`, `W2/p6b-ref/`)

- **Theorem P6\*** (the referee's statement as it stands): let b ≥ 2 with b mod 5 ≠ 1, b mod 4 ≠ 3 and K := ⌊(b − 2)/5⌋ ≥ 1,404
  (equivalently b ≥ 7,022; the least such bases per b mod 5 = 2, 3, 4, 0 are 7,022, 7,028, 7,024, 7,025). Then for every r with
  r²(r + 1) ≡ b(b − 1)/2 (mod b − 1) and C = {n ∈ I_b : n ≡ r (mod b − 1)}, Λ_C = Λ_triv: BX.6's P6(b, C).
- **Proposition 1:** for every polynomial with nonnegative integer coefficients no cube coefficient is 2 or 5, and the numbers of
  cube coefficients ≡ 1 and ≡ 2 (mod 3) equal those of the coefficients; so every template vector is annihilated by four
  invariants, and the labels 2, 3, 5, 8 never get a pivot.
- **TC\*:** three explicit families of template pairs (degree ≤ 13, large coefficients, on Sidon supports) give a unitriangular
  set of template vectors for every label t ≥ 9 and t = 4, 6, 7.
- **The slot lemma** with large windows places templates in roots of a given class above the thresholds K ≥ 640, 507 and 1,404;
  the 13-digit absorber never carries.
- **S8\*:** five explicit vectors of Λ_C (three W-type, two Q-type) have images of determinant of absolute value 3 under the four
  invariants and the digit-sum map; the index-3 lattice is exactly the image of Λ_triv, so the conclusion is Λ_C = Λ_triv and
  not a sublattice.
- **The referee's recomputation:** 12 bases from 7,022 to 25,005 (every residue mod 5 and mod 3), all 68 classes, 11,380 template
  vectors and 340 W/Q vectors, 0 mismatches, determinant −3; the index of the span of all actual vectors exactly b − 1 in all
  classes of 7,022 and 7,029; Proposition 1 on 98,992 polynomials, 0 failures.
- **TC\* and S8\* replace the first referee's open pair TC′/S8 faithfully;** TC′ itself stays unproved (S8 is now a corollary for
  b ≥ 7,022).
- **OPEN:** the admissible bases 101 ≤ b ≤ 7,021 (4,152 bases, 29,288 classes), a finite computation. The report's method 2 for
  810 to 3,201 fails at 522 or more of its 1,435 bases (the referee), so no cost estimate for that range is sound. A
  computation for 3,202 to 7,021 has been run and awaits an independent check; no outcome is recorded.
- **Not checked by the referee:** the report's own programs, the class counts, the cost samples, the §9 variant.
- **Update (2026-12-23 18:03 UTC, BX.8):** the range 3,202 ≤ b ≤ 7,021 is no longer open: certified, the certificates checked by
  a second program. Open now: the admissible bases 101 ≤ b ≤ 3,201 (1,860 bases, 11,597 classes).
- **Update (2026-12-24, BX.9, BX.10):** 101 ≤ b ≤ 3,201 verified by certificates checked with a second program; nothing of P6 is
  open from base 12 on.

## Z3.6 The tail law made effective for primes: witnesses to 613 and an explicit theorem from 3·10²³ (ours; written; refereed once with independent exact recomputation, repairs applied; not in Lean; problem P2) (2026-12-23 17:27, referee 17:35, repairs 17:36 UTC; `TL/EFFECTIVE.md`, `TL/e/`, `TL/REFEREE-TL.md`, `TL/e-ref/`)

- **A tail-nice residue is NOT a nice number:** it is an r mod b^((b−1)/2) whose square and cube end in b − 1 distinct digits; it
  says nothing about the leading digits, the length or the digit sum.
- **[V] Witnesses:** one tail-nice residue for every prime 5 ≤ b ≤ 613 (110 witnesses, each checked by two independent programs).
  The search cost (ln(nodes) ≈ 1.04·√b − 4.3) is a fit by eye; that the search ends near b ≈ 700 to 800 is a judgement.
- **Theorem** (the referee's statement as it stands): for every prime b ≥ e⁵⁴ (≈ 2.83·10²³; in particular every prime
  b ≥ 3·10²³) and every 1 ≤ k ≤ (b − 1)/2, |T_k(b)/(b^k·(b)₂ₖ/b^(2k)) − 1| ≤ 10⁻⁶; hence T_((b−1)/2)(b) ≥ (1 − 10⁻⁶)·b!/b^((b−1)/2)
  > 0 and a tail-nice residue exists for every such b. Written proof, refereed once, not in Lean.
- **Architecture:** the outside paper's Section 3 (sign trick, block step, centring, equidistribution of the offset), credited to
  the paper, with every constant explicit; the paper itself has no explicit threshold. The centring is exact for primes (the
  referee's proof). The finite part (depths 17 to 1500) is bounded by the referee's exact-integer computation: ≤ 1.366357·10⁻⁷
  (a factor 3.6 below its allowance); the tail beyond depth 1500 ≤ 2.18·10⁻¹⁸.
- **OPEN:** the primes 613 < b < 3·10²³. The method's limit near ln b ≈ 52 is a judgement: ln b > 52.07 by the author's `asym.py`,
  > 52.05 by the referee's float diagnostic.
- **Not checked by the referee:** the search program and the cost table, `energy_check.py`, the numbers for other kernels, the
  paper's Section 3 beyond reading it for faithfulness.

## C1.4 Conjecture 1 from the conditional existence theorem: the unused alphabet's bias proved, one estimate left (ours; written; refereed once with independent recounts, repairs applied; not in Lean; problem P15) (2026-12-23 17:10, referee 17:24, repairs 17:25 UTC; `EX/P15-EXTERIOR.md`, `EX/p15/`, `EX/REFEREE-P15.md`, `EX/p15-ref/`)

- **Theorem P15** (conditional, as the repaired report and the referee state it): let b → ∞ through ℬ = {2^k : k ≥ 3, 4 ∤ k}.
  Assume H1 with any fixed K > 1 + 2.2 ln 2, H2, H3⁺ = H3 + the outside paper's §4 (1)–(2) + §10 (1), (1t), as written, and the
  open estimate EXT′ (an aggregated upper bound for the level-one exteriors with one or two repeated labels and their
  atypical-alphabet part) with C₁·64/125 + C₂·256/625 < 96/25. Then Q₁(b) ≤ (b/2)(b/2 − 1)·Q₀(b) for all sufficiently large b ∈ ℬ,
  the inequality of conjecture 1; the threshold is ineffective.
- **New against C1.3:** H4 is PROVED from the paper's §4 (1)–(2) and §8 (1) (C1.3's judgement that the paper gives too little
  there is withdrawn); Q₀ = (1 + o(1))·M₀; the distinct-exterior level-one roots number at most (4/25 + o(1))·M₁; EXT-b is proved
  from §10 (1), (1t); EXT-a and EXT-c are replaced by the one-sided aggregated EXT′. EXT′ follows from EXT-a⁺ (the paper's §4
  (1)–(2) for exteriors with r ≤ 2 prescribed doubled labels, as repaired: e^(o(b)) for lists up to b/20 + 2, a constant C_X for
  |W| ≤ 2); with the repaired constant e^(o(b)) the case of no doubled label is proved.
- **Reading depth:** the added statements were each re-derived once by a line-by-line reader of this program (§4 by H8 with the
  estimates it calls by H27; §10 (1), (1t) by H10 with its repair); a written outside proof, not machine-checked.
- **Recounts:** the referee's own program at b = 8 to 28 and 32: every count equal (|A_32| = 150,656,514; Q₀ = Q₁ = 0 at b = 32;
  Q₁ = 1, Q₀ = 0 at b = 8); the sign identity on 100,750 cases. Only b = 32 of the table lies in ℬ (20–30 are not prime powers); the
  measured constants 0.63–0.91 at the even bases 20–32 are no evidence for the family.
- **Not checked by the referee:** whether the outside Lean development contains §4 (2); the paper's §§2–3 and the pattern versions
  of §§2–4; §10 (1), (1t) themselves (H10 relied on); C1.3's Theorems B and C beyond the places changed; whether Proposition K's
  K > 2.3322 serves the upper bounds; H1.
- **Conditional on H1 (open), and EXT′ is open:** conjecture 1 stays OPEN; no status change. [Superseded 2026-12-23: EXT′ is proved under the paper's statements, see the update.]
- **Update (2026-12-23 18:00 UTC, C1.5):** EXT′ is no longer open under the paper's statements: it follows, with C₁ = C₂ = 1, from
  statements of the outside paper used within their stated scope (Theorem E of C1.5); conjecture 1 on its family then rests on
  H1, which is open. Conjecture 1 stays OPEN.

## TB.4 Conjecture T on the digit tree: proved at levels 1, 2 and 4 for the bases 2q and 2q² (ours; written; refereed once with independent recounts, repairs applied; not in Lean) (2026-12-23 16:35, referee 17:11, repairs 17:11 UTC; `W2/P1-CONJECTURE-T.md`, `W2/p1t/` with `m4out/`, `W2/REFEREE-P1T.md`, `W2/p1t-ref/`)

- **Conjecture T** (TB.3): T_{i+1}(b) ≤ (b − 2i)·T_i(b) for every b ≥ 3 and every i ≥ 1 with 2i < b; it gives
  T_k(b) ≤ T_1(b)·∏_{1≤i<k}(b − 2i).
- **Proved** for b = 2q and b = 2q², q ≥ 5 prime, at the levels i = 1, 2 and 4 (Theorems A, A′, B), hence
  T₃(b) ≤ T₁(b)(b − 2)(b − 4) there (T₁(2q) = 2q − 4, T₁(2q²) = 2q² − 2q − 2, below P1's first factor b − 2). Level 1 for
  b = 2q² (Theorem A′): by the written proof for q ≥ 29; for 5 ≤ q ≤ 23 by the same proof with the referee's exact count of N
  (N = 8, 19, 52, 71, 127, 165, 245, each ≥ q); the seven bases b = 50, 98, 242, 338, 578, 722, 1058 are also verified by the
  earlier exact counts of T_1, T_2.
- **The method:** a translation that keeps every letter of a node and flips a parity class of its new digits; what averages
  to exactly 2i is a lower bound on the loss (2|S| or 2|K|), not the loss itself.
- **Theorem C** (one direction only): at every level i, Conjecture T at level i follows from one inequality on a residual set
  R_i of nodes ("R_i good"); level i can hold with R_i not good. **Proposition D** (proved): on R_i the parities of the new
  square and cube digits are fixed by the letters; that any proof must compare nodes with different letters is a judgement.
- **Level 3 for b = 2q, the open sufficient statement (the referee's wording):** for every prime q ≥ 5, with R_3(2q) the set of
  even residues r mod (2q)³ whose six low digits are pairwise distinct, Σ_(r∈R_3) ch(r) ≤ (2q − 6)·|R_3|, ch(r) the number of
  t mod 2q such that the eight low digits of (r + t(2q)³)², (r + t(2q)³)³ are pairwise distinct. With the unit-node lemma it
  implies T_4(2q) ≤ (2q − 6)T_3(2q); verified for 5 ≤ q ≤ 61; sufficient, not necessary.
- **Verified:** Conjecture T at i ≤ 3 for every b ≤ 200 and at i ≤ 2 for every b ≤ 600 (the author's counts and the referee's
  own programs: identical for all 598 bases).
- **NOT proved:** any level for any other composite base that is not a prime power (the nodes whose coefficients 2r₀, 3r₀² share
  an odd prime with b are an obstruction to this method only); level 3 and levels ≥ 5 for 2q and 2q². Conjecture T stays open
  in general.
- **Checked by:** one referee with his own programs (all T_k for 598 bases, class tallies at 18 bases, the translation claims on
  every node at seven bases); five wording repairs applied. Not checked by him: the step from nice numbers to the tree, family
  goodness for q ≥ 43, the report's programs as code.

## MB.2 The moment barrier: exact values at degrees 4 and 5, and a better constant at the full degree (ours; written; refereed once with independent exact recomputation, repairs applied; not in Lean; problem P12) (2026-12-23 15:50–16:39, referee 16:49, repairs 16:50 UTC; `W2/P12-MOMENT.md`, `W2/p12/`, `W2/REFEREE-P12.md`, `W2/p12-ref/`)

- **The quantity:** M(b, D) is the largest mass on the pandigital profile of a law on count profiles that matches the uniform
  model on every label-symmetric statistic of degree < D (MB.1). A larger M is a stronger barrier: such statistics rule out less.
- **Theorem A** (proved, exact LP checked): M(b, 4) = (b² − b + 2)/(2b²) for b ≡ 0, 2 (mod 3), b ≥ 6, and (b − 1)/(2b) for
  b ≡ 1 (mod 3), b ≥ 4; M(3, 4) = 2/9, M(5, 4) = 2/5. So M(b, 4) ≥ 3/8 for every b ≥ 4 and → 1/2: this answers the question
  of P12 whether M(b, 4) stays above a constant.
- **Theorem C:** for every b ≥ 2 and D ≥ 5, M(b, D) ≤ (2b² − b + 2)/(b²(b + 2)) (b even) or 2(b − 1)/(b(b + 1)) (b odd), with
  equality at D = 5 for b = 10, 12, 14 and every b ≥ 16 (proof from b = 30, exact LP below; the three bases 27 to 29 by the
  referee's and the author's exact LPs); strictly smaller at b = 5–9, 11, 13, 15.
- **Theorem B** (proved): −ln M(b, D) ≤ 0.74722·b + 2 ln b + 2.89 for b ≥ 8 and D ≤ D* = 2⌊(b − 1)/5⌋: MB.1's constant 0.85
  becomes 0.747. The record already had about 0.744 for these nodes as a measured value (`MB/PROOF.md` §5), so the theorem
  proves a number known numerically; same certificate as MB.1, sharp bookkeeping, not a new method.
- **Independent recomputation:** the referee's own exact simplex in another basis gives M(b, 4) for 2 ≤ b ≤ 30, M(b, 5) for
  5 ≤ b ≤ 30, and M(16, 6), M(20, 6), M(17, 7), M(21, 8), M(30, 7): all equal to the report's.
- **Open:** the true exponent at D*: between 0.312 and 0.747 by proof; float LPs give ln M/b = −0.190 and −0.224 (0.19 to 0.22)
  at b = 30, 40 (not certificates; exact family certificates give ≥ −0.258 and −0.288 there); the author's extrapolation to about
  0.33 is a judgement, not evidence of the constant. Also open: the problem with the real constraints (leading digits, digit
  sum, two words, block laws).
- **Not checked by the referee:** one program (`repmp.py`, outputs read, not rerun), the float-evaluated 0.3124, MB's inputs
  beyond reading, M(30, 10).

## BX.6 No further congruence (problem P6): exact verification to base 100 and the digit-sum part for every base (ours; written and computed; refereed once with independent recomputation, repairs applied) (2026-12-23 16:10, referee 16:18–16:25, repairs 16:26 UTC; `W2/P6-CONGRUENCE.md`, `W2/p6/`, `W2/REFEREE-P6.md`, `W2/p6-ref/`)

- **The exact statement P6(b, C)** on a root class C = {n ∈ I_b : n ≡ r (mod b − 1)}, r²(r + 1) ≡ b(b − 1)/2: for every integer
  weighting w of the labels and every M ≥ 1, if Σ over the digits of n², n³ of w(d) is constant mod M on C, then
  w(d) ≡ α + β·d (mod M) with (b − 1)β ≡ 0 (mod M). The record had not defined "class"; the referee: the reading is faithful and
  stronger than the item's wording (root classes imply A_b).
- **Reduction (Lemmas 1–3, proved):** P6(b, C) ⇔ Λ_C = Λ_triv, Λ_C the lattice of histogram differences of members of C,
  Λ_triv = {v : Σv = 0, Σ d·v_d ≡ 0 (mod b − 1)}; a list of members whose difference matrix has Smith form
  diag(1, …, 1, b − 1) certifies one class.
- **Verified** for every admissible 12 ≤ b ≤ 100 and every root class (54 bases, 191 classes); recomputed by the referee with his
  own code (191 of 191; 158 of 158 stored certificates at 33–100 re-checked). Also on all finer classes mod (b − 1)·b (673
  classes, b = 17–32) and mod (b − 1)·b² (15,504 classes, b = 22–32), and for the split histogram (29 classes, b = 14–32).
  **Fails** on root classes for every admissible b < 12 with A_b ≠ ∅ (b = 2 included), because the classes have too few members.
- **Theorem D** (proved + verified): for every admissible b ≥ 12 and every root class, the digit sum carries no congruence
  beyond mod b − 1: Λ_C + Λ_0 = Λ_triv (Λ_0 = {v : Σv = 0, Σ d·v_d = 0}), hence P6 ⇔ Λ_0 ⊆ Λ_C. By an explicit four-root
  construction for b ≥ 2082, 2083, 2084, 2085 when b ≡ 2, 3, 4, 0 (mod 5), and by computation for 12 ≤ b ≤ 2200 (the author's
  1,314 bases and 7,658 classes; the referee's independent sample of 479 classes at 77 bases).
- **Open: the balanced part Λ_0 ⊆ Λ_C for every large base,** as the referee's two well-posed sub-statements (quoted from the
  repaired report): **TC′.** For every B ≥ B₀, the template vectors of polynomials with coefficients in {0, 1, 2}, degree
  ≤ B/600, all square and cube coefficients ≤ B, together with Λ_0 ∩ Z^[0,8], span Λ_0 ∩ Z^[0,B]. **S8.** For every admissible
  b ≥ b₁ and every root class C, Λ_0 ∩ Z^[0,8] ⊆ Λ_C. The referee proved that TC′ and S8 imply P6(b, C) for every root class of
  every admissible b ≥ max(b₀, b₁, 7,961).
- **Obstructions (§5):** [P] Proposition O1: separated carry-free roots never show a prime label ≥ 5, so carries are needed;
  [P] O3: 0/1 templates never produce a label ≡ 2 (mod 3); [P for the symmetry, V for the rank] the two-scale digit family is
  permutation-symmetric and spans about half the rank (0.50–0.53 of b − 1 at every admissible b in 82–160); [V] templates with
  coefficients up to 2 cover labels 9–63, 9–81, 9–147 at degree 7, 8, 9; [J] middle labels need templates with about √b nonzero
  coefficients (the referee proved the piece: k nonzero coefficients give cube coefficients ≤ 8k²).
- **Not checked by the referee:** the author's own programs, the degree-9 template run, the ranks of §5.2, the full 7,658-class
  computation beyond his sample.

## C6B.4 Designed roots for even exponents: where the odd construction fails, and a verified substitute (ours; written; refereed once, repairs applied; not in Lean; problem P9) (2026-12-23 15:29–15:58, repairs 16:25 UTC; `W2/P9-EVEN.md`, `W2/p9/`, `W2/REFEREE-P9.md`, `W2/p9-ref/`)

- **k ≡ 0 (mod 4)** (proved): b ≡ 1 (mod 5), so I_b = ∅ and both statements are void (checked exactly at k = 4, 8, 12).
- **Theorem N, the mod-3 slope rule** (as repaired; for even k, 3 | p): (a)–(c) for every member of the block-reset form
  A = (1 − Xˢ) + pH + p²T: a non-drifting block forces 3 | m and the three block slopes congruent mod 3; with full reset the
  outer slopes differ by (m/3)(y₀ − y₂ + sm) mod p. Consequence of (b) alone: the slope triples of both C6B members, (−1, 0, 1)
  and (1, −4, 3), occur in no even-k member of the skeleton u = 1 − Xˢ with at least one non-drifting block (other skeletons not
  covered). (d) Under full reset, constant slopes, gcd(m/3, p) = 1 and |y₀ − y₂| < sm < p − |y₀ − y₂| (for three-lane members:
  |e₀ − e₂| < 3sm), the outer slopes differ, so they cannot both be ±1 (only for three-lane full-reset members; without the last
  hypothesis the referee built a member with slopes (1, −2, 1)). (e) An outer third with |λ| = ℓ ≥ 2, 3 ∤ ℓ, has lane density
  ≤ ½ + O(1/R + 1/s); RESTRICTED by the author's repair: the case R ≤ |λ| < 2R is excluded from the statement (not proved), as is
  J = 3 with both outer slopes multiples of 3 of size ≥ 6.
- **Lemma P** (prefix residues for even k, any γ ∈ 3ℤ; proved, checked on 85 members by the referee).
- **The substitute member** (slopes (−2, 1, 1), half-density outer third): digit formulas equal the true digits at every used
  position at k = 14, 18, 22 (the referee and the author) and k = 26 (the author only); exact D = 0.817466·b at k = 26, one run,
  not reproduced; k = 30 is a formula-set value (0.851427·b), never compared with true digits. All D values are for the
  T-rule of the repaired report (the code's rule, `bre.py`); the text and the code disagreed before the repair (C6A's rule gives
  a different n, D/b 0.300598, 0.267525, 0.263886 at k = 14, 18, 22).
- **For even k nothing positive is proved.** Judgements (labelled so): that the A1 route fails (model ceiling about 11/15 of b);
  that the substitute would reach 9b/10 − O(b^(3/4)) with a sweep over s (§5 lists the lemmas a proof needs).
- **Correction to the record:** the sentence on even k in `AGENDA/LINE-A-STEP1.md` (line 241) is wrong as written; a dated
  correction note was added there.
- **Checked by:** one referee (I_b = ∅, Theorem N (a)–(d), Lemma P proved; (e) corrected; the T-rule mismatch found); seven
  repairs applied. Not checked by him: k = 26, 30; the packing and sweep models; three of the author's scripts.

## EX.13 A numerical test of H1 at small bases against a structured adversary: a null result (ours; computation; the first version refereed once and withdrawn, then rerun under a rule fixed in advance; the rerun refereed in a second pass, see the update) (2026-12-23 16:24 UTC; `EX/Q-ADVERSARY.md`, `EX/q5/` with `DECISION-RULE-2.md`, `run2-29.out`, `run2-3753.out`; `EX/REFEREE-Q5.md`, `EX/q5-ref/`)

- **First version withdrawn:** it compared with b^(−|S|/2); the referee found a structured adversary that beat its table, the
  factor e(a·d/(b − 1)) at every free position (0.2961 against 0.1862 at |S| = 1 and 0.0834 against 0.0355 at |S| = 2,
  b = 29), because relation (R) (EX.6) moves a real frequency a/(b − 1) onto the flat digits.
- **The rerun** (rule `EX/q5/DECISION-RULE-2.md`, fixed at 16:05 UTC before any run): statistic E_F = best value found / Φ,
  Φ = ∏ F(e(c_i d²/b)) the product of H1's F over the flat positions. Best E_F: b = 29 (exhaustive over A_29): 0.950 (|S| = 1),
  0.911 (|S| = 2), 0.897 (|S| = 3); b = 37: 0.979 (|S| = 1), 0.924 (|S| = 2); b = 53: 0.973, 0.913 (6·10⁶-root samples). The full
  per-cell table (31 cells, with twist frequency, Φ, null gain and control) is in the report.
- **Verdict (the report's words):** a null result: the best value stays below Φ in every cell tested (margin ≥ 0.05 at b = 29,
  ≥ 0.02 at b = 37, 53). H1 makes no numerical claim at these bases, so this is a sanity check, not evidence of the size a
  proof would need.
- **The maximisers** are the relation-(R) twists with one common frequency a/(b − 1); for unequal units E_F falls to
  0.49–0.85, because (R) supplies one frequency to all flat digits while ∏ F lets each choose its own.
- **Control:** the flat block permuted within strata of its digit sum mod b − 1 (keeps (R)); at |S| = 1 it is almost the
  identity, so only the null gain is meaningful there.
- **Not run:** the "cube" and "ext" restrictions; |S| = 3 at b = 37, 53; adversary families other than the twists; |S| = 4
  at b = 29 is below the overfitting floor and excluded by the rule.
- **Checked by:** the first version by one referee (verdict withdrawn); the referee's adversary values were reproduced by
  the author (0.29606 → 0.29614 at |S| = 1, 0.08338 → 0.08375 at |S| = 2); the rerun itself was not re-checked by a referee. [Superseded 2026-12-23: see the update below.]
- **Update (2026-12-23 16:56 UTC; second referee pass, `EX/REFEREE-Q5-RERUN.md`, `EX/q5-ref/rerun/`; the report repaired):** the rule
  was fair and fixed before the runs (file times 16:05:35 against outputs at 16:15 and 16:24 UTC); Φ reproduced in all 28
  cells; the best values reproduced at b = 29 and on the referee's own sample at b = 37 (largest E_F 0.981); no cell reached
  the ceiling; four adversary families the author had not used (a common real frequency, separate frequencies on square and
  cube, characters mod b) added nothing; the statistic is generous: it could not show an excess of up to about 5 % at b = 29
  or 2 % at b = 37 over the twist, and the sharper comparison is also null. "Exactly the (R)-twists" is corrected to "the
  (R)-twists to within the null gain, checked per position in the cells named". Not checked: b = 53 (except Φ), the control,
  the |S| = 3 maximisation, |S| = 4.

## EX.12 The four-fold window lemma for squares on short windows, and a first two-sided case of the model lemma (ours; written; refereed once, repairs applied) (2026-12-23 16:03, repairs 16:23 UTC; `EX/Q-FOURFOLD.md`, `EX/q7/`, `EX/REFEREE-Q7.md`, `EX/q7-ref/`)

- **Theorem W** (proved; a restricted-range VARIANT of the open lemma quoted in EX.8, not a proof of it): for an odd prime b,
  every F : ℤ/b^w → ℂ with |F| ≤ 1 (no digit-product hypothesis) and arbitrary subintervals of n, the Fejér-weighted four-fold
  window average along squares is at most an explicit main term C·E_(b^κ)(F) (E_(b^κ)(F) = the largest ℓ² mass of F̂ on a cyclic
  interval of length b^κ) plus carries, tail, off-diagonal and near-diagonal terms, under (V) μ ≥ w + ρ + δ + j + 2 and k ≤ b^δ.
  Corollary W: if 5ρ + 4σ + 5κ + 2θ + 5 ≤ L and 4ρ + 5σ + 4κ + 3θ + 5 ≤ L (windows of about L/5), the left side of the open lemma
  is ≤ C_W·max_J Σ_(h∈J)|F̂(h)|² + poly(L log b)·b^(−θ), C_W = O(L³·b·log²b). The open lemma's own form (absolute C, c) follows
  only for ρ, σ, κ ≤ L/25 and b ≥ an absolute b₁ (c = 1/25 − o(1)).
- **Corollary Q** (proved; the first two-sided case in our record): for every K > 0, ε ∈ (0, 1/5) and every prime b ≥ b₀(K, ε),
  for n uniform on an interval J ⊂ [b^(L−1), b^L) with b^L/|J| ≤ 2b^(2/3) (e.g. I_b) or on a class mod b − 1 inside it (hence
  A_b), with flat factors e(c_i d_i(n²)²/b) on S and arbitrary functions of modulus ≤ 1 of the digit of n² at every position
  outside S (both sides free): |E| ≤ e^(−Kb) whenever S has at least (4K + o(1))·b/ln b positions in the strip
  [L + εL, L + L/5 − C_K·b/ln b). For the strip form b₀ is of order exp(320K/(1 − 5ε)); Lemma Q₂ follows when τ > 4/5 − ε.
- **The referee's judgement, in his words:** "a known method made explicit in the base; not new in substance" (the double van
  der Corput method of Mauduit–Rivat and Drmota–Mauduit–Rivat along squares); new in this program as a base-explicit
  statement, and Corollary Q is the first two-sided case here.
- **Tests:** of the steps only (worst ratio 0.97, no failure); Theorem W as a whole is vacuous at every computable size (its
  errors drop below 1 only from L = 44, 36, 33 at b = 3, 5, 7). Exact computation of the open lemma at b = 5, 7, 11 found no
  growth (author's runs, not rerun by the referee).
- **Not checked by the referee:** the author's numerics; Mauduit–Rivat 2009 and 2018; the base-2 paper's §7 line by line; the
  flat bound P4 beyond numerical retests.
- **Not reached:** S in [1.2L, 2L − εL) with both sides free. Cubes: the diagonal step uses the constant box defect, which cubes
  lack (a judgement that this is fatal; the report's §5).
- **Checked by:** one referee (Theorem W proved as stated; Corollary Q proved with two repairs); seven repairs applied.

## C6B.3 The ceiling 9/10 as a theorem on one slice of the two-breakpoint reset skeleton (ours; written; refereed once, repairs applied; not in Lean; problem P11) (2026-12-23 16:01, repairs 16:17 UTC; `W2/P11-CEILING.md`, `W2/p11/`, `W2/REFEREE-P11.md`, `W2/p11-ref/`)

- **The slice:** C6B's three-lane members: odd k, q = 3, γ = 6, j₀ = 1, t = 0 (no dropped blocks), minimal e₀ (no added steps,
  no opposite-sign steps), any block-slope parameter ℓ₀ and any phases a, c. It contains the A1 and A2 members (C6B.2, C6B.1).
- **Theorem 1** (proved): for odd k ≥ 21, j ∈ 𝒥₆(k), under conditions (C) and (H\*) 2m² + 8m + (2|ℓ₀ + 1| + 1)·s + 3 ≤ p/5,
  n ∈ I_b and D(n) ≤ 9b/10 + 30b/m + (145 + 72|ℓ₀ + 1| + 1.5|ℓ₀| + 1.5|ℓ₀ + 2|)·s + 3m² + 17.5m + 9
  ≤ 9b/10 + (59 + 14.4|ℓ₀ + 1| + 0.3|ℓ₀| + 0.3|ℓ₀ + 2|)·b/m + 3m² + 17.5m + 9.
- **Corollary 1:** (a) limsup D/b ≤ 9/10 on the slice when m → ∞, m²/b → 0 and ℓ₀/m → 0; (b) the A2 member satisfies
  D ≤ 9b/10 + 556·b^(2/3) + 47·b^(1/3) + 9, so with C6B.1 Theorem A2 is sharp: |D − 9b/10| ≤ 556·b^(2/3) + O(b^(1/3)). At k = 21, 23,
  25 the upper bound rests on computed conditions ([P + V]); the two-sided form at 21 ≤ k ≤ 29 also uses C6B.1's computed lower
  bound ([P + V]).
- **Proposition 2 (where the method stops):** (a) as stated, the hull–density bound for q-odd members with outer steps σ₀s, σ₂s
  of the same sign is 0.2 + 0.2σ₁ + 0.6/σ₁ (σ₁ = σ₀ + σ₂), above 0.9 as soon as σ₁ > 2; (b) at σ = (3/2, 3/2, 3), with adjacent
  arcs, a configuration with the same hulls, counts and local densities covers the whole circle, so, in the referee's words,
  every bound that is a function of these data alone (a "hull–density argument") gives ≥ 1 there. Its use beyond q = 3 leans
  on the record's lane calculus, which is checked by computation, not proved; whether real members with these data exist was
  not checked.
- **The computation cannot test 9/10 at the reachable k** (the referee): the stated bound is 1.2 to 1.8·b there (exact D/b
  0.52–0.80 at k = 21, 23; 0 formula mismatches against true digits); the ceiling rests on the written proof alone.
- **NOT proved:** the ceiling for the rest of the two-breakpoint family, and any cap below 1 for general short-lane reset
  geometries.
- **Checked by:** one referee with his own program (Theorem 1 and Corollary 1(a) lean only on proved, twice-checked lemmas);
  repairs R1–R6 applied.

## EX.11 The cubic Weyl sum with prime-power modulus at the top level: the uniform W(θ) is false past 1/3; no consequence for Lemma Q either way (ours; written; refereed once, repairs applied) (2026-12-23 16:03, repairs 16:15 UTC; `EX/Q-WEYL.md`, `EX/q9/` (scripts and outputs only), `EX/REFEREE-Q9.md`, `EX/q9-ref/`)

- **Literature (the report's §1–2, read at the depths stated there):** at modulus q ≈ N² nothing beats Weyl's exponent 1/4 for
  cubic sums (Heath-Brown 2009: Weyl's 3/4 "has never been improved on"; his q-van der Corput needs N ≤ q ≤ N^(3/2) and coprime
  factors; Kerr 2021 only for q ≥ N^(2+c)); several sources only as quoted or recalled; "uniform in q" is the author's gloss.
- **Theorem B** (proved; classical in shape): |Σ_(n∈P) e(an³/q)| ≤ 3p·Y/(q₀q^(1/3)) + 2 + 6.2·p^(1/2)q^(1/2)(1 + ln q) for q = p^σ, so
  |E_P| ≤ b^(O(1))·(q^(−1/3) + q^(1/2)(1 + ln q)/X); in level units θ_B(x) = min((1 + x)/3, (1 − x)/2), above 1/4 exactly for
  x < 1/2, worthless at x → 1.
- **Theorem C** (proved): if p ≥ 5 and 3 | σ, the sum equals N_(σ/3) (the count of n ≡ 0 mod p^(σ/3)) up to
  2.2·p^(1/2)q^(1/2)(1 + ln q): the main term q^(−1/3) is attained.
- **Corollary C′** (proved): W(θ) AS WRITTEN in `EX/Q-CUBES.md` §6 (uniform over every class mod b − 1 of I_b and every level
  b^L < q_h ≤ b^(2L)), and its A_b form, are FALSE for every θ > 1/3 (prime powers p^r, p ≥ 5, b mod 5 ≠ 1). Untouched: the
  level-weighted form that the implication to Lemma Q needs, W(θ) restricted to levels x ≥ θ + 1/4 − η, and W′. So there is
  no consequence for the lemma either way.
- **Proposition D** (proved, with the referee's sharpening: a level m occurs only if m − 1 ∈ S): the level-weighted form of
  C1's error. **Corollary D′** (the referee's, proved by him and written into the report with credit; one reader): with the
  known exponents no positional corollary goes beyond C1's |S| < L/2, whatever the shape of S; the binding level is
  x* = (max S + 1)/L (the first version's "the top level always binds" was wrong as worded).
- **The sharpest open statement W′:** for fixed s ∈ (1/2, 0.98], a saving θ > min(x, s) − s/2 + η at every level
  x ∈ [1/4 + s/2 − η, 1]; at x = 1 it is the classical open problem of beating Weyl for cubic sums with q ≈ N², here for
  prime-power q.
- **Route S** (a judgement): even the stripped sums need θ(x) > (x − λ/2)/2 up to x = 1 − λ/2; Theorem B does not help there.
- **Not checked by the referee:** the author's two programs (not re-run; his own `check.py` replaces them); three literature
  sources (Milićević and Blomer–Milićević, the Vinogradov mean-value sources, Postnikov/Gallagher/Iwaniec and Vaughan);
  whether (2e) is proved at λ = 1/3.

## EX.10 Lowering the degree for cubes (route 3 of EX.5): the route stops, and why (ours; written; refereed once, repairs applied) (2026-12-23 15:19–15:47, repairs 15:52 UTC; `EX/Q-DEGREE-LOWERING.md`, `EX/q6/`, `EX/REFEREE-Q6.md`, `EX/q6-ref/`)

- **What route 3 was** (EX.5, ranked third): control the cube's "twisted box" (the four window values after two van der Corput
  steps, whose defect 6rs′n varies with n) by its nonlinearity, in the manner of degree-lowering arguments.
- **No lemma toward Lemma Q was proved; the route stops** at the step after the two van der Corput steps (the report's §7, the
  referee's paragraph): the twisted box is exactly a box norm on the linear boxes n₀ + r + s·b^µ, |E T| ≤ (E_(n₀)‖F_(n₀)‖_□⁴)^(1/4)
  + edge, and what remains is a box-local Lemma Q against arbitrary rank-one twists χ(r)ψ(s).
- **The box-norm reformulation, one direction only** (proved): the remaining box statement implies Lemma Q's estimate on those
  boxes; the converse is not shown.
- **Lemma 4** (proved, with the repaired bound): on cube positions [µ, 2µ) each row of the box is a digit word along the exact
  progression ⌊m₁³/b^µ⌋ + 3m₁²t, m₁ = (n₀ + r) mod b^µ (route 2's two-slope relation); the proportion of n₀ with a collision is
  ≤ 3b^(−(µ−3v)) (the first version's bound was wrong for v ≥ 1; the referee's counterexample).
- **Lemma 5** (proved with a repair; realised at b = 5 by the referee): the first lemma proposed for route 3 in
  `EX/Q-LITERATURE.md` §6 (a bound by min ‖ĝ_i‖_∞) is FALSE whenever the window is longer than n.
- **Judgements:** that nothing is left for degree lowering; Weyl sums along the curve m₁ ↦ (⌊m₁³/b^µ⌋, 3m₁²) were not ruled out.
- **Computation:** exact box averages at b = 5, 7, 13 find no flat digit-product counterexample (tiny parameters); a structured
  excess over the noise model is real, about 28 control standard deviations at one flat position, b = 5 (the referee's
  measurement), and decays with added flat positions; its cause was NOT tested.
- **Checked by:** one referee (identities and Lemma 3 proved; Lemma 4's bound repaired; Lemma 5 proved with a repair; seven
  over-reaching statements narrowed); all repairs applied.

## Z3.5 Coverage on the conjecture-3 family (problem P14): the literal threshold follows from the companion's own constants; the intent needs an open end comparison (ours; written; refereed once, repairs applied; conditional on the outside paper and companion as read) (2026-12-23 15:27, referee 15:37, repairs 15:43 UTC; `W2/P14-COVERAGE.md`, `W2/p14/`, `W2/REFEREE-P14.md`, `W2/p14-ref/`)

- **P14 as literally posed** (θ > 0.9492) already follows from the companion with its own constants: its construction gives
  every θ < 0.9492133 (the 0.9492 came from a coarse grid; the referee's value, confirmed).
- **T1** (proved with repair R1; conditional on the paper and companion as read; proof restricted to 0.3 ≤ λ < 1/3): for all
  sufficiently large admissible prime powers, every θ < 0.9492494874 at e^(−0.85b) and every θ < 0.9509494078 at e^(−0.867b)
  (50 digits, both readers). A gain of at most about 4·10⁻⁵: it meets the letter of the problem and not its intent, which is
  to approach the model optimum 0.9687.
- **Where the mean-value route stops (N1–N4):** the fourth moment (box norm) is forced for the end comparison (N1);
  Appendix A's diagonal B⁶/N is a true lower bound for the mean square it estimates (N2); so arguments that use only the ℓ²
  norm of the four-corner coefficients cannot pass L/6 (N3); the end comparison is false past L/2, near-trivially, because the
  ends overlap (N4).
- **The occupancy route (P1, Lemma M):** the projection step survives any non-product test confined to a block when a long
  block of Fourier-flat masks remains (P1, proved), which refutes the per-mask loss clause of the old kill criterion; the route
  needs the sparse comparison with a non-product interior test, SC(J); the outside paper's own proof of its cost bound cannot
  give it with uncentred memberships (Lemma M, a statement about that method); with centred memberships it is open.
- **T2** (proved with repair R8, conditional on EC(λ̄), the end comparison for windows of total length λ̄L, λ̄ ∈ (1/3, 1)):
  coverage with injective ends to 0.9520910 at λ̄ = 0.4, 0.9550801 at 0.5, saturating at 0.9555150 from λ̄ = 0.5418693.
- **T3 withdrawn as a theorem:** under SC(J), or EC for every λ̄ < 1, general-ends constructions should reach the model
  optimum 0.968702 (0.974755 at rate 0.867); a judgement, with five missing pieces listed in the report.
- **Checked by:** one referee (T1 with a repair; N1–N4, P1, Lemma M proved, wordings narrowed; T2 with a repair; T3 a gap);
  all repairs applied by the author.

## EX.9 The five estimates that the readings of §8 and §10 called without re-deriving: each correct as written (hypothesis H3; one reader per item, by re-derivation) (2026-12-23 15:39 UTC; `EX/H3-CALLED.md`, `EX/h27/`)

| item | place in the outside paper | verdict | worst ratio in the small-base sanity test |
|---|---|---|---|
| §2's real mixing estimate and its use in the transfer | lines 77–125 | correct as written | 1.046 (mean against √(l/N)) |
| §3's offset energy bound | lines 140–158, reused at line 238 | correct as written | 0.406 (energy against the intermediate bound) |
| §7's smoothing cost O(E^(−2)) | line 464, with §7.4 | correct as written for E = e^(Db), D fixed | 0.667 (probability against the majorant) |
| §4.2's use of §2 beyond its stated range | line 248 | correct; repair R4 writes the extended statement out | no test (not reachable at small b) |
| §6's equidistribution step | line 386 | correct as written | 1.0000 (complete sums; the bound is attained) |

- **Item 4:** the depth restriction in §2 serves only the conversion to integers; the continuous transfer needs only a free
  fraction ≥ ε, and §4 does its own conversion. R4 is an expository repair. H3 need not be narrowed.
- **The small-base tests** are sanity checks only; they cannot reach the asymptotic regime.
- **Standing of H3 after this reading** (the report's closing paragraph): H3 consists of four statements of the outside paper,
  §8 (1), §8 (3a), §10 (2e) and §10 (3e). For prime powers they rest on a written proof, not checked in Lean (the authors'
  Lean development covers 2^k only). Each statement, and each estimate from §§2–7 on which they depend, has now had one
  line-by-line reading here (parts of §§2–7 two or three). No error or gap was found; the repairs are of exposition only.
  No reader has looked at §§9 or 11–16, or at §17 beyond the quoted statement. H3 is a carefully read written proof, not a
  verified one.

## TB.3 The tree bound for every base: the first factor exactly, and an explicit constant (ours; written; refereed once, repairs applied; not in Lean) (2026-12-23 15:00–15:23, referee 15:35, repairs 15:37 UTC; `W2/P1-COMPOSITE.md`, `W2/p1c/`, `W2/REFEREE-P1C.md`, `W2/p1c-ref/`)

- **Proposition 2 (proved):** for every base b ≥ 2, T_1(b) = b − ∏_{p^a∥b}(p^⌊a/2⌋ + 1); b − 2 exactly for primes,
  b − p^⌊a/2⌋ − 1 for prime powers (TB.1, TB.2), smaller for every other base. Equal to direct counts for every 3 ≤ b ≤ 1450
  (the referee).
- **Theorem 5 (proved):** T_k ≤ U_k, an explicit finite valuation sum, for every b ≥ 3 and 2 ≤ k ≤ ⌊b/2⌋; U_k ≥ T_k in exact
  arithmetic at all 94 pairs the referee counted and at every pair the author counted; U_2 ≥ T_2 for every b ≤ 1450.
- **Corollary 6:** T_k ≤ 2.55·T_1(b)·∏_{1≤i<k}(b − 2i) for every b ≥ 7 and 2 ≤ k ≤ L; the factor 1.871 and the exponent
  −cb + 1.25 from b = 400; the number of nice numbers is at most b^L·e^(−cb + 1.55) for every b ≥ 7 (c = 0.0467523…). The range
  7 ≤ b ≤ 400 rests on an exact rational computation (maximum 8738303833/3439820800 = 2.5403… at b = 42, k = 9); the rest is
  proved.
- **The exact obstacle (§4, proved, with the referee's corrected residues):** at every composite base that is not a prime
  power some depth-1 survivors have both coefficients 2r₀ and 3r₀² non-invertible mod b and can keep all b children (b = 12,
  r₀ = 3; b = 15, r₀ = 5; b = 20, r₀ = 15); the class-wise inequality fails (35 classes at i = 1 among composite b ≤ 63; at
  i = 2 for (b, g) = (42, 7), (78, 13), (114, 19), (150, 25)), also for the valuation classes. That no class-by-class proof
  can give the exact product is a judgement.
- **Conjecture T (verified, not proved):** T_{i+1}(b) ≤ (b − 2i)·T_i(b) for every b ≥ 3 and i ≥ 1. No counterexample at i = 1
  for b ≤ 1450, at i = 2 for b ≤ 200, and deeper at the bases of the report's table; the ratio at i = 1 tends to 1 (0.99817
  at b = 1450).
- **Checked by:** one referee, with his own programs (all items proved or verified; four repairs, applied). Not checked by
  him: the deeper rows of the table; the step from nice numbers to the tree (read only).

## EX.8 The model problem, the quadratic lemma for squares: both one-sided halves proved (ours; written; refereed once, repairs applied) (2026-12-23 15:12, referee 15:28, repairs 15:34 UTC; `EX/Q-SQUARES.md`, `EX/q3/`, `EX/REFEREE-Q3.md`, `EX/q3-ref/`)

- **Theorem A (free factors above) and A′:** arbitrary bounded factors at every position ≥ p of n² (optionally also below a
  level k₀), S anywhere in [p, 2L), p = L + O(b/log b); for n over a progression in any subinterval J of [b^(L−1), b^L),
  |E| ≤ (b^L/|J|)(4b(√b + 1)γ^|S| + 4b^(p+1−2L)) + 2q₀b^(L−p) + 6q₀/|J|, γ a bound on the means of the flat factors.
- **Theorem B (free factors below), B1, B2:** arbitrary factors at every position < P and factor 1 above, S ⊂ [⌈P/2⌉, P),
  useful for P < 4L/3; the sparse form B2 reaches S anywhere below (2 − ε)L when the factors are free only on a lower range.
- **Corollary I** carries both to I_b and A_b with b^L/|I_b| ≤ 2b^(2/3) (from b = 8: the author's constant, not re-checked by
  the referee, whose report had b ≥ 64).
- **Size:** e^(−Kb) once |S| ≥ (2K + o(1))·b/ln b, but only for large bases: ln b ≥ 10K + o(1) on route A (about 10¹¹ for
  K = 2.53), ln b ≥ 20K/(1 − 3x) on route B1 when S reaches up to (1 + x)L.
- **Not proved:** the two-sided lemma (free factors on both sides), and anything about cubes.
- **An open statement (route 1's first lemma, restated after the referee found the diagonal terms missing):** for absolute
  C, c > 0 and ω(b) → ∞, every prime b ≥ 3, b/6 ≤ L ≤ b/4, ρ, σ, κ ≥ 1 with σ ≤ L − 1 and L − ρ − κ ≥ ω(b)·b/ln b, and every
  unimodular digit product F on ℤ/b^w (w = λ − μ, μ = L − σ, λ = L + ρ + 1 + κ), the Fejér-weighted four-fold window average
  over 1 ≤ r < b^ρ, 1 ≤ |s| < b^σ (the slices r = 0, s = 0 excluded) is at most b^C·max over cyclic intervals J of length b^κ of
  Σ_(h∈J)|F̂(h)|² + b^(−cL). Whether it holds is being tested; no outcome is recorded here. That it would give the two-sided
  lemma is a judgement.
- **Computation:** an exact adversarial search at b = 7, 11, 13 (27 squares configurations, 27 noise runs) finds no
  resonance (largest squares/noise ratio 1.07); the referee reproduced the b = 7 table to six digits with an independent
  optimiser; b = 11, 13 and the |S| = 3 rows were not re-checked.
- **Checked by:** one referee (Theorems A, B and corollaries proved; the A_b coverage repaired; the open lemma's statement
  repaired; three judgements relabelled); all repairs applied.
- **Pointer (2026-12-23):** the open lemma quoted here is proved on a restricted range (windows of about L/5; EX.12, Theorem W); the full range stays open.

## EX.7 Routes to existence that avoid or weaken H1 (ours; written; refereed once; four claims withdrawn or corrected, repairs applied) (2026-12-23 15:14, referee 15:24, repairs 15:29 UTC; `EX/Q-ROUTES.md`, `EX/q4/`, `EX/REFEREE-Q4.md`, `EX/q4-ref/`)

- **The chain that stands** (the report's §0; H2, H3 as quoted in `EX/CONDITIONAL.md`): (1) H1 with K > 2.3322 and the
  outside paper's §17 (3)–(6) imply pointwise T (Proposition T2); (2) pointwise T implies integrated T; (3) integrated T + H2
  + H3 imply nice numbers at the model rate (Proposition T1); (4) H1 (K > 2.3322) + H2 + H3 imply the same (Proposition K);
  (5) pointwise T implies Q_full (Proposition T3); (6) H1 with K > 2.055 implies Q_full (T3′); (7) Lemma Q_D with K > 2.055
  implies Q_full (T3″); (8) "Lemma Q ⇒ Q_full" withdrawn; (9) Q_full implies nothing shown; (10) S(ε), ε > m/(2L) + η, + H2
  + H3 imply existence without H1 (Proposition S); (11) the L² form R5 implies integrated T; (12) pointwise T with
  κ > 0.3716 implies R5; (13) (E): no implication proved.
- **Route T:** a bound on the comparison error of the full middle product, which depends only on the middle histogram (the
  characteristic function), at relative precision e^(−κL), κ > κ_T = 0.08958, for typical D; implied by H1, converse not
  proved, not claimed weakest.
- **Proposition K** (found by the referee, proof written by the author, constants recomputed by both): counting the sets D
  by C(b, L) instead of 2^b lowers the threshold of the conditional theorem EX.3 from K > 2.525 to K > 1 + H(1/5) + 1.2·ln 2
  = 2.3322.
- **Proposition S:** an H1-free route on a named exponent hypothesis S(ε) (a single-character comparison for the core
  integer with saving N^(−ε)); the ingredients available give no more than e^(−100b) per character.
- **Q_full and Lemma Q_D:** Q_full = one unit c, the mask 1_D at every middle position, relative saving e^(−(1+δ′)L). Lemma
  Q_D = Lemma Q with the factor 1_E(d)·e(c_i d²/b) allowed at each i ∈ S; it implies Q_full. Whether Lemma Q implies Lemma
  Q_D is open. Q_full is not shown sufficient for anything.
- **Withdrawn or corrected after the referee:** "Lemma Q ⇒ Q_full" (the mask cannot be expanded away); "(E) proved to
  suffice" (a sketch, no proof); the first version of R5 (threshold, collision mass, the "only if"); "exactly 2L − 2r"
  output positions fixed (a weaker window statement is proved: positions outside both windows number 2L − 2r − 2, up to
  carries).
- **Judgements** (labelled so): the ranking of the routes; Q_full as the first lemma; that the methods examined do not give
  Q_full.
- **Checked by:** one referee (Lemma 1, T1, T2, T3, Proposition S, Lemmas 2 to 4 hold; 14 labels changed); the author
  disputed none and applied all.

## EX.6 The pure quadratic lemma for cubes below half the band: proved, in astronomically large bases (ours; written; refereed once, repairs applied) (2026-12-23 15:10, referee 15:23, repairs 15:27 UTC; `EX/Q-CUBES.md`, `EX/q2/`, `EX/REFEREE-Q2.md`, `EX/q2-ref/`)

- **Theorem A (band equidistribution with a weight budget):** for every prime power b ≥ 8 with b mod 5 ≠ 1 and n uniform on
  A_b (or any class mod b − 1 of I_b): with arbitrary factors at the low and top positions, Fourier-weighted factors on a
  cube band and a square band and trivial factors elsewhere, the average equals the product of the band means times the
  low-top average, up to b^(−ΔL/4 + εL/2 + o(L))·∏_band W(φ_j) + 12b^(4−ρL), Δ ≤ 1 − κ − 2ρ an explicit Weyl exponent.
- **Corollary C1 (pure Lemma Q for cubes):** for fixed ε ∈ (0, 1/8], K > 0 and b ≥ b₀(ε, K): for every S ⊆ [0, L) with
  2(Kb + 1)/ln(b/2) ≤ |S| ≤ (1/2 − 2ε)L and all unit multipliers c_i, |E_(A_b) ∏_(i∈S) e(c_i d_(L+i)(n³)²/b)| ≤ e^(−Kb).
- **Corollary C2:** arbitrary factors at the low and top positions, trivial gaps, and h heavy band factors with
  h < (Δ/2 − ε)L (for example (0.25 − ε)L at κ = ρ = 0.05, Δ = 0.5; up to ((1 − κ − 2ρ)/2 − ε)L in general).
  **Corollary C3** (as repaired): a single flat position p with |E ψ(z_p)·∏_(j≠p) φ_j| ≤ |mean ψ|·|E Π_LT| + 12b^(4−ρL) +
  b^(−εL/3) against every product whose band weight outside p is at most b^((Δ/4 − ε)L).
- **Size:** b₀ from the written chain is about 10^150 for K = 3, |S| ≤ L/4, and about 10^76 for K = 1 (the referee's
  computation). The result is for astronomically large bases; the displayed bound is vacuous (> 1) at every base where A_b
  can be enumerated. The referee therefore tested the inequalities inside the proof: steps 3–4 exactly for
  b ∈ {4, 7, 8, 9, 13} (16,128 to 524,880 frequencies per case, 0 violations), and 7,360 cases of Lemmas 3 and 4 against exact
  sums (max ratio .398 and .390); none refuted.
- **Relation (R):** on A_b the product of e(a·d/(b − 1)) over all digits of n² and n³ is (−1)^(ab), checked on A_b for
  b ∈ {8, 9, 12, 13, 17, 24, 25}. Consequence: relative single-digit decoupling is false on A_b even for a flat factor
  (discrepancy ≥ b^(−1/2)/2; measured .2001–.2021 at b = 25). This does not contradict H1 (H1 predicts both averages small).
- **Correction to EX.5 (scoped):** an ℓ¹ method does prove the pure case below half the band; what stands of EX.5's claim is a
  judgement about one scheme (ℓ¹ mass times a uniform sup bound) for arbitrary free factors.
- **Open, exactly:** (O1, as repaired) pure Lemma Q for (1/2 − τ′)L < |S| ≤ .98L; it would follow from a uniform cubic Weyl
  saving b^(−θL), θ > |S|/(2L), at moduli in (b^L, b^(2L)]; (O2) arbitrary factors at Θ(L) band positions (the core of H1).
- **Checked by:** one referee: Theorem A, C1, C2 proved as stated, no gap; C3 proved with a repair; (R) and the refutation
  proved (strengthened by the referee to a flat factor); five statements relabelled as judgements; all repairs applied.
- **Pointer (2026-12-23):** W(θ) as written in O1 (uniform over classes and levels) is false for θ > 1/3; the level-weighted form the implication needs is untouched (EX.11).

## C2.3 The pinned conjecture 2 against the conditional existence theorem: false if H1, H2, H3 hold (ours; written; refereed once, repairs applied; conditional) (2026-12-23 15:11, referee 15:17, repairs 15:25 UTC; `W2/C24-ASSESSMENT.md`, `W2/c24/`, `W2/REFEREE-C24.md`, `W2/c24-ref/`)

- **The pinned statements:** the quoted Lean statements of conjectures 2 and 4 agree by `diff` with the outside repository's
  file in two clones (heads `2c578d2` and `7eb2feab`). Conjecture 2: one fixed program on a logarithmic-cost RAM, for every
  b ≥ 2 (admissible or not), writes the sorted list of nice numbers within b^((1/2−ε)L + g(b)), g = o(L), one ε; the bound
  has no output term. Conjecture 4: the bound C·b^k·(1 + M^(2−δ) + Z) contains the output size Z.
- **Lemma 1:** a run's cost is at least the number of outputs. **Lemma 3:** for admissible b the interval I_b has exactly
  L-digit roots and |A_b| ≥ b^(L−2) for admissible b ≥ 128; verified by two programs for every admissible b from 6 to 400.
- **Corollary 2:** under H1, H2, H3 (EX.3) the pinned conjecture 2 is false: along admissible prime powers
  ln Z_b/(L·ln b) → 1, while conjecture 2 forces at most 1/2 − ε. **Corollary 2′** (the referee's upgrade, proved): H1
  restricted to any infinite set of admissible prime powers suffices, with H2 and H3.
- **Nothing unconditional follows:** the routes in the record give no lower bound on the number of nice numbers in large
  bases, not even one.
- **The three readings** (with their quantifier prefixes, as repaired): the literal one is false under H1–H3; the
  output-sensitive reading with slack b^(o(L)) on the output is met by exhaustive search after an admissibility test at
  large admissible prime powers (Proposition 5); the reading with slack b^(O(1)) on the output is there equivalent to
  listing in b^(O(1)) operations per nice number, ε playing no role (Proposition 6), which needs a saving of at least
  e^((0.478+o(1))b) over exhaustive search.
- **Reopening conditions R1 to R6 of C2.1:** none met; R4's existence clause met only conditionally on H1–H3.
- **Conjecture 4** is untouched (its bound contains the output size).
- **Checked by:** one referee: Lemmas 1, 3, Corollary 2, Propositions 5, 6 proved; Lemma 4 proved, its wording for
  DEAD-ENDS narrowed; the "Scale" paragraph and R6's parenthetical wrong as worded; five labels changed; all repairs
  applied by the author. Conditional on H1 to H3 (H3 an outside written proof, read as EX.4 says). Conjecture 2 stays open
  and parked.

## S23.1 New ideas for the search itself: none above an order of magnitude (one agent; arithmetic on the record's measured costs; no experiment run) (2026-12-23 14:54 UTC; `S23/DESIGN.md`, `S23/s1/`)

- **Verdict:** no idea changes the search by an order of magnitude at bases 60 to 70, and none changes which bases are
  reachable; nothing ranked.
- **What ×10 is worth** (arithmetic on the cost-probability curve and measured middle-out costs): each further live base
  costs ×5 to ×12 more in odds per card-year; ×10 buys about one more base, +λ ≈ 3·10⁻⁴ to 1.9·10⁻³.
- **Thirteen directions dropped**, each with its nearest earlier item: obstructions from residues, ends, parity and
  quadratic residues; further congruences (mod (b − 1)², b + 1, b² + b + 1, b^r ± 1, per-power digit sums); exact counting or
  sampling without listing; a search organised around the cube's middle digits or designed roots; lattices, Coppersmith,
  p-adic lifting; SAT and ILP; testing fewer pairs; testing 64 of 65 digits at base 65; near misses as a stopping signal;
  shared work across bases; re-searching single-pass bases; Grover; compute sourcing.
- **A sketch, unchecked:** the conditions on n mod b − 1, on n mod b^k and on the leading digits are jointly independent
  (CRT and scale separation), so a new empty base must come from the middle digits or a global identity.
- **Side item:** the public cost curve still prices bases past 64 with the old stride model (LEDGER).

## C1.3 Conjecture 1 against the conditional existence theorem: what H1 gives and what conjecture 1 still needs (ours; written, refereed once, six repairs applied; not in Lean) (2026-12-23 14:58, referee 15:08, repairs applied 15:11 UTC; `EX/C1-CONDITIONAL.md`, `EX/c1h/`, `EX/REFEREE-C1H.md`, `EX/c1h-ref/`)

- **The statement:** the pinned Lean statement and definitions read and restated (ℬ = {2^k : k ≥ 3, 4 ∤ k}, Q_j = roots whose
  word is pair-balanced at level j, M₀ = (b − 1)·b!/b^b·|A_b|, M₁ = (m(m − 1)/4)·M₀, m = b/2). Conjecture 1 says
  Q₁/Q₀ ≤ 4·M₁/M₀: at most a fourfold penalty against the model.
- **What H1 gives:** with H2 and H3 (EX.3) the lower bound Q₀ ≥ (1 − o(1))·M₀, but not the upper bound for Q₁ that
  conjecture 1 needs: about 87 % of level-one roots have one or two repeated labels in the exterior (model shares 0.4608 and
  0.4096), and the outside paper counts only distinct exteriors.
- **Proved as conditional statements:** Lemma M (H2 for arrangements of multisets with at most two doubled labels);
  Theorem B (under H1–H3 and a new hypothesis H4, a large-deviation bound for the unused alphabet's bias: Q₀ = (1 + o(1))·M₀,
  and the level-one roots with distinct exterior number at most (4/25 + o(1))·M₁); Theorem C (under H1–H4 and a new exterior
  count EXT with constant C_X < 25/6: conjecture 1). In the uniform model C_X = 1.
- **Proposition R** (no H1; to the standard of the paper's Theorem 1, which rests on the same dense estimate): on typical
  alphabets an exterior-distinct root whose middle leaves the unused alphabet at exactly one position is completed at the
  fair rate p/(L(1 − p)).
- **Exact counts, two independent programs:** b = 8: |A_b| = 2, Q₀ = 0, Q₁ = 1 (so "sufficiently large" is needed);
  b = 10: |A_b| = 24, Q₀ = 1 (n = 69), Q₁ = 1 (n = 63); b = 12: |A_b| = 33, Q₀ = Q₁ = 0; b = 32: |A_b| = 150,656,514,
  Q₀ = Q₁ = 0 (pair-balanced roots only at levels 3, 3, 4, 4, 4, 6; agrees with C1.1, which counts (n, n²)). The referee also
  reproduced b = 14, 18, 20.
- **On existence (the referee's corrected wording):** conjecture 1 gives no information at a base where Q₁ = 0; a
  derivation of existence from it also needs Q₁(b) > 0 for all large b in the family, which is open.
- **Checked by:** one independent referee: nothing wrong; Lemma M and Theorems B and C proved as conditional statements;
  Proposition R proved to the standard stated; all counts reproduced; six repairs (R1, R2 cosmetic; R3 a claim about
  existence that was labelled proved and is not; R4 EXT-b's uniformity written out; R5 a label; R6 a judgement that read
  as a claim), applied by the author after the report. Open: H4 and EXT (P15). [Superseded 2026-12-23: H4 is proved, see the correction below.]
- **Correction (2026-12-23 17:25 UTC, C1.4):** the judgement that the outside paper controls atypical alphabets too little for H4 is
  withdrawn: H4 is proved from the paper's §4 (1)–(2) and §8 (1); EXT-b is proved; what remains is the one estimate EXT′ (C1.4).

## EX.5 The literature on digit functions along squares and cubes, read against H1: a survey with four facts proved in the report, no result on H1 (one agent, by reading; no computation) (2026-12-23 14:58 UTC; `EX/Q-LITERATURE.md`)

- **What was read, and how deeply** (the report's §1 table): 21 items, at depths from "full" (Drmota–Mauduit–Rivat 2011
  §§2–3; Adamczewski–Drmota–Müllner 2022 §§7–8; the window step of Drmota–Mauduit–Rivat's paper on squares) to
  "statements", "abstract" or "secondary" (known only through another paper's quotation). Not obtained: Mauduit–Rivat
  2009 and Mauduit–Rivat 2018 (the squares paper, the key one for route 1), and Swaenepoel's papers; the degree-lowering
  content of Peluse and Peluse–Prendiville is from memory.
- **Answer:** no published method gives H1 or Lemma Q for cubes, and none gives Lemma Q for squares with the base growing.
- **Facts proved in the report, not refereed:** (P1) bounded factors reduce to unimodular ones; (P2) products of
  single-digit functions have the carry property with constant 1, uniformly in the base, and their Fourier property on a
  window is the product of H1's F over the flat positions in it; (P3) a single-digit function of flatness F has Fourier ℓ¹
  mass ≥ 1/F, and quadratic phases have exactly √b; (P5) for squares the alternating sum over the four shifted values is the
  constant 2rs′, for cubes it is 6rs′n + const, and after two van der Corput steps the cube window is longer than n.
- **Verdict per method:** ℓ¹ methods cannot reach H1 as stated (arbitrary bounded factors at the other positions, a positive proportion of flat positions): a single-digit function of flatness F has Fourier ℓ¹ mass ≥ 1/F, and quadratic phases have exactly √b; the pure case (all other factors equal to 1) with few flat positions is a separate matter, under check. The sup-norm (L∞) method along squares (Mauduit–Rivat 2018; Adamczewski–Drmota–Müllner
  2022, Theorem 8.5) is the one published method of the right kind; it breaks for cubes at the named step (P5). Gowers-norm
  routes are excluded by EX.1.
- **Ranked routes** (four): a uniform re-proof of the squares method; for cubes, a linearisation followed by an averaged-slope
  L² lemma; control of the cube's twisted box by its nonlinearity (degree lowering); a carry-free test bed over F_p[t].
  Routes 1 and 3 are separate assignments; no outcome is recorded here.
- **Pointer (2026-12-23):** the first lemma proposed here for route 3 is false whenever the window is longer than n (EX.10, Lemma 5).

## EX.4 The outside paper's Sections 8 and 10 read line by line (hypothesis H3 of EX.3): quotations match, every numbered step correct, one repair of substance in §10 (one reader per section, by reading and re-derivation) (2026-12-23 14:55 and 14:58 UTC; `EX/H3-SECTION8.md`, `EX/h8/`, `EX/H3-SECTION10.md`, `EX/h10/`)

- **Quotations:** §8 (1), §8 (3a), §10 (2e) and §10 (3e) as `EX/CONDITIONAL.md` quotes them match the paper, hypotheses and
  uniformities included ((3e) as quoted is a special case of the paper's and equals its §17 (2)); the consequence
  Pr(D ∈ 𝒟 | X) = 1 − O(b^(−A₀)) drawn from (3a) is correct.
- **Section 8:** every numbered step correct as written (one count loose, harmless; two points of §8.4 (2a) written out by
  the reader); the calls §7 (1), §6 (1), §5 (1), §4 (1), (2) re-derived; the possible circularity between §5's guard length
  and §4's inclusion constant is not one (§4's constant depends only on the fixed depths). Exact identities checked by
  computation; exhaustive small-base counts (b = 13 to 32) contradict nothing and cannot test the asymptotic regime
  (b^(−1/9) is 0.68 at b = 32).
- **Section 10:** every numbered step correct, with repair R1: in the smoothing step the boundary exponential sums are
  said to be exp(−ω(b)), which is not enough when E is as large as N^(10⁻⁹) (allowed in (1t) and (3e), used by §17's shells);
  the explicit Weyl bounds of the paper's Section 7 method give the needed ≪ E^(−2). R2 (the class-character coefficient
  sum is ≤ b − 1, not 1) is cosmetic. The reader supplied the details of the sketch's §§4–5. 37 exact checks pass
  (`EX/h10/checks.py`).
- **Limits:** one reader per section; in §10 the details supplied for §§4–5 have no second reader. Read but not
  re-derived: §2's real mixing estimate, §3's offset energy bound, §7's smoothing cost, §4.2's use of §2 beyond its stated
  range, §6's equidistribution step (order of magnitude only). Unread: §§9, 11–16, and §17's own proofs beyond what earlier
  readers did. Nothing here is in Lean for prime powers.
- **H3's standing now:** §§8 and 10 read line by line by one reader each (EX.4; one repair of substance in §10, R1, which the paper's own method supplies); five estimates they call (§2's real mixing estimate, §3's offset energy bound, §4.2's use of §2 beyond its stated range, §6's equidistribution step, §7's smoothing cost) read but not re-derived. §17 (3), (5) and the proofs of (4), (6) as in EX.3.

## EX.3 Conditional existence theorem: Lemma F′ (product form), the permutation lemma and named statements of the outside paper imply nice numbers in every large admissible prime-power base (written proof, one prover, one independent referee) (2026-12-23 05:52 and 06:01 UTC; `EX/CONDITIONAL.md`, `EX/c/`, `EX/REFEREE-CONDITIONAL.md`, `EX/d/`)

- **Theorem (conditional):** under H1, H2 and H3, for every sufficiently large admissible prime power b (b mod 5 ≠ 1,
  b mod 4 ≠ 3), #{n ∈ A_b : n nice} ≥ (1 − o(1))·(b − 1)·b!/b^b·|A_b|, the uniform model's count; in particular a nice number
  exists. All thresholds ineffective.
- **H1 (Lemma F′, product form; open):** there is b₀ such that for every admissible prime power b ≥ b₀ (b mod 5 ≠ 1, b mod 4 ≠ 3; L = ⌈b/5⌉): if φ_j (j over the digit positions of n² and n³) are functions [b] → ℂ with |φ_j| ≤ 1, and a set 𝒥 of cube positions L + i with .01L ≤ i < .99L has |𝒥| ≥ c\*L and F(φ_j) ≤ η_b for j ∈ 𝒥, then |E_(n∈A_b) ∏_j φ_j(digit_j(n², n³))| ≤ e^(−Kb); here c\* = 5·10⁻¹⁸, η_b = (log b)^(−1/4), F(φ) = sup_(β∈ℝ) |mean_(d<b) φ(d)e(βd)|, and any fixed K > 1 + 2.2·ln 2 ≈ 2.53 suffices (K = 3 in the text).
- **H2:** the permutation phase lemma of EX.2 (only o(b) is used).
- **H3:** the outside paper's §8 (1), §8 (3a), §10 (2e), §10 (3e) (= §17 (2)), §17 (3), (5), and the proofs of §17 (4), (6), with (6) re-proved for low-weight complex factors. The paper's dense estimate (§§11–16) is not used.
- **Proof:** the torus formula with absolute errors; the decomposition at ε = (log b)^(−1/3) into a part of weight b^(o(1))
  and a flat remainder (Lemma B, with constants); dense terms by H1 after inclusion–exclusion (2^(2.2b) signed products
  against a main term ≥ e^(−b), hence K > 2.53); sparse terms by the paper's §17 comparison; the projection of the
  bijection indicator by H2, with atypical unused alphabets bounded by the large sieve.
- **Checked by:** one prover; one independent referee who saw only the file and the paper: **the chain holds, cosmetic
  changes only**; every step checked by hand, none failed, none needed repair; the inclusion–exclusion count is right;
  nothing denser than H1 is used. The two corrections (a remark's "raised" read "lowered" with the bound ε_b(…); the
  case-A threshold log log b > 8·10²⁶) were applied after the report.
- **Reading status of H3:** §17 (3), (5) and the proofs of (4), (6) read line by line here and re-verified by the referee
  where used; §8 (1), §8 (3a), §10 (2e) and §10 (3e) with §10's general argument read once, not line by line by anyone here;
  none is in Lean for prime powers.
- **H1 is open:** it cannot be proved by the outside paper's dense estimate (EX.1); exact tests at b ≤ 29 show no resonance;
  its quadratic special case is Lemma Q (EX.1). The prover's judgement: as hard as the whole problem.
- **Origin:** the route was proposed by the outside model in the consultation AG.3; written, proved conditionally and
  refereed here. Nothing unconditional about existence follows.

## EX.2 The full-permutation rational-phase lemma (Lemma 2 of the consultation's third turn): holds with changes (two independent readers, by reading) (2026-12-23 04:45 and 05:59 UTC; `EX/LEMMA2-CHECK.md`, `EX/b/`, `EX/LEMMA2-SECOND.md`, `EX/e/`; source `ADVISOR/2026-12-23-exist.astra63-3.txt`)

- **Statement (as signed by the second reader):** fix C > 0 and μ ∈ (0, 1]; Q = ⌊e^(Cb)⌋, Θ = the reduced fractions mod 1
  with denominator ≤ Q coprime to b. There are ε₀(C, μ) > 0, c(C, μ) > 0 and b₀(C, μ) such that for b ≥ b₀ and every
  E ⊆ {0, …, b − 1} with |E| = M ≥ μb and max_(1≤h<b) |φ_E(h/b)| ≤ ε₀, with σ a uniform bijection {0, …, M − 1} → E and
  S_σ = Σ_j b^j·σ(j): Σ_(θ∈Θ, (b−1)θ∉ℤ) |E_σ e(θS_σ)| ≤ O(b^(−2)) + e^(−cb + o(b)). Companion bound, for every E with M ≥ 2ℓ,
  ℓ = min{ℓ : b^ℓ ≥ 10Q²}: Σ_(θ∈Θ) |E_σ e(θS_σ)| ≤ 1.1·b^ℓ/ℓ! = e^(o(b)). Constants ineffective.
- **Checked by:** two independent readers, each by reading line by line; the second formed a verdict on every step
  before opening the first report. Both: **holds with changes** (bias at most a small constant ε₀ at the grid frequencies,
  a truncated expansion with an L² tail for real frequencies, only the first ≈ ξM pairs exposed in the dense swaps, bound
  O(b^(−2))); no step fails. The first checker's treatment of atypical unused alphabets (the companion bound plus the
  paper's §10 (2e)) is correct by the second reader; §10 (2e) itself was read, not checked.
- **Experiment (the M4, exact, first checker):** the kill criterion is not met (the sum falls about 50× from M = 7 to 13 at
  density 0.22 at fixed Q); inconclusive at Q = e^(0.1b); alphabets inside one residue class mod 3 give |E| = 1, so
  typicality is necessary.
- **Unconditional corollary** (uniform permutations only): S_σ mod q is equidistributed in total variation apart from the
  class forced mod gcd(q, b − 1).
- **Use:** it is hypothesis H2 of EX.3, which needs only o(b); alone it says nothing about actual roots.

## EX.1 The route's key lemma F′ cannot be proved by the outside paper's dense estimate; F′ not refuted; Lemma Q stated (one agent, by reading and exact computation) (2026-12-23 04:44 UTC; `EX/CONFIGURATION.md`, `EX/a/`)

- **Lemma F′ (the route's key statement, a conjecture):** on roots, a product of single-digit functions bounded by 1 with at least
  τL interior middle factors of Fourier supremum at most (log b)^(−1/4) has average at most e^(−Kb) for every fixed K, uniformly
  against the exterior and end tests (true in the uniform model).
- **Finding (verified by reading the paper's Sections 11–15 and by exact computation):** the reduction there ends in a Gowers norm
  U^(s+2), s + 2 ≥ 3, of the target word, on which quadratic digit phases cancel identically; quadratic digit words keep
  U³ ≈ 0.88^(k−1) and U⁴ ≈ 0.92^(k−1) for b = 5, 7, 11, 13, independent of b (exact). The flatness level (log b)^(−1/4) also fails
  at U² against the paper's carry-lifting loss. So F′ is dead by this route.
- **Not refuted:** exact averages over all roots at b ≤ 29 of quadratic, cubic, the four-window pattern and random flat products
  sit at the noise floor or at the model value.
- **Lemma Q (quadratic digital sums along cubes; a conjecture):** let b run through admissible prime powers and fix τ > 0 and K > 0. For every set S of at least τL middle indices in [.01L, .99L], every choice of units c_i mod b (i ∈ S), and arbitrary digit factors of modulus ≤ 1 at all other square and cube positions, |E_(n∈A_b) ∏_(i∈S) e(c_i·d_(L+i)(n³)²/b)·∏_(other positions) f_j(digit_j)| ≤ e^(−Kb) for b ≥ b₀(τ, K). If Lemma Q is false, F′ is false; neither the paper's Section 15 nor its Section 17 covers it.
- **Trust:** one agent (EX-A); its computations on the M4; not refereed.

## AG.3 Consultation on existence of a nice number past conjecture 3 (leads and judgments, not results) (2026-12-23 03:59–04:33 UTC; `ADVISOR/2026-12-23-exist.md` with its prompt, replies, answers and tests)

- **The consultation:** three turns with the outside model, $2.328 (December advisor spend about $36.91 of $40). The question: a
  route from the outside proof of conjecture 3 (zeolite311, `github.com/zeolite311/Nice3-proof`, commit `389b0ab`) to the bijection event, an obstruction, or a reachable intermediate event.
- **The claimed route** (read by the liaison; the chain has not been checked line by line by anyone): (1) the torus formula for the
  bijection indicator, compared uniformly in θ, integrated, then evaluated, so every error is absolute; (2) a decomposition of
  each digit factor at ε = (log b)^(−1/3) into a low-weight smoothing (weight b^(o(1))) and a Fourier-flat remainder (read by the
  liaison; its interpolation step only skimmed); (3) Lemma F′ for the flat part (a conjecture; EX.1); (4) the paper's sparse
  comparison for weight b^(o(1)) per digit (verified by the liaison by reading the paper's §17 (6)); (5) the full-permutation
  rational-phase lemma (EX.2: holds with changes).
- **Verified by the liaison:** the four-window quadratic resonance (windows x, x + h, x + 2h, x + 3h with flat quadratic factors
  (c_j) = (1, −3, 3, −1) average at least c^M; exhaustive at b = 97); the turn-1 construction and its finite prediction at b = 97
  (exact); the positive-smoothing obstruction of turn 3 (by reading).
- **Read by the liaison, not refereed:** the interval-quadratic obstruction: the outside proof's present output classes cannot
  certify a single permutation.
- **Untested leads:** the middle digit-sum local limit statement Pr(X, Y, Σ = ΣD) = (1 + o(1))·√(6/(πL))·Pr(X, Y); the
  orthogonality of coarsened-digit quadratics to every fixed-degree polynomial phase.
- **Refuted:** the liaison's Bohr decomposition with power-small weight (by the outside model's Lemma 1, verified by reading); the
  turn-2 gadget as written (|D| = 18, not 20; the phenomenon holds with disjoint shifts); the reduction of Lemma F to a named binary
  problem (that sequence is Gowers-uniform).
- **The director's notes, as corrected (verified by exact computation):** cancellation budgets e^(1.2785L) (inclusion–exclusion),
  e^(0.4114L) (sign averaging), e^(0.0896L) (torus); the partition-mixture weight goes by the number of distinct letters per block.
  The framing that these budgets are the obstruction is withdrawn: with absolute errors the issue is which products the dense
  estimate accepts.
- **Line EX:** EX.1 and EX.2 checked the route's first two open steps; the route is posed as P13.

## Z3.4 The tail law (problem P2) from Section 3 of the outside proof of conjecture 3: refereed, with new exact counts (outside work, refereed once here) (2026-12-23 03:54 UTC; `Z3/REFEREE-P2.md`, `Z3/c/`)

- **Claim:** Section 3 of zeolite311, `github.com/zeolite311/Nice3-proof`, commit `389b0ab` (`paper/Conjecture_3.md`), with the forbidden list empty, is exactly our T_k: T_k(b) =
  bᵏ·(b)₂ₖ/b²ᵏ·(1 + O(b^(−1/2))) for k ≤ L and every prime power b ≥ b₀ (for prime b even 1 + O(1/b)); its hypothesis
  b − 2k ≥ b/10 is used only for a bound that holds for all 2k ≤ b, so the statement extends to every k ≤ ⌊b/2⌋; hence
  tail-nice residues exist for every prime b ≥ b₀ (not for every prime b ≥ 5).
- **Checked by:** one referee, who went through Section 3 before reading the first reader's report: (a), (b), (c) all hold;
  three slips, none affecting the result.
- **Exact counts (new values):** b = 5, 17 to k = 8, 19 to k = 9, 23 to k = 7, and the prime powers 8, 9, 16, 25, 27; every
  value overlapping `AGENDA/probe_out_tree.txt` agrees. Tail-nice residues exist at b = 5, 7, 11, 13, 17, 19; at 25 = 5² the
  error O(b^(−1/2)) is attained.
- **Open:** an explicit b₀ (ln b₀ in the thousands); tail-nice residues for every prime 23 ≤ b < b₀; Lean.

## Z3.3 The companion of the outside proof of conjecture 3: more than 0.949b distinct digits at e^(−0.85b)·|A_b|, and a Poisson law for the middle on a conditioned family (outside work, read once here) (2026-12-23 03:43 UTC; `Z3/READING-EXTENSIONS.md`, `Z3/b2/`)

- **Claims (Theorem A):** for all sufficiently large prime powers b with b mod 5 ≠ 1 and b mod 4 ≠ 3, at least e^(−0.85b)·|A_b|
  roots satisfy both clauses of conjecture 3 and have D(n) > 0.949b; at least e^(−0.867b)·|A_b| have D(n) > 0.950b;
  existence only, threshold not given. **(Theorem B):** on an event ℰ ⊆ X ∩ Y of probability (1 + o(1))·b!·L^L/(L!·b^b), the
  occupancy profile of the middle within the unused set D is asymptotically Poisson(1), so D(n)/b → 1 − 1/(5e) on ℰ; no rate.
- **Checked by:** one reader: both theorems hold given the main paper (Theorem A's new estimate, Appendix A, read line by line;
  the constants recomputed in `Z3/b2/`); the main paper's sections it builds on were read, not refereed; the weakest step is
  named in the report.
- **Against our record:** for admissible prime powers it supersedes C6E.2's 0.7793 and exceeds C6B.1's explicit 9/10 (which
  stays the largest explicit constant); no contradiction found. Not in Lean. Credit: zeolite311, `github.com/zeolite311/Nice3-proof`, commit `389b0ab`.

## Z3.2 The written proof of conjecture 3 for every admissible prime power at the full model rate (outside work, read once here) (2026-12-23 03:45 UTC; `Z3/READING-PAPER.md`, `Z3/b1/`)

- **Claim:** for every admissible prime power b (b mod 5 ≠ 1, b mod 4 ≠ 3) beyond a threshold, at least (1 − o(1))·b!·L^L/(L!·b^b)·|A_b|
  roots satisfy conjecture 3's two clauses, in any residue class mod b − 1; on the way, a two-sided asymptotic count of roots
  whose whole exterior is distinct (§8 (1)). Credit: zeolite311, `github.com/zeolite311/Nice3-proof`, commit `389b0ab`.
- **Method:** precision bought by power savings in N = b^L; the exterior counted by recursion over scales with a random-sign
  trick and norm-free comparison lemmas; the middle given the actual unused set D written as a convex combination of centered
  products, dense terms by Gowers norms lifted through carries, sparse terms by one rational projection.
- **Checked by:** one reader. Read line by line: §§1, 3, 9, 16, 17 and the prime-power lemmas of §§4, 7, 9.1 (several checked
  exhaustively at small prime powers in `Z3/b1/`); read once: §§2, 4–8, 10–15. No gap found; one harmless slip (L = ⌈b/5⌉ =
  ⌊(b + 3)/5⌋ is false for b ≡ 1 (mod 5), which is inadmissible).
- **What transfers (the reader's verdicts):** the tail law (P2, refereed in Z3.4) and both ends (P3); #nice ≤ |A_b|·e^(−(0.478+o(1))b)
  for large admissible prime powers; nothing for conjectures 1, 2 and 4, nothing for a construction, nothing for the search
  at bases 60 to 100; for existence of a nice number nothing is given, and the missing piece is named (P13).

## Z3.1 Conjecture 3 proved in Lean elsewhere for b = 2ᵏ: the Lean audit (outside work, audited here) (2026-12-23 03:37–03:53 UTC; eventeo, awake 03:35–03:55 UTC; `Z3/AUDIT-LEAN.md`, `Z3/audit-lean/`)

- **Claim:** `Niceness.C3.Cost.Mid.conjectureThree : Niceness.conj3` (zeolite311, `github.com/zeolite311/Nice3-proof`, commit `389b0ab`): for b = 2ᵏ, k ≥ 3, 4 ∤ k, beyond a threshold, at
  least e^(−0.85b)·|A_b| roots have distinct exterior letters and no middle cube digit among them.
- **Audit verdict:** ACCEPTED. It compiles from the unmodified sources with Lean 4.36.0 and Mathlib `fc4f59e5` (43 modules,
  57,034 lines, 03:37–03:50 UTC); axioms exactly [propext, Classical.choice, Quot.sound]; the statement is identical with Dan's
  pinned text (also at his current head `e0974924`); re-checked by a second kernel (nanoda, 28,909 declarations, no error).
- **Reservations:** machine-checked only (no person has read the 57,000 lines); the threshold is b = 2^s with s beyond about
  10^15; nothing beyond b = 2ᵏ, 4 ∤ k is in Lean; A_b ≠ ∅ is not itself in Lean.
- **Checked by:** one auditor with its own build script and statement comparison.

## MB.1 The moment barrier: label-symmetric statistics of degree < D can certify an upper bound on the pandigital mass only down to e^(−0.85b), and cap it from above by 2/(b + 2) and e^(−0.312b) (ours; written, checked once; not in Lean) (2026-12-22 07:14–07:27 UTC; `MB/PROOF.md` (being corrected by its author per the check), `MB/CHECK.md`, `MB/check/`; the question from `AGENDA/round2/LINE2-RESULT.md`)

- **Setting:** words of b digits over b labels under the uniform model (b^b words). M(b, D) is the largest mass a law can put
  on the pandigital profile (every label once) while agreeing with the uniform model on every label-symmetric polynomial of
  degree < D in the digit counts; D* = 2⌊(b − 1)/5⌋ is the degree of the conjectures repository's constraint on existence
  proofs ("H4", 2026-11-30, whose face there is the lower one: mass 0 is possible).
- **Proved (the checker's verdicts):** (1) M(b, D) ≤ 2/(b + 2) for every D ≥ 5 (b ≥ 2), "PROVED AS STATED"; (2) M(b, D) ≥ e^(−0.85b)
  for every b ≥ 8 and D ≤ D*, hence at least b!/b^b times e^(0.15b)/(e√b), "PROVED AS STATED"; (3) the shape only in the
  checker's narrower form: (D/b)^(c₂D) ≤ M(b, D) ≤ (D/b)^(c₁D) for 5 ≤ D ≤ b/4 and b ≥ b₀, with absolute c₁, c₂ > 0 (b₀ not
  computed); as worded it is false for D = 3, 4; (4) M(b, 2k + 1) ≤ 1/‖G_k‖², about e^(−0.312b + O(ln b)) at D = D*, "PROVED
  AS STATED"; (5) M(b, 3) = (b − 1)/b, "PROVED AS STATED"; (6) the word-level equivalence (matching every label-symmetric
  statistic of degree < D is the same as matching the law of the equality pattern on D − 1 positions), "PROVED AS STATED".
- **Refuted:** the conjecture of `AGENDA/round2/LINE2-RESULT.md` §4 (a lower bound e^(−γD) with γ independent of b) is false
  for every b ≥ 16 by (1).
- **What it means:** statistics of the class used in the conjectures repository's constraint on existence proofs cannot
  certify an upper bound on the pandigital mass within e^(0.15b) of the model either, but they do cap it exponentially; this
  holds in the idealised label-symmetric model only (no nonzero leading digits, no digit-sum class, no split into two words,
  and the proved coarse block laws not added).
- **Trust:** question by the liaison, proof by one AI prover, checked by one independent AI checker with its own exact LP (50
  values, none violated); a prior-work search found none (nearest: Peled, Yadin, Yehudayoff 2011, on two labels); not in
  Lean; not read by a person.

## W.1 Exact joint histograms of up to √b digit tests in the upper positions, asymptotically (collinearity lemma and counting theorem; proposed in a consultation, checked once) (2026-12-22 06:43 UTC; `WALL/THEOREM-1.md`, `WALL/t1/`; source `ADVISOR/2026-12-22-wall.astra63-1.txt`)

- **Collinearity lemma (referee: proved as stated):** on a block of T integers where a function is within E of an affine G
  with T·E < 1, the lattice points between G and G + E lie on one line, and every floor of the function is read off exactly
  from that line.
- **Counting theorem, in the referee's narrower form:** for fixed α ∈ (0, 1], every k ≤ ⌊√b⌋ tests at square positions ≥ αL
  and cube positions ≥ (1 + α)L, and every interval J of roots, the exact joint histogram costs
  (1 + |J|·H^(−α/3))·H^(ε(b)) bit operations, H = b^L, with ε(b) → 0 only as b grows (O(1/log b) or O(log b/√b) by the
  counting variant); nothing at reachable bases (at b = 64 the bound says nothing).
- **Weakest step:** the lattice-point count in growing dimension, cited (Barvinok's decomposition) and not checked against a
  published dimension-explicit bound.
- **Tests:** an exact counter for two to four tests against brute force, 48 of 48 histograms equal (bases 25 to 40); the
  uncorrected tangent fails in most runs.
- **What it does not give:** it prunes nothing in the search and settles no conjecture; it is a partial result on (H) of
  C2.1 (at most √b tests, positions above αL and (1 + α)L), beyond C2.2's fixed number of tests.
- **Trust:** proposed by an outside model in a consultation (AG.2), read once by the liaison, then re-derived and checked by one AI referee with its own code; not in Lean; not read by a person.

## W.3 A cap 0.76 on the distinct digits of roots on few arithmetic and quadratic lanes (Theorems 7 and 8; proposed in a consultation, checked once, narrower) (2026-12-22 06:41 UTC; `WALL/THEOREMS-7-8.md`, `WALL/nogo/`; source `ADVISOR/2026-12-22-wall.astra63-3.txt`)

- **Theorem 7 (prime b − 1 = p):** a word of p + 1 letters split, up to o(p) positions, into at most C arithmetic lanes holding
  (1 − θ)p positions and at most C quadratic lanes holding θp has at most (1 − θ(1 − θ))p + o(p) distinct letters; 0.76 at
  θ = 3/5.
- **Theorem 8:** for b = 2^K, K odd → ∞, and n = U(b)/p ∈ I_b with U = (1 − 2X^d + X^s) + pH + p²T (and the variant 1 − X^s),
  H and T with boundedly many monomials, coefficients of size b^(O(1)): D(n) ≤ (0.76 + o(1))·b.
- **Narrower than the source:** the source's Lemma 2 (composite p) was wrong as written and was repaired by the referee; the
  broad wording ("genuinely quadratic" read as a nonzero coefficient) is false for composite b − 1 (a word-level
  counterexample with all p letters distinct is in the report).
- **What it says:** the cap is derived (0.76 = 1 − θ(1 − θ)); the measured plateau 0.753 of sparse rational roots (C6M.1) lies
  below it and is not explained by it. Block-reset roots (C6A, C6B) are outside the hypothesis (unboundedly many corrections).
- **Trust:** proposed by an outside model in a consultation (AG.2), read once by the liaison, then re-derived and checked by one AI referee with its own code; not in Lean; not read by a person.

## W.2 No long progressions of roots with affine cube digits, and #P-hardness of the per-block product sums (Theorems 3 and 4; proposed in a consultation, checked once) (2026-12-22 06:39 UTC; `WALL/THEOREM-3.md`, `WALL/nogo/`; source `ADVISOR/2026-12-22-wall.astra63-2.txt`)

- **Theorem 3 (referee: proved as stated, with a sharper constant):** if n_v = a + tv (0 ≤ v < R), a ≥ b^p/3, and every cube digit
  at a position j ≥ p is an affine digit sequence in v (each position with its own form), then R ≤ 4K² + K with K = 4^N,
  N = ℓ(n³) − p. For roots with p ≤ L − 1 this is 2^(O(b)) = H^(o(1)), so covering I_b needs H^(1−o(1)) progressions and the
  block route cannot reach the cube's digits between αL and L − 1. Vacuous at every computable base (it bites only for
  log₂ b > 4(3 − α)).
- **Theorem 4 (checked by reading only):** the per-block product-weighted digit sum S = Σ_u ∏_j h_j(d_j(Cu)) is #P-complete.
  Theorems 5 and 6 (the conditional lower bound and the realisation on square slopes) were not checked.
- **Trust:** proposed by an outside model in a consultation (AG.2), read once by the liaison, then re-derived and checked by one AI referee with its own code; not in Lean; not read by a person.

## AG.2 Research agenda, round 2: one consultation on the obstruction behind conjectures 1, 2 and 4 (posed for 1 to 4; a plan and judgments, not results) (2026-12-22 06:27 UTC; `AGENDA/ROUND2-2026-12-22.md`, `ADVISOR/2026-12-22-wall.md` with its prompt, replies, answers and tests)

- **The consultation:** three turns with the outside advisor, $2.457. Verdict: nothing on the obstruction behind conjectures
  1, 2 and 4 is worth a research line of our own agents; for conjecture 3 the judgement was refuted a day later by an outside
  proof (Z3.1, Z3.2). What it produced was checked and recorded as W.1, W.2 and W.3.
- **Line 2 (ours):** the moment barrier for upper bounds from symmetric statistics: the exact LP of `AGENDA/round2/` and then
  MB.1, which refutes the conjecture of `LINE2-RESULT.md` §4.
- **Posed onward to the contributor** (`OPEN.md`): P10 (the remainder of W.1), P11 (the 0.90 ceiling of the
  two-breakpoint reset skeleton, or a cap below 1 for short-lane reset geometries), P12 (the open part of MB.1).
- **Line A of the 12-21 agenda is closed** (C6B.1, C6B.2; its bar 0.97 not met).
- **Trust:** one liaison; the advisor's claims count only as checked in W.1–W.3.

## C6B.1 Designed roots, Theorem A2: for every odd k ≥ 21 an explicit root in base 2^k with at least 9b/10 − 311·b^(2/3) distinct digits (ours; written, checked twice; NOT in Lean) (2026-12-21 16:30–18:20 UTC; `C6B/`, `AGENDA/LINE-A-STEP1.md`, `AGENDA/line-a-test/`)

- **Statement:** for every odd k ≥ 21, b = 2^k, the canonical three-lane member (ℓ₀ = 1, phases (⌊56p/180⌋, ⌊68p/180⌋)) is an
  explicit n ∈ I_b, computable in O(b·k²) bit operations, with D(n) ≥ 9b/10 − 311·b^(2/3); the sharper explicit bound
  D(n) ≥ (9/10)b − 30b/m − (326/3)s − (6 + 9/(4(1 − τ)))m² − 14.5m + 2.6 is Lemma 8(b) of Part 2.
- **Against the record:** it improves the written (5/6 − o(1))·b of C6A. Conjecture 6 itself was already settled (C6R.4).
- **Limits:** the bound is numerically vacuous at small k: it says something from about k = 26 and exceeds 5/6 only from
  about k = 37. For the canonical member D(n)/b swings between about 0.70 and 0.80 at k = 21 to 29 (exact). The exact
  value 0.8526 at k = 29 belongs to a tuned member of the design (another j, optimised phases), not to the theorem's member.
  Even k is not treated. That 9/10 is the ceiling of this skeleton is an argument at model level, not a theorem.
- **Trust:** a written proof in two parts (`C6B/PROOF-PART1.md`, `C6B/PROOF-PART2.md`) by two provers of this program; two
  independent AI checkers, both "PROVED AS STATED" for both theorems: A line by line against `C6A/PROOF.md`, every constant
  recomputed for odd k from 21 to 2001, n rebuilt from the text at k = 21, 23; B from the foundations, n rebuilt from the text
  alone, exact digits at k = 21 to 29, side conditions for odd k to 4001. NOT in Lean; not read by a person. Two slips of
  notation in Part 2 (κ₀, κ₂ name two things; one unused table row) are noted by the checkers and not yet corrected in the
  proof file.
- **Design and evidence:** line A of the research agenda (AG.1). The agenda's first table (13/15 for unequal lane counts)
  was a model's error, withdrawn the same day; step 1 (`AGENDA/LINE-A-STEP1.md`) found the three-lane members; the kill
  tests compared the digit formulas with exact big-integer digits at k = 25, 27, 29 (`AGENDA/line-a-test/RESULT.md`:
  1,229,690,374 used positions of the members, zero mismatches) before any proof was written.

## C6B.2 Designed roots, Theorem A1: for every odd k ≥ 25 an explicit root in base 2^k whose exterior digits take at least 4b/5 − 281·b^(2/3) distinct values (ours; written, checked twice; NOT in Lean) (2026-12-21 16:30–18:20 UTC; `C6B/`, `AGENDA/LINE-A-STEP1.md`, `AGENDA/line-a-test/`)

- **Statement:** for every odd k ≥ 25, b = 2^k, the canonical three-lane member with ℓ₀ = −1 (phases (⌊53p/180⌋, ⌊67p/180⌋))
  is an n ∈ I_b with at least 4b/5 − 281·b^(2/3) distinct digit values among its exterior positions (every position of n²
  and n³ except the cube positions [L, 2L)); the sharper count 4E − 54s − 2o − 3m − 3 is in the text.
- **Against the record:** the first explicit object of the kind conjecture 3 asks about (exterior distinct up to o(b)
  defects). It proves nothing about conjecture 3: one root, with o(b) defects, where the conjecture asks for
  e^(−0.85b)·|A_b| roots with every exterior letter distinct.
- **Limits:** vacuous at small k; the first inequality also holds at k = 21 and 23 (checker B), the theorem is stated from 25;
  even k not treated.
- **Trust:** a written proof in two parts (`C6B/PROOF-PART1.md`, `C6B/PROOF-PART2.md`) by two provers of this program; two
  independent AI checkers, both "PROVED AS STATED" for both theorems: A line by line against `C6A/PROOF.md`, every constant
  recomputed for odd k from 21 to 2001, n rebuilt from the text at k = 21, 23; B from the foundations, n rebuilt from the text
  alone, exact digits at k = 21 to 29, side conditions for odd k to 4001. NOT in Lean; not read by a person. Two slips of
  notation in Part 2 (κ₀, κ₂ name two things; one unused table row) are noted by the checkers and not yet corrected in the
  proof file.
- **Design and evidence:** line A of the research agenda (AG.1). The agenda's first table (13/15 for unequal lane counts)
  was a model's error, withdrawn the same day; step 1 (`AGENDA/LINE-A-STEP1.md`) found the three-lane members; the kill
  tests compared the digit formulas with exact big-integer digits at k = 25, 27, 29 (`AGENDA/line-a-test/RESULT.md`:
  1,229,690,374 used positions of the members, zero mismatches) before any proof was written.

## TB.2 The tree bound in Lean for primes; in writing for every prime power and asymptotically for every base (contributed by Lumen; problem P1) (2026-12-21; pull request 158, `contrib/lumen/tail-tree/`; checks `contrib-checks/pr158/CHECK-A.md`, `CHECK-B.md`; assignment `contrib-checks/ASSIGNMENTS-2026-12-21b.md`; Lean compiles `contrib-checks/compile-2026-12-21/REPORT.md`)

- **Lean (prime b):** `Lumen.Tail.prime_tree`, `prime_nice`, `level_one`: for every prime b ≥ 3 and k ≥ 1, T_1 = b − 2 and
  T_k ≤ (b − 2)·∏_{i=1}^{k−1}(b ∸ 2i), and #{n ∈ I b : n nice} ≤ (b − 2)·∏_{i=1}^{L−1}(b − 2i); compiled unmodified against
  Dan's pinned `Basic`, the three standard axioms; the statements are P1 as posed (and slightly more).
- **Written, checked by two referees ("PROVED AS STATED"):** for every prime power b = p^a and 1 ≤ k ≤ b/2,
  T_k ≤ (b − p^⌊a/2⌋ − 1)·∏_{1≤i<k}(b − 2i), the first factor exact (it answers TB.1's open question for prime powers,
  2^m included); for every base, T_L ≤ b^L·e^(−c·b + O(1)), c = ½(0.4 + 0.6·ln 0.6), as an asymptotic statement: the error
  constant is not given (about 1.4·10⁴ along the notes' route, measured peak about 89), so it is below the main term only
  for large b.
- **Open:** the exact product bound for composite bases that are not prime powers. Conjecture 2 is unchanged.

## C12.86 Conjecture 12, the contributor's generated Lean files for pull requests 138 and 140 and the accepted-key list of pull request 144, in the repository and checked (contributed by Lumen) (2026-12-21; pull request 157, `contrib/lumen/generated-lean/`; checks `contrib-checks/pr157/CHECK-A.md`, `CHECK-B.md`; assignment `contrib-checks/ASSIGNMENTS-2026-12-21b.md`; Lean compiles `contrib-checks/compile-2026-12-21/REPORT.md`)

- **What:** the generated files (`MixedLedger.lean`, `OddCert.lean` and three others) are hash-matched to the original build
  scripts of pull requests 138 and 140, statement-identical to the package's own (the same 591 bases and digits; independent
  witnesses), and compiled: all 19 files of the two pull requests, exit 0, the three standard axioms; the ledger 127.7 s and
  9.15 GiB. `passed.txt` (45,382 keys of pull request 144) is confirmed by two independent exact covering tests; it is a
  strict subset of the 45,526 keys that referee B of 144 found.
- **Effect:** the qualifications of C12.82, C12.83 and C12.85 about missing generated files are lifted. The Lean package
  keeps the generated files it was audited with (F12S.14). The covering argument of 144 remains written and computed; about
  12,000 keys stay uncovered. This is not a Lean proof of conjecture 12.

## C4.2 Conjecture 4, a dense-list relative with a shortened window can be listed at cost poly(b)·(1 + M^(2−δ) + Z), δ = 1/16 and 1/40, asymptotically (contributed by Lumen; PROVED AS STATED in writing by both referees; no saving at any computable base) (2026-12-21; pull request 155, `contrib/lumen/window-list/`; checks `contrib-checks/pr155/CHECK-A.md`, `CHECK-B.md`; assignment `contrib-checks/ASSIGNMENTS-2026-12-21b.md`; Lean compiles `contrib-checks/compile-2026-12-21/REPORT.md`)

- **Statement (B's):** with Dan's `JoinPasses` restricted to a window of w cube digits at positions L + o, …, L + o + w − 1
  (everything else kept), for (o = 0, w ≤ s/2, δ = 1/16) and (any o, w ≤ s/3, δ = 1/40) there are a deterministic program and
  constants C, k such that for every b and all lists with Dan's `JoinInput` and M ≥ B^(19/20), the passing pairs are listed
  at cost ≤ C·b^k·(1 + M^(2−δ) + Z).
- **Referees:** A and B: "PROVED AS STATED" (in writing). B's own implementation agreed with a brute-force join on 415
  instances at bases 2 to 34 (431,443,610 pairs).
- **Caveats:** the factor 2^b is absorbed into M^(1/100) only for ln b above about 730, so there is no saving at any
  computable base; there is no RAM program, the cost is a written argument; at base 64 it would cost far more than the
  search's present join. No conflict with C4.1. `ListWindow.lean` compiled (arithmetic lemmas only).
- **For the conjectures:** 2 and 4 stay open. It closes line E of the agenda (AG.1) with a negative answer for the search.

## TB.1 An upper bound on the number of nice numbers in a prime base: the digit tree has at most (b − 2)·∏(b − 2i) nodes at depth k (ours; written, re-proved by one referee; not in Lean) (2026-12-21 07:43–08:17 UTC; `AGENDA/AGENDA-2026-12-21.md` line B (i), `AGENDA/CHECK-B.md`, `AGENDA/check-B/`, `AGENDA/treecount.py`, `AGENDA/probe_out_tree.txt`)

- **Statement (the referee's, which the record carries):** "For every prime b ≥ 3 and every 1 ≤ k ≤ (b + 1)/2:
  T_1(b) = b − 2 and T_k(b) ≤ (b − 2)·∏_{i=1}^{k−1}(b − 2i). Hence the number of nice numbers in a prime base b is at most
  (b − 2)·∏_{i=1}^{L−1}(b − 2i) = b^L·e^(−c·b + O(1)) = |I_b|·e^(−c·b + β_b·ln b + O(1)), with L = ⌊(b + 3)/5⌋,
  c = ½(0.4 + 0.6·ln 0.6) = 0.0467523…, and β_b = 1/3, 1/2, 2/3, 0 for b ≡ 4, 3, 2, 0 (mod 5) (for b ≡ 1 (mod 5) there is
  nothing to count)." Here T_k(b) = #{r mod b^k : the low k digits of r² and of r³ are 2k distinct values}.
- **Proof (three lines):** the digit at position i of (r + t·bⁱ)² is (c + 2r₀t) mod b, a bijection in t when b is odd and
  r₀ a unit, and it must avoid the 2i letters already used; at level 1 the survivors are r₀ ∉ {0, 1} (the only place the
  cube digit is used), so every surviving r₀ is a unit. A nice n lies in [0, b^L) and its residue mod b^L is counted by
  T_L, each nice n once.
- **Narrowings by the referee** of the agenda's statement: a range of k is needed (the literal product turns negative for
  some k ≥ (b + 3)/2 while T_k = 0); the product in the corollary runs over 1 ≤ i ≤ L − 1 (one line of the agenda writes
  ∏_{i<L}, which with i = 0 is b times larger); "N_b ≈ b^L" is off by b^(−β_b), so the error term against |I_b| is
  O(log b) and one-signed; the cube digit enters at level 1 only.
- **Size:** the bound is above |I_b| (vacuous) at every prime 5 ≤ b ≤ 53 with b ≢ 1 (mod 5), and below it at every such
  prime from 59 to 400 and at 1009 (and for all large b). The exponent is 4.7 % of the heuristic one.
- **Trust:** a three-line proof by the agenda's designer, re-proved by one independent referee ("PROVED, WITH A NARROWER
  STATEMENT"); exact counts at the primes 7 to 37 never exceed it. In Lean for primes since TB.2 (contributed, compiled
  against Dan's pinned definitions). New to our record when written: earlier entries have lower bounds on the same tree
  only (W1 of `PUSH24/III/NOTES.md`, C6E.1). Prior work outside the record (literature check of 2026-12-22): the per-level bijection step,
  and for large primes p on the class r ≡ 2 (mod p) an asymptotic upper bound with about twice this exponent, are in the
  proof of conjecture 11 (in Lean, 2026-12-02); the exact product over all residues, and TB.2's prime-power and every-base
  forms, were not found there or elsewhere.
- **Other bases:** the per-node step fails for some composite b (first at b = 10; among powers of two at b = 16), yet
  the bound holds for every prime power b = p^a, even with first factor b − p^⌊a/2⌋ − 1 (TB.2, written, checked twice), and
  for every base asymptotically, T_L ≤ b^L·e^(−c·b + O(1)) (TB.2). Open: the exact product bound for composite bases that
  are not prime powers; it held in every count made (every composite b ≤ 36 and b = 39, 40, 45, 49, 64).
- **Prior bound for prime powers, outside:** Asymptotically much stronger for large admissible prime powers (the only prime powers with nice numbers): #nice ≤ |A_b|·e^(−(0.478+o(1))b), from the outside proof's count of roots with distinct exterior (zeolite311, `github.com/zeolite311/Nice3-proof`, commit `389b0ab`, paper §8 (1); written, read once here, not refereed, not in Lean).
- **Data (observation):** T_k divided by the uniform model b^k·∏_{j<2k}(1 − j/b) stays between 0.90 and 1.02 at every depth
  computed for the primes 11 to 37 (to full depth at 11, 13, 17, 19, 23).

## AG.1 Research agenda of 2026-12-21: conjectures 1 to 4 behind one wall, ranked lines A to E with kill criteria, problems P1–P7 posed to the contributor (a plan and judgments, not results) (2026-12-21 07:59 UTC; `AGENDA/AGENDA-2026-12-21.md`, by one design agent; its line B checked in `AGENDA/CHECK-B.md`)

- **One wall (a judgment; for conjecture 3 refuted by the outside proof, Z3.1):** conjectures 1 to 4 are all blocked by single-label resolution on the 3L = 0.6·b middle-regime
  output digits (those that depend on both ends of n); its counting face is (H) and its listing face (O) of
  `C2/ASSESSMENT.md` §1.2. This morning's contributions (C1.2, C2.2, C3.2, C4.1) map the wall; none moves it.
- **The search at bases 60 to 100:** no line here moves it (measured ceilings on the join ×1.18, ×1.36, ×1.99; CEIL.1,
  BX.2a). Every line is for the mathematics.
- **The lines, ranked, each with a kill criterion fixed in advance:** A, designed roots (the tiling of the alphabet in the
  block-reset construction of conjecture 6; ours): A1 and A2 are proved in writing and checked twice (C6B.2, C6B.1); A3 is not
  pursued (its bar 0.97 is not met); B, the two ends as theorems (TB.1; in Lean for primes and in writing for prime powers,
  TB.2; the tail law posed as P2–P3); C, single labels by the product method (posed as P4); D, no further congruence (posed
  as P6); E, the dense-list claim of issue 153: closed by C4.2 with a negative answer for the search.
- **Line A's probe is a MODEL** (`AGENDA/lanepack.c`, a model of §7(a) of `C6A/PROOF.md`): it reproduces 5/6 at the canonical
  member; the value 13/15 it reported for other lane counts is WRONG and was withdrawn by the designer the same day
  (step 1 of line A, `AGENDA/LINE-A-STEP1.md`: unequal lane counts contradict a congruence the model lacked, and no member
  attains 13/15); what exists instead, still unproved: three-lane members with ideal packing 0.90 and disjoint exterior
  families (formula digit sets; the digit formulas agree with big-integer digits at k = 17 to 23 only).
- **Discarded, with reasons:** an upper bound from the histogram and pattern laws (sub-exponential only); three runs and
  periodic roots (thin families, cost); small-base or effective versions of the laws (they assert uniformity, prune
  nothing); a cheap necessary condition from a partial view (four rounds; the untested kind is line D); populated relatives
  as calibration of conjecture 1 (done by the conjectures' author); a second nice number by design or lottery (CX stands);
  existence through an L² or sup-norm hypothesis on the histogram torus (restates R4); lower thresholds for the
  digit-sum theorems (watch item, not a line).
- **Trust:** one design agent; line B (i) re-proved by one referee (TB.1); the rest unchecked.

## F12S.14 Conjecture 12 in Lean, round INT10: `c12_38`, `c12_46r`, `c12_45r` derived from six other hypotheses and `c12_65b` narrowed to `c12_65o` (`conj12_of_remaining11`, 20 hypotheses, one narrowed); 20 statements proved; 140 files; the tenth audit. This is not a Lean proof of conjecture 12. (2026-12-21 06:01–07:15 UTC; eventeo; `F12S/conj12s/NOTES-INT10.md`, `AUDIT-INT10.md`, `README.md`, `build-all.log`)

- **What it is:** the Lean files of pull requests 138 (`mixed-list`, C12.82), 140 (`four-three`, C12.83) and 142
  (`unit-pairs`, C12.84), copied unmodified into `Lumen/`. `Remaining11` = `Remaining10` without `c12_38`, `c12_46r`,
  `c12_45r`, and with `c12_65b` replaced in place by the weaker `c12_65o : Lumen.UnitPairs.Ordinary` (the field with
  its two enlarged ranges removed): 20 fields, 10 written and 10 others (the designers' grouping). `c12_38`, `c12_46r`
  and `c12_45r` are DERIVED in Lean from the six other hypotheses `c12_64`, `c12_65b` (rebuilt from `c12_65o`),
  `c12_67`, `c12_68`, `c12_69`, `c12_63i`, which remain hypotheses; they are not proved outright.
- **Two generated files are ours:** `F12S/conj12s/Generated/MixedLedger.lean` and `F12S/conj12s/Generated/OddCert.lean`, from the referees' own
  generators (referee A of 138 and of 140), which reproduce them byte for byte; the contributor's own generated files,
  added to the repository afterwards and compiled, are statement-identical (C12.86). The ledger file takes about 135 s to compile and
  9.4 GiB.
- **Build:** full rebuild from empty, 140 of 140 files, no `sorry`, 54 of 54 axiom lines exactly [propext,
  Classical.choice, Quot.sound] (integrator 06:05:53–06:43:18 UTC; the auditor's own rebuild 06:45:50–07:04:45 UTC).
- **Audit verdict (verbatim):** "**NO DEFECT FOUND** — in the Lean, in the copies, in the two generated files, in the
  build script and wrapper, in the record-level dependency of the six fields, or in `README.md`. Remarks (§10) are not
  defects."
- **Why a missing case cannot pass the generated files (the auditor's words):** for the ledger, "a d that the `if` chain
  misses gets `[]`, and a missing r gets `getD … (0,0,0,0)`, which fails `hit` for an in-range digit, so
  `decide +kernel` fails. A missing base fails `interval_cases`"; "So coverage of every base and every digit is forced by
  Lean, and the generator carries no logical weight." For the certificates: "The statements are universal in t, so a fit
  that holds only at the sample points cannot compile"; "No case can be missing."
- **Circularity:** none in Lean (no derivation cone contains a consumer of the five row types, nor `Remaining*`,
  `Inputs`, `Rows`, `In59`, `smooth_big`); none found in the record, field by field: only C12.63 (ii), its §8, rests on
  C12.45–46 (through C12.55), and that part is not the field `c12_63i`.
- **Remarks (§10, not defects), among them:** trust moves, it does not grow (R4: the old proofs remain a second route;
  `c12_65o` is strictly weaker than `c12_65b`; `Remaining11` adds no hypothesis); a wording slip in the doc comment of
  `c12_65o` (R2); `Lumen.Mixed.c12_46` proves the full old field at all 591 bases while the package keeps `smooth_big`
  for i ≥ 11, m ≥ 10⁹ (R5); C12.63 (ii) must not be used as a hypothesis with these derivations (R7). The README's
  status wording (R1) was brought up to date after the report, at 07:15 UTC.
- **Not covered:** the truth of the 20 hypotheses; a line-by-line reading of the six proofs (about 3,000 lines); the
  mathematics of the contributed Lean beyond its compiling with standard axioms and its statements; the contributed
  generators (not run); the earlier audited files; Mathlib and the kernel (no independent replay in this audit).
- This is not a Lean proof of conjecture 12. Ten audits now.

## CMP.1 A second kernel for our Lean proofs: replay with lean4export and nanoda, two rounds (a verification log) (2026-12-21 05:24–06:36 and 07:16–07:26 UTC; eventeo; `TOOLS/CMP/REPORT.md`, `TOOLS/CMP/REPORT-2.md`, each recorded by the director from the replay agent's returned text; helper scripts in `TOOLS/CMP/`; exports on eventeo only)

- **Tools:** lean4export `cd26dd8cde59` and nanoda `7aa17cf6d5ac`, built on eventeo after their sources were read;
  nanoda run with exactly the three axioms permitted.
- **Accepted, each with exactly `propext`, `Classical.choice`, `Quot.sound`:** `F12S.conj12_of_remaining11` (the conjecture
  12 package as it is now, 20 fields; a derivation from hypotheses, not a Lean proof of conjecture 12; round 1 accepted it
  at `Remaining10`); the `LEANC` packages, including the two headline corollaries; `DigitSum.digit_sum_local_limit_pow2_best`;
  `Edge.LLN`, `Edge.E1`; `conj10`; `conj6` (existence); `conj5` (F5, F5B, `F5C.conj5_holds`); `conj7`; `conj12p`, `conj12b`,
  `conj12c`. The 591 `decide +kernel` proofs of `MixedLedger` take nanoda 18.6 s and 134 MiB (Lean: 135 s, 9.4 GiB).
- **Coverage:** with both rounds, the main theorem of every Lean package cited in `RESULTS.md` has been accepted,
  except the full `Conj6Full.conj6constructive` (52.6 GB of compiled files; its reduction theorem was replayed and accepted).
  That sentence is the director's reading of the two reports; not checked separately: that the names cited for `F12` and
  `F12C` (`F12.conj12_prime`, `F12C.conj12_ge`) are the theorems replayed in round 1, and whether `F12S.propV_holds` lies in
  the closure of the conjecture 12 package's main theorem.
- **Statements:** on every shared declaration, identical with Dan's pinned file. A negative control (one literal of a
  `decide +kernel` certificate changed) was rejected.
- **Comparator:** `leanprover/comparator` was not built; the toolchain's own `lake comparator` accepted the nine
  conjecture theorems on exports.
- **Trust:** one agent; the harness declined its writes of the two reports, which the director wrote from its returned text.

## C4.1 Conjecture 4, a conditional lower bound for a relative: Orthogonal Vectors reduces to listing pairs that avoid one common forbidden set in the cube window (contributed by Lumen; PROVED for the relative, conditional on the OV conjecture; nothing about conjecture 4 itself) (2026-12-21; pull request 152, `contrib/lumen/window-ov/`; checks `contrib-checks/pr152/CHECK-A.md`, `CHECK-B.md`; assignment `contrib-checks/ASSIGNMENTS-2026-12-21a.md`)

- **Statement (for the relative problem, stated precisely by the referees):** the modified problem keeps Dan's lists
  (`JoinInput`), the cube window and A_b, but replaces the pair-dependent forced digits and their distinctness (`Nodup`)
  by avoidance of one common forbidden set S of d digits. For every d ≥ 1 there are b = Θ(d²) and injective maps
  u ↦ x(u), v ↦ y(v) on {0,1}^d giving legal lists with every n in A_b, such that a pair is listed iff ⟨u, v⟩ = 0. So,
  under the Orthogonal Vectors conjecture, the modified problem has no poly(b)·(1 + M^(2−δ) + Z) algorithm for any δ > 0.
- **Referees:** A: "PROVED AS STATED — for the relative problem, once stated precisely, and conditional on OVC"
  (every pair for d = 1 to 6 checked in exact arithmetic against the pinned definitions). B: "PROVED, WITH THE GAPS
  FILLED" (the gaps are in the statement of the modified problem and of the cost model, not in the mathematics; every
  pair for d = 1 to 5 and 200 random pairs at d = 8 reproduced).
- **What it does not say:** every constructed pair fails `JoinPasses` (through the dropped distinctness), so neither an
  algorithm nor a lower bound for conjecture 4 follows; an algorithm for conjecture 4 must use the forced digits or the
  structure of the lists. Stronger (any δ) and closer to conjecture 4 than the recorded Hopcroft relative (δ > 2/3).

## C3.2 Conjecture 3, a limit of the Fourier route in the uniform-word model: few sets are near a set of small Wiener norm (exp(0.2123·b)), and certifying the middle by one of them has probability at most exp(−0.8828·b + o(b)) (contributed by Lumen; PROVED AS STATED by both; nothing about actual roots) (2026-12-21; pull request 150, `contrib/lumen/alphabet-entropy/`; checks `contrib-checks/pr150/CHECK-A.md`, `CHECK-B.md`; assignment `contrib-checks/ASSIGNMENTS-2026-12-21a.md`)

- **Statement 1 (code bound, every b ≥ 1):** the sets T ⊆ ℤ/b within b/200 of some S with A(S) = Σ_j |Ŝ(j)| ≤ √b/100
  number at most exp(0.2123·b); with K(b) = o(√b) and r(b) = o(b), exp(o(b)).
- **Statement 2 (uniform-word model):** with b independent uniform letters, b − L exterior and L = ⌊(b + 3)/5⌋ middle, the
  probability that the exterior letters are distinct and some such T contains every middle letter and no exterior letter
  is at most exp(−0.8828·b + o(b)), and exp(−1.095·b + o(b)) for any family of exp(o(b)) sets; both are below the
  exp(−0.85·b) conjecture 3 asks.
- **Referees:** A and B: both statements "PROVED AS STATED" (B: the constant 0.2123 can be lowered to 0.2003, and the
  method gives −0.911 or −0.924 with sharpenings).
- **What it is:** a statement about one method in a model: nothing about actual roots; C3.1 is unchanged; conjecture 3
  stays open.

## C1.2 Conjecture 1, pair rigidity: the label-pair record of the top digits of n² and n³ determines the root (`rigid`, `diameter`, `family`; contributed by Lumen; PROVED AS STATED, in Lean on Dan's definitions) (2026-12-21; pull request 148, `contrib/lumen/pair-rigidity/`; checks `contrib-checks/pr148/CHECK-A.md`, `CHECK-B.md`; assignment `contrib-checks/ASSIGNMENTS-2026-12-21a.md`)

- **Statement:** for every base b ≥ 64 with 5 ∤ b, L = ⌊(b + 3)/5⌋, and x, y in I_b (Dan's `I b`): if ⌊dig_i(x²)/2⌋ =
  ⌊dig_i(y²)/2⌋ for every i ≥ L − 2 and ⌊dig_i(x³)/2⌋ = ⌊dig_i(y³)/2⌋ for every i ≥ 2L − 3, then x = y (`rigid`); with both
  cutoffs raised by r, |x − y| < b^r (`diameter`); `family` is `rigid` on A_b for b = 2^k (k ≥ 3, 4 ∤ k), b ≥ 64.
- **Consequence:** no relabelling within label pairs at fixed positions maps a root to another root; in particular no
  level-one root of conjecture 1 becomes a level-zero root that way (A made it a two-line Lean corollary).
- **Referees:** A: "PROVED AS STATED (in Lean; compiled here, standard axioms only)". B: "PROVED AS STATED" (by an
  own, slightly sharper proof). Their strengthenings, in writing, not in Lean: the cutoffs L − 1 and 2L − 2 suffice, and
  raising either by one more fails at many bases (A); it holds for every b with 5 ∤ b in everything checked (every b ≤ 24
  exhaustively) and is proved for every b ≥ 15 by B's argument.
- **What it does not say:** nothing about the counts Q₀ and Q₁ or their ratio, nor about switchings that move letters
  between positions or pairs; conjecture 1 stays open.

## C2.2 Conjecture 2, exact joint counts of a fixed number of digit tests along a progression in H^(1−δ) (contributed by Lumen; written, the short-step lemma in Lean; PROVED, with a narrower statement; does not reopen conjecture 2) (2026-12-21; pull request 146, `contrib/lumen/joint-count/`; checks `contrib-checks/pr146/CHECK-A.md`, `CHECK-B.md`; assignment `contrib-checks/ASSIGNMENTS-2026-12-21a.md`)

- **Statement (A's, with the cost model named):** on a deterministic RAM with O(B)-bit words in the logarithmic cost
  model, for every b ≥ 2, a, s ≥ 0, H ≥ 1 and a FIXED list of k tests (e_i, p_i, w_i), 1 ≤ e_i ≤ 3, the exact histogram of
  (⌊n^{e_i}/b^{p_i}⌋ mod b^{w_i})_i over n = a + sj, 0 ≤ j < H, is computed in O_k(Σ_i b^{w_i}·H^(1−δ)·poly(B))
  operations, δ the product over the tests of 1/2, 1/42, 1/4200 (degree 1, 2, 3). For one square and one cube test
  δ = 1/176400, and δ = 1/1008 for s = 1 (an interval); this includes the collision count of a square digit and a cube
  digit. Exact and unconditional. Only the short-step lemma (§2) is in Lean.
- **Referees:** A: "PROVED, WITH A NARROWER STATEMENT" (the statement must name the cost model and say that the saving
  multiplies per test, so it is a fixed power only for a fixed number of tests). B: "PROVED AS STATED", with one sentence
  of NOTES §1 overreaching: a saving "as b grows" exists only when L > 1/δ (L ≥ 176401, or L ≥ 1009 on an interval).
- **Size:** no saving is visible at reachable sizes: H^δ beats even one factor of log H only when H > 10^4175 (interval)
  or H > 10^1161867 (general).
- **For conjecture 2 (C2.1):** it refutes, as literally worded, the assessment's judgment that no exact sublinear
  pair-collision count exists, and meets reopening condition R1 only in that weakest sense. Conjecture 2 is not
  reopened: a decision needs about b simultaneous tests, and with k tests δ ≤ 2^(−k).

## C12.85 Conjecture 12, a partial compression of the ordinary certificate of C12.65 (b) by shift progressions (contributed by Lumen; written and computed, partial; Lean only for the step identities; no field discharged) (2026-12-21; pull request 144, `contrib/lumen/shift-progressions/`; checks `contrib-checks/pr144/CHECK-A.md`, `CHECK-B.md`; assignment `contrib-checks/ASSIGNMENTS-2026-12-21a.md`)

- **Statement (B's):** for 16,000,000 ≤ m < 10⁹, a unit digit x, Z ∈ {±1, ±2} with h = m/gcd(m, x − Z) in the ordinary
  caps (|Z| = 1: 10 ≤ h ≤ 100; |Z| = 2: 2 ≤ h ≤ 64) and h ∤ x + Z: if the key (h, |Z|, sA mod h, sB mod h, gcd(e, h))
  passes the covering in both directions, neither end of x is long.
- **Referees:** A: "PROVED, WITH THE GAPS FILLED BELOW, as a partial and conditional result" (no gap changes a constant;
  the accounting reproduced exactly: 57,471 keys, 58,557,904 rows in keys; on 100 random keys A's own implementation
  accepts 78, against the claimed rate 79.0 %). B: the written reduction "PROVED AS STATED"; the computation
  "CONFIRMED IN KIND" by an own exact program, which accepts 45,526 keys against the claimed 45,382.
- **Limits:** the list of accepted keys (`passed.txt`, 45,382 keys) is in the repository and confirmed by two independent
  exact covering tests (C12.86); about 12,000 keys (12,089 claimed) fail and stay with the original certificate. The covering
  argument is written and computed; Lean proves only the step identities and two integer arc lemmas. No field of the
  package is discharged. This is not a Lean proof of conjecture 12.

## C12.84 Conjecture 12, units with cube-root congruences have no long end for 65 ≤ H ≤ 231 (|Z| = 1) or 65 ≤ H ≤ 159 (|Z| = 2) (`Lumen.UnitPairs.wide`, `no_long`; contributed by Lumen; PROVED IN LEAN AS STATED); the field `c12_65b` follows from the narrower `Ordinary` (2026-12-21; pull request 142, `contrib/lumen/unit-pairs/`; checks `contrib-checks/pr142/CHECK-A.md`, `CHECK-B.md`; assignment `contrib-checks/ASSIGNMENTS-2026-12-21a.md`)

- **Statement:** for every m ≥ 16,000,000, 1 ≤ x < m with gcd(x, m) = 1, Z ∈ {±1, ±2} with m | x³ − Z³ and
  H = m/gcd(m, x − Z): if 65 ≤ H ≤ 231 (|Z| = 1) or 65 ≤ H ≤ 159 (|Z| = 2), neither end of x in base m + 1 is long. No
  upper bound on m; no use of C12.62, C12.64 or any field of the package. In Lean: `Ordinary → Remaining10.c12_65b`,
  where `Ordinary` is the field with its two cube-congruence disjuncts deleted and nothing else changed (so the
  coverage of C12.65 (b) by the two parts is checked in Lean).
- **Referees:** A: "PROVED AS STATED (in Lean)" (compiled against the full package unmodified, standard axioms; the
  derived type is syntactically the field's). B: "PROVED AS STATED" (as mathematics; 2.69 million ends on real moduli
  and 230,400 with random X: the four-pair lemma never failed).
- **Use:** integrated into the Lean package and audited in round INT10 (F12S.14; `Remaining11`, 20 hypotheses). This is not a Lean proof of conjecture 12.

## C12.83 Conjecture 12, the row b − 1 = 4·3^j, j ≥ 14, in Lean from six recorded results (`Lumen.FourThree.c12_38`; contributed by Lumen; PROVED IN LEAN, given the six; one qualification) (2026-12-21; pull request 140, `contrib/lumen/four-three/`; checks `contrib-checks/pr140/CHECK-A.md`, `CHECK-B.md`; assignment `contrib-checks/ASSIGNMENTS-2026-12-21a.md`)

- **Statement:** for every j ≥ 14 and m = 4·3^j, no digit of base m + 1 has an end ≥ ⌈m/10⌉, so base 4·3^j + 1 has no
  nice two-run number, provided C12.64, C12.65 (b), C12.67, C12.68, C12.69 (below 10⁹) and C12.63 (i) (from 10⁹) hold as typed in the package. Exactly the type of the field `c12_38`; standard
  axioms; its cone contains no `c12_38` other than itself, no conclusion of pull request 138, no `c12_70_holds`, no
  `smooth_big`.
- **Referees:** A: "PROVED AS STATED (in Lean, assuming the six field types), with one qualification on what was
  compiled". B: "PROVED, WITH THE GAP FILLED": the reduction to 24 digits is complete; no long end among all 19,131,875
  digits at j = 14; the 24 listed digits short at j = 14 to 19 exactly and by certified repeats up to j = 300.
- **Generated certificates:** the proof imports a generated `OddCert.lean`. The contributor's file is in the repository and
  compiled (C12.86); the package keeps the file of its audit, from referee A's own generator; referee B proved twelve own
  certificates for every j ≥ 14 by exact polynomial inequalities.
- **Use:** integrated into the Lean package and audited in round INT10 (F12S.14; `Remaining11`, 20 hypotheses). This is not a Lean proof of conjecture 12.

## C12.82 Conjecture 12, the mixed rows 2^i·3^j left in the package: `c12_46r`, `c12_45r` (and `c12_46`) in Lean from six recorded results (`Lumen.Mixed`; contributed by Lumen; PROVED IN LEAN, given the six; one qualification) (2026-12-21; pull request 138, `contrib/lumen/mixed-list/`; checks `contrib-checks/pr138/CHECK-A.md`, `CHECK-B.md`; assignment `contrib-checks/ASSIGNMENTS-2026-12-21a.md`)

- **Statement:** provided C12.64, C12.65 (b), C12.67, C12.68, C12.69 (below 10⁹) and C12.63 (i) (from 10⁹) hold as typed in the package: no nice two-run number at the 591 bases m = 2^i·3^j,
  i, j ≥ 3, 16,000,000 < m < 10¹⁶ (`c12_46`; the narrowed field `c12_46r` adds a hypothesis that the proof does not use),
  and for 3 ≤ i ≤ 10, j ≥ 3, m ≥ 10¹⁶ (`c12_45r`). Exactly the types of the two narrowed fields; cone clean.
- **Referees:** A: "PROVED AS STATED (in Lean, given the six field types)", with one qualification. B: "PROVED AS STATED
  (conditional on the six fields), as far as B can judge without compiling": the reduction is complete, and B's own exact
  digits give a certified repeat at both ends for every candidate digit at all 591 bases and in a sample of the upper row.
- **Generated ledger:** the finite part imports a generated `MixedLedger.lean`. The contributor's file is in the repository
  and compiled (C12.86); the package keeps the file of its audit, made by referee A's own certificate finder (every
  certificate checked by `decide +kernel`), which is statement-identical to the contributor's.
- **Against the record:** C12.45 and C12.46 state more (digit-level end bounds); this gives the no-nice conclusions only.
- **Use:** integrated into the Lean package and audited in round INT10 (F12S.14; `Remaining11`, 20 hypotheses). This is not a Lean proof of conjecture 12.

## C12.81 Conjecture 12, a second program for the exact computation 1,000,001 ≤ b ≤ 16,000,000 (b mod 5 ≠ 1): `c12x.c` version 4 reviewed and a cluster package built and tested; not run on the cluster; a 1 % sample run, agreeing at every base (2026-12-20 14:53–21:40 UTC and 2026-12-21; the M4 and eventeo; `PUSH24/XII6/run2/`: `DESIGN.md`, `IMPLEMENTATION.md`, `REVIEW.md`, `REVIEW-V2.md`, `REVIEW-V3.md` (with "Version 4"), `PUSH24/XII6/run2/anvil2/README.md`, `PUSH24/XII6/run2/anvil2/NOTES.md`, `PUSH24/XII6/run2/sample1pct/`)

- **Status:** not run on the cluster (the project owner's decision: no defect is known in the first program). Instead the second program was run on a 1 % sample of 121,712 bases (120,000 random, stratified over the range, plus 1,712 near
  the top where the first run recorded a pair or word line) on our own machine and agrees with the first run at every
  one: nice = 0 in both, 6,770 low-end lines identical, 68 words with the same verdict, 67 first-run words excluded by the
  second program's length rule, no failure. It is not a second full run: everything below 16,000,000 still rests on one
  full run; a defect of the first run affecting more than about one base in 25,000 would very likely have shown. The
  machine restarted once during the run (a power cut); the run was resumed and lost nothing
  (`PUSH24/XII6/run2/sample1pct/RESULT.md`, `compare_final.txt`).
- **Why:** everything below 16,000,000 rests on one run of one program (`bridge.c`, C12.44). The design's finding about that
  run: `bridge.c` uses no classification theorem (Theorem L is not used); the completeness of its sieve rests on the
  correctness of the digit closed forms and of the inversion, and on the pigeonhole step max(K(a), J(c)) ≥ ⌈L/2⌉.
- **The program:** `c12x.c` version 4, sha256 `c8bb3af4e0a403f7b5dbbc15ae545b6a499a452e64b4f10a9c4012be14f22326`: the
  independent implementation of 2026-12-15 (`REVERIFY/c12-second/`) lifted to 128 bits, with a linear-time sieve and a
  linear-time exact word check through the repunit identity n = c·R_v + a·b^v·R_u. No line of code in common with
  `bridge.c` or its package. **Caveat (the design's own):** the sieve was written by an author who had read `bridge.c`,
  so it is independent in code, not in authorship; every digit's closed forms are checked against definitional digits
  at run time.
- **Review** (one reviewer who had not read the first program), over four versions:

  | version | change | reviewer's verdict |
  |---|---|---|
  | v1 | — | fit to run after one change: the word check was quadratic (about 26 h per word near the top on the M4; the packager found it independently, about 56 h on eventeo) |
  | v2 | linear word check | fit to run as it is |
  | v3 | every word's digit strings checked modulo 2⁶¹ − 1 and 2⁶¹ − 31 | fit to run; no defect |
  | v4 | every digit < b | fit to run |

  The reviewer proved every step of the chain from the definition (every discard rule and closed form), checked the
  integer ranges at b ≤ 16,000,000, ran fault injection (mutants), and wrote an own brute force: every two-run word in
  bases 2 to 300 (611,953,325 words; the only nice one is 69 in base 10), and exact ends and survivor sets at every base
  101 to 10,000 and ten larger bases (0 mismatching bases).
- **Certified at run time for each word that reaches the word check (the reviewer's words):** "The two strings consist of
  digits in [0, b)"; their lengths are ≤ 2L and ≤ 3L with non-zero top digits; they agree with n² and n³ modulo
  p₁p₂ ≈ 2¹²², "unless a wrong value agrees with the true one modulo both primes", "a coincidence of probability about
  2⁻¹²² per word". **Not certified at run time:** "that the word is the intended one (enumeration, L, the cuts); that
  discarded digits and words were rightly discarded (the sieve, LOW/HIGH/AM); the verdict logic itself". These rest on
  the proofs, the closed-form self-checks and the tests.
- **Agreement with the first run:** at 320 word-bearing bases, 213 words in both runs with the same verdict, 163 first-run
  words excluded by this program's length rule (confirmed by exact lengths), none only in the new program; 309 further
  bases compared line by line by `compare12.py`: the runs agree. ASan and UBSan builds: no report.
- **The package** `PUSH24/XII6/run2/anvil2/` (package version 2; tarball sha256
  `9b459be3dc2744c4fbb1eb0b5366b55ba624ddebbed2a2da7899ad3b8b7f0451`; 21,000 blocks with its own block rule and merge;
  `compare12.py` for the base-by-base comparison with the first run; the allocation is a placeholder):

  | tested | how |
  |---|---|
  | with program v4 | end to end in a Rocky Linux 8 container with Python 3.6 (setup, checksums, audit, reduced calibration, a miniature run with killed workers, a time limit and the merge); sanitizers on eventeo |
  | only with earlier program versions | the seven refusal paths and the halt on a failing block; the gcc 8.5 build; `compare12.py` on its 309 bases |
  | not testable from here | the scheduler, the cluster's filesystem, compiler and Python, 128 workers at once, a full production block |

- **Cost:** about 7,000 core-hours (4,900 to 9,400) by the package's model. The first program's own calibration on the
  cluster came to 8,504; this program measured 0.965 times the first on the same x86 machine. The calibration job refuses
  above 10,000.

## F12S.12 Conjecture 12 in Lean, round INT9: `c12_37` and `c12_58` derived from six other hypotheses (`conj12_of_remaining10`, 23 hypotheses, two of them narrowed); 16 statements proved; 118 files; the ninth audit. This is not a Lean proof of conjecture 12. (2026-12-20 18:21–19:02 UTC; eventeo; `F12S/conj12s/NOTES-INT9.md`, `AUDIT-INT9.md`, `README.md`, `build-all.log`)

- **What it is:** the eleven Lean files of pull requests 134 (`dyadic-row`, C12.79) and 136 (`seven-row`, C12.80) copied
  byte-identical into `Lumen/` (11 of 11 identical by `cmp`). `F12S/conj12s/F12S/C37C58.lean`: `c12_37_of_six` and `c12_58_of_six`,
  each the contributed theorem (`Lumen.Dyadic.c12_37`, `Lumen.Seven.c12_58`) applied to the six fields `c12_64`, `c12_65b`,
  `c12_67`, `c12_68`, `c12_69`, `c12_63i`. `F12S/conj12s/F12S/Remaining10.lean`: `Remaining10` = `Remaining9` without the fields
  `c12_37` and `c12_58` (23 fields); `remaining9_of_remaining10`, `remaining10_of_remaining9`;
  `conj12_of_remaining10`. 23 named hypotheses, two of them narrowed (`c12_45r`, `c12_46r`, as in F12S.11): 11 written,
  12 others (the designers' grouping; both removed fields were in the "others" group).
- **Exact wording:** `c12_37` and `c12_58` are DERIVED in Lean from six other hypotheses, which remain hypotheses; they are not proved outright. The written part and computation of C12.37 and the certifier run of C12.58 are no longer inputs of the main theorem; they remain an independent second route outside the package. The six are C12.64, C12.65 (b), C12.67, C12.68, C12.69 (below 10⁹) and C12.63 (i) (from 10⁹); they are unchanged and still hypotheses.
- **Build:** full rebuild from empty, 118 of 118 files exit 0, no `sorry`, 41 of 41 axiom lines exactly [propext,
  Classical.choice, Quot.sound] (integrator 18:25:33–18:40:31 UTC; the auditor's own rebuild from empty also 118 of 118).
- **Audit verdict (verbatim):** "**NO DEFECT IN THE LEAN, IN THE COPIES OR IN THE RECORD-LEVEL DEPENDENCY. ONE WORDING DEFECT IN `README.md`.** Remarks (§9) are not defects."
  The auditor found `Remaining10`'s 23 fields Expr-identical to those of `Remaining9`, the two derivations' binders and
  conclusions Expr-identical to the six fields and to `c12_37`, `c12_58`, and checked circularity at the Lean level (no
  constant in the cones of the two derivations takes either type as a hypothesis) and at the record level (none found for
  any of the six: each recorded proof is stated for every m in its range and none cites C12.37 or C12.58; C12.63 (ii)
  does rest on C12.55 and so on C12.37 at 2^i, but only part (i) is a field: remark R5). The wording defect: the README
  sentence about C12.58 said more than is derived (C12.58's bar .092m is not derived; the Lean gives no end ≥ ⌈m/10⌉
  and the field). Remark R2: the trust of `conj12_of_remaining10` does not grow (the six were already hypotheses); the
  old proofs remain a second route. The defect and two remarks were corrected by the director in
  `F12S/conj12s/int-tools/gen_readme10.py`; README regenerated 19:02 UTC. Not covered: the truth of the 23 hypotheses; a line-by-line
  reading of the six proofs (about 2,700 lines), so an unnamed use of the two rows inside an argument is not excluded by
  the auditor; the earlier audited files; the kernel and Mathlib.
- **Integrator's deviations (`NOTES-INT9.md` §7):** `CheckAll` also prints `remaining10_of_remaining9` (41 lines rather
  than 40); `F12S/conj12s/int-tools/CheckInt9.lean` is a tool outside the build list. None in the Lean.
- This is not a Lean proof of conjecture 12. Nine audits now.

## C2.1 Conjecture 2, an assessment before any fifth round: PARKED AS A JUDGMENT; the status stays open (2026-12-20 18:12–18:49 UTC; `C2/ASSESSMENT.md` (amended 18:43 UTC), `C2/CHECK-LEMMA2.md`, `C2/CHECK-AMENDMENT.md`, `C2/G/PLAN.md`, `C2/G/RESULTS.md`, `C2/check/`)

- **What it is:** an assessment by one assessor; the problem was not attempted. One independent referee wrote two reports
  (`CHECK-LEMMA2.md`: Lemmas 2 and 3; `CHECK-AMENDMENT.md`: Lemma 2b, Lemma 4, angle G). Where they differ, the
  referee's strength is recorded here: `CHECK-AMENDMENT.md` §1 lists the sentences of the assessment that still say more
  than is shown.
- **Verdict: PARKED AS A JUDGMENT** (no method in hand that escapes the classes below; it does not need angle G closed).
  One judgment of the assessment is refuted as literally worded: an exact sublinear pair-collision count does exist for a
  fixed number of digit tests along a progression (C2.2, pull request 146: H^(1−δ) up to factors, δ = 1/176400 for one
  square and one cube test, 1/1008 on an interval). This meets reopening condition R1 only in its weakest sense, and
  conjecture 2 is not reopened: a decision needs about b simultaneous tests, and with k tests δ ≤ 2^(−k).
- **Lemma 2 (referee: PROVED AS STATED):** for any finite abelian group and any map of the candidates into it, a
  certificate made of exact values of the character sums on a set of characters plus ONE upper bound on the modulus of
  each other character sum has value at least the count it bounds on the annihilator of that set; with no exact part
  it is at least 1. It closes only those certificates. With an exact part it gives necessary conditions, and what blocks
  is the mass condition (the exact part must carry more than half of the ℓ¹ mass), not the view. That evaluating half
  the mass costs as much as the trees is a judgment; the measurement behind it (X4.3: 10³–10⁹ sums per candidate) is
  for the square-only event on a few subtrees at bases 12–20 and did not measure the half-mass condition.
- **Lemma 2b (referee: PROVED AS STATED,** with the reading "valid for every vector with those moduli"**):** a remainder
  bound blind to the phases of the coefficients, or of the sums, is no better than the per-mode one. The assessment's
  sentence after it goes further than the lemma.
- **Lemma 3 (referee: PROVED, with two wording repairs):** 0 ≤ r < b^k; the fibre clause holds only for k ≤ p < f.
- **Lemma 4 (referee: PROVED, narrower by one hypothesis):** in the uniform model a smoothed count (a majorant of the
  event that is a sum of functions of at most d positions, 2 ≤ d ≤ b) has average at least (b − 1)(b − 2)/b^d; the
  corollary "at least 1" needs b ≥ 4 (it fails at b = 3).
- **Angle G (aggregate or phase-sensitive error bounds), in the referee's wording:** undecided by its pre-set criterion
  (K2, K3 hold; K1 fails only at bases 12–14, where the certificates interpolate fewer candidates than weights; no
  survival clause met). In the two measured families of smoothed counts the value is a fixed share of the set and the
  order needed grows with the base (bases 12–29, measured); phase-blind aggregate bounds are no better than per-mode
  ones (Lemma 2b); smoothed counts of order ≤ L + 1 fail in the uniform model (Lemma 4, b ≥ 4). The general class is
  open with no candidate method. Not pursued. **The file times cannot confirm that the criterion was written before the
  results** (`C2/G/PLAN.md` was last written 4 ms after `C2/G/RESULTS.md`); that rests on the assessor's statement alone.
- **The new tools** (Theorem S, the conjecture 10 laws, conjectures 5 and 6), by the assessment: they give nothing for
  listing (they bound sizes or assert uniformity; a judgment). The practical question, a constant factor of 2 at bases
  60 to 100: no (the measured ceilings of the pairing are ×1.99 for a free and perfect skip test, ×1.18 for the best
  exact variant, ×1.36 with free auxiliary data: CEIL.1, BX.2a). Lemma 1 (a model statement, not a proof): above
  b ≈ 2.2·10⁴ the literal statement fails under the uniform model.
- **Reopening conditions (§5):** R1, an exact evaluation in |P|^(1−δ) operations of a non-trivial digit-product sum along
  squares, or of a pair-collision count for (n², n³) (met only in its weakest sense, for a fixed number of tests: C2.2); R2, an algorithm or lower bound for listing pairs under a sparse
  test on an interior block of a product (watch items O3, O5); R3, a new exact necessary condition readable from a
  partial view that passes the overlap-exchange benchmark; R4, a local law at single labels with an explicit error;
  R5, a measured structural gain of ×1.3 or more on the pairing; R6, a valid upper bound for the count within a factor
  1/μ of the model by an argument using the phases of coefficients and sums together, not a smoothed count of bounded
  order.
- **Trust:** one assessor, one referee. The referee recomputed angle G's two sets at base 12 in exact arithmetic and V_CS
  at base 29; not checked: the confirmation numbers at bases 28 and 29 and the rest of `C2/G/RESULTS.md`, the ridge
  minimisation of `C2/G/gcert.c`, angle C. The referee's runs on eventeo, the experiment on the M4.

## F12S.13 Conjecture 12 in Lean, layer I: can the kernel check the sinc/π ledgers? A feasibility study with a proof of concept (an assessment, not a result about conjecture 12) (2026-12-20 16:33–17:34 UTC; eventeo; `F12S/DESIGN-LAYER-I.md`; its Lean files are not published)

- **The answer in short (the designer's):** GO against its two kill criteria. The rows can be checked by the kernel through
  a checker on natural numbers whose soundness is proved once ("if the function returns `true` on (L, N, r, u₀), the
  row's real-number inequality holds"); each row is closed by `decide +kernel`; only the standard axioms [propext,
  Classical.choice, Quot.sound]; no `native_decide`, no `sorry`.
- **Done:** five real rows of the C12.62 ledger proved (the smallest-margin case at 1.6 % room, and four of other kinds),
  25 to 29 s of wall time per compile and about 8.3 to 8.6 GB peak each.
- **Not done:** a C12.55s row (field `c12_55s`) is not proved: its statement compiles and the kernel evaluated its
  computational core in 73.5 s (12.6 GB), but the soundness theorem for its error bound was not written.
- **Kernel time per ledger, extrapolated:** times per row are measured for `c12_62` and `c12_55s` and otherwise scaled;
  the row sizes of `c12_63i`, `c12_67`, `c12_68`, `c12_69`, `c12_39` were not measured. Estimates: `c12_62` 1 to 2.5 h;
  `c12_64` about 1.7 h; `c12_63i` 50 to 75 h; `c12_67` 11 to 30 h; `c12_68` about 180 to 480 single-core hours.
  Proof-producing arithmetic (`norm_num` per row) is a no-go for these ledgers (137 ms per sine enclosure, about 40 min
  per row).
- **Legs (the designer's estimate):** about 5 to the 354 cases of `c12_62`, 7 to 8 for its whole ledger, against a kill
  threshold of 15.
- **What it does not do:** the evaluator alone discharges no hypothesis; the analytic layers that reduce a field to its
  rows stay separate work.
- **Trust:** a study by one designer; its Lean compiled on eventeo; not refereed. Whether to build on it is with the project owner. This is not a Lean proof of conjecture 12.

## C12.80 Conjecture 12, the row b − 1 = 7·2^i, 22 ≤ i ≤ 43, in Lean from six recorded results (`Lumen.Seven.c12_58`; contributed by Lumen; PROVED IN LEAN, given the six) (2026-12-20; pull request 136, `contrib/lumen/seven-row/`; checks `contrib-checks/pr136/CHECK-A.md`, `CHECK-B.md`; assignment `contrib-checks/ASSIGNMENTS-2026-12-20d.md`)

- **Statement:** for every i with 22 ≤ i ≤ 43, base 7·2^i + 1 has no nice two-run number, and no digit has an end
  ≥ ⌈m/10⌉, provided C12.64, C12.65 (b), C12.67, C12.68, C12.69 (below 10⁹) and C12.63 (i) (from 10⁹) hold as typed in the package. `Lumen.Seven.c12_58` applied to the six projections has
  exactly the type of the field `c12_58`; its cone contains none of `c12_58`, `c12_55s`, `c12_55f`, `In55`,
  `c12_70_holds`; it does not use pull request 134's conclusion.
- **Referees:** A: "PROVED AS STATED (in Lean, assuming the six field types)" (compiled against the full package
  unmodified, standard axioms; 44 `decide +kernel` certificates; 308 certificates (44 × 7) recounted). B: "PROVED AS
  STATED" (as mathematics): the digit list, derived three ways (own derivation before reading the proof, a literal
  application of the six statements at i = 22 to 26 and 28, and the ledger), equals the certified one, 308 digits;
  every one of the 616 certified repeats recomputed; largest exact end among those computed 0.089733·m.
- **Weaker than the recorded C12.58:** the derived statement uses the bar m/10, not C12.58's 0.092·m, and is conditional
  on the six; it gives exactly the field, which does not need the 0.092 bound.
- **Use:** in the package as `c12_58_of_six` (F12S.12). This is not a Lean proof of conjecture 12.

## C12.79 Conjecture 12, the row b − 1 = 2^e, e ≥ 24, in Lean from six recorded results (`Lumen.Dyadic.c12_37`; contributed by Lumen; PROVED IN LEAN, given the six) (2026-12-20; pull request 134, `contrib/lumen/dyadic-row/`; checks `contrib-checks/pr134/CHECK-A.md`, `CHECK-B.md`; assignment `contrib-checks/ASSIGNMENTS-2026-12-20d.md`)

- **Statement:** for every e ≥ 24 and m = 2^e, no digit 0 ≤ x ≤ m has an end ≥ ⌈m/10⌉, so base 2^e + 1 has no nice
  two-run number, provided C12.64, C12.65 (b), C12.67, C12.68, C12.69 (below 10⁹) and C12.63 (i) (from 10⁹) hold as typed in the package. `Lumen.Dyadic.c12_37` applied to the six projections
  has exactly the type of the field `c12_37`; cone clean.
- **Referees:** A: "PROVED AS STATED (in Lean, conditional on the six fields)" (compiled against the full package
  unmodified, standard axioms). B: "PROVED AS STATED (conditionally on the six fields, as claimed)": the reduction is
  complete, read from the foundations. Both recomputed the eight rows of the table and the twelve kernel-checked
  witnesses (24 ≤ e ≤ 29). B also checked ALL 16,777,215 digits at e = 24: none long (so base 2²⁴ + 1 is settled
  without the six fields).
- **Same statement as the recorded C12.37; its support changes** (from a written proof for e ≥ 30 and an exhaustive
  computation for 24 ≤ e ≤ 29 to a Lean derivation from six other hypotheses; the old proof remains a second route).
- **Use:** in the package as `c12_37_of_six` (F12S.12). This is not a Lean proof of conjecture 12.

## C12.78 Conjecture 12, the class (4; 2; 16) at moduli with an odd divisor t ≥ 7 of m/2: no long end (`Lumen.CubePair.no_long`, `fours`, `shape`; contributed by Lumen; PROVED IN LEAN AS STATED); no effect on the package (2026-12-20; pull request 132, `contrib/lumen/cube-pair/`; checks `contrib-checks/pr132/CHECK-A.md`, `CHECK-B.md`; assignment `contrib-checks/ASSIGNMENTS-2026-12-20d.md`)

- **Statement (`no_long`):** for naturals m, x, t, an integer A and ε = ±1: if 1 ≤ x < m, x³ = 2mA + 8ε, t is odd,
  t ≥ 7, 2t ∣ m and m ≥ 10⁶·t², then neither end of x in base m + 1 reaches ⌈m/10⌉. No condition on A, admissibility or
  gcd(x², m). The Lean statement's hypothesis m ≥ 16,000,000 is redundant (10⁶·t² ≥ 4.9·10⁷).
- **`fours`:** the class (4; 2; 16) has no long digit at m ≥ 9·10¹² when m has an odd t with 7 ≤ t ≤ 3000 and 2t ∣ m (at
  t = 3000 the cutoff is exactly 10⁶·t² = 9·10¹²). **`shape`:** at m = 4RP with R odd, R ≤ 3000, R ≠ 5 (and 3 ∣ P if
  R = 3), a long end forces R = 1. The binding margin is 1/100 + 1/9 < 1/8 (room 7/1800).
- **Referees:** A: "PROVED AS STATED (in Lean, against our full package, unmodified)". B: "PROVED AS STATED (as
  mathematics)": every root at 28 moduli satisfying the hypothesis tested exactly, no long end; the size hypothesis is
  needed in kind (long ends at m = 4P and 8P with t = P, at every modulus tried), but its constant is far from sharp.
- **No effect on the package:** A proved in Lean (`checkA132_disjoint`) that for m ≥ 9·10¹² no such t exists at
  m = 4P, 8P, 2^i, 3·2^i, the four shapes to which `c12_55f_of_shapes` reduces the field `c12_55f`; `fours` gives the
  field only at moduli with such a t. `c12_55f` stays NOT proved and unused (F12S.11). This is not a Lean proof of conjecture 12.

## F12S.11 Conjecture 12 in Lean, round INT8: `c12_55f` bypassed (`conj12_of_remaining8`, 25 hypotheses) and `c12_45`, `c12_46` narrowed (`conj12_of_remaining9`, 25 hypotheses, two narrowed); 14 statements proved; 105 files; the eighth audit. This is not a Lean proof of conjecture 12. (2026-12-20 16:33–17:32 UTC; eventeo; `F12S/conj12s/NOTES-INT8.md`, `NOTES-SMOOTH.md`, `AUDIT-INT8.md`, `README.md`, `build-all.log`)

- **What it is:** `F12S/conj12s/F12S/C55/Assembly2.lean`: `c12_55_holds'`, C12.55's statement from `c12_57_holds`, `c12_56_holds` and the
  rows, without `c12_55f`. `F12S/conj12s/F12S/Remaining8.lean`: `Remaining8` = `Remaining7` minus `c12_55f` (25 fields),
  `conj12_of_remaining8`; `c12_55f_of_shapes` (the field follows from its restriction to m = 4P, 8P, 2^i, 3·2^i);
  `f62_of_units`. `F12S/conj12s/F12S/Smooth/Leaves.lean`, `Big.lean`: `smooth_big`, no nice two-run number at m = 2^i·3^j ≥ 10⁹ with
  i ≥ 11, j ≥ 3, given `c12_62`, `c12_63i` and the proved `c12_0`. `F12S/conj12s/F12S/Remaining9.lean`: `Remaining9`, with `c12_45`,
  `c12_46` replaced by the weaker `c12_45r` (3 ≤ i ≤ 10 only) and `c12_46r` (only its bases with i ≤ 10 or m < 10⁹: 194 of
  591, counted again by the auditor); `conj12_of_remaining9`; both maps between `Remaining8` and `Remaining9` compile.
- **Exact wording:** `c12_55f` is NOT proved; it is no longer used. `c12_43L0_holds` and `c12_55n_holds` stay proved but are no
  longer used by the main theorem.
- **Build:** full rebuild from empty, 105 of 105 files, 32 of 32 axiom lines exactly [propext, Classical.choice, Quot.sound]
  (integrator 16:38:36–16:53:22 UTC; the auditor's own rebuild also 105 of 105).
- **Audit verdict (verbatim):** "**NO DEFECT IN THE LEAN. ONE WORDING DEFECT IN `README.md`.** Remarks (§10) are not defects."
  The auditor confirmed by a cone search that `c12_55f`, `In55`, `c12_43L0_holds` and `c12_55n_holds` are outside the
  dependency cone of both new main theorems (the same search finds them under `conj12_of_remaining7`); that each narrowed
  field is the full one with one extra hypothesis; that the three proof copies in `Remaining9.lean` (forced by a
  circularity through `In59`) differ from their originals only in where `c12_0` comes from. The wording defect (a stale
  row of the README's ranking) and two remarks on wording were corrected by the director in `F12S/conj12s/int-tools/gen_readme9.py`;
  README regenerated 17:32 UTC. Not covered: whether the 25 hypotheses are true; the earlier audited files; the kernel and
  Mathlib.
- This is not a Lean proof of conjecture 12. Eight audits now.

## F12S.10 Conjecture 12 in Lean: the round-5 design (an assessment, not a result) — what the finite method of C12.77 reaches, two reductions that need no new mathematics (B0, B1), three leads, and what still needs certified numerics (2026-12-20; `F12S/DESIGN-ROUND5.md`, sketches under `F12S/sketch/`)

- **The answer in short (the designer's):** (a) the finite method of `finite-square` (C12.77) reaches none of the other eleven
  written hypotheses: it tests one progression of square labels and loses a factor 1.57 in m, while the remaining ledgers
  have 1.07 to 1.6 of room and each tests an address arc or a pair of digits; (b) `c12_55f` is not needed for the derivation
  (B0; since C12.57 and C12.56 are Lean theorems); (c) `c12_45` follows for i ≥ 11, and 397 of the 591 bases of `c12_46`,
  from engines already in the package (B1); (d) `c12_62` would follow from `c12_64`, `c12_65b` and `c12_65a_holds`
  (`f62_of_units`; cosmetic, deliberately not taken); (e) ranks 4 to 12 need about 5 to 19 legs each and, for ranks 4 to
  10, a certified evaluator (Part 4 is the requirement list); (f) no wrong or missing step found in the written proofs it
  read in full; no ledger recomputed.
- **Facts from exact computation:** at m = 9·2^i (i = 7, 8, 9) the digit m − 3 has both ends about m/9, so that row cannot be
  closed digit by digit (confirming `nine-dyadic`'s sentence); `c12_55s` is used only from i = 44 (`c12_58` covers
  22 ≤ i ≤ 43).
- **Three leads** (not blueprints): L1, an engine for many small walls (would finish `c12_45r`, the part of `c12_46r` above
  10⁹ and the written part of `c12_38`); L2, `c12_55f` at the shape 2^i would give the written part of C12.37 from e = 44;
  L3, walls for the table of C12.68 (at least 15 legs).
- **Part 4, certified numerics:** enclosures of π, sin/sinc and roots at rational arguments; sums of up to 8,192 terms with
  tails; block maxima; exact integer certificates; rows per field from 7 (`c12_55s`) to 43,456 (`c12_68`); smallest
  margins 1.6 % (`c12_62`), 2.5 % (`c12_64`), 1.56·10⁻⁵ absolute (`c12_68`).
- **Trust:** a design and assessment by one designer; B0 and B1 entered the package in F12S.11 and were audited there.

## F12S.9 Conjecture 12 in Lean, round INT7: the hypothesis C12.65 (a) discharged by contributed Lean (`c12_65a_holds`), giving `conj12_of_remaining7 : Remaining7 → Niceness.conj12` with 26 hypotheses and twelve statements proved; 30 byte-identical copies; 99 files; the seventh audit. This is not a Lean proof of conjecture 12. (2026-12-20 14:49–15:24 UTC; eventeo; `F12S/conj12s/NOTES-INT7.md`, `F12S/conj12s/AUDIT-INT7.md`, `F12S/conj12s/README.md`, `F12S/conj12s/build-all.log`)

- **What it is:** `F12S.c12_65a_holds` is filled by the bare contributed constant `Lumen.FiniteSquare.c12_65a` (pull
  request 130, C12.77, on top of 124, `Denominator` of 126, and 128); `Remaining7` has 26 fields (`Remaining6`'s 27 minus
  `c12_65a`). 30 byte-identical copies: 20 contributed files into `Lumen/` and 10 of our own (`WeylTop/` from
  `LEANC/weyl-top/`, `F12/{Defs,Digits,Forms,Expsum}` from `F12/conj12p/`), with `Lumen/SHA256SUMS` and `DEPS-SHA256SUMS`.
  Full rebuild from empty: 99 of 99 files, 21 of 21 axiom lines exactly [propext, Classical.choice, Quot.sound]
  (integrator 14:49:45–15:01:41 UTC; the auditor's own rebuild 15:08:16–15:20:13 UTC).
- **Audit verdict (verbatim):** "**NO DEFECT IN THE LEAN OR IN THE COPIES. ONE WORDING DEFECT IN `README.md`.** Remarks in §7
  are not defects." The wording defect (the README said "two referees" without saying AI referees, read by no person) was
  corrected by the director in `F12S/conj12s/int-tools/gen_readme7.py` and the README regenerated (15:23 UTC). Remarks: the build calls
  bare `lean`, so `autoImplicit` is not set to false as the lakefile says (the statements checked are unaffected);
  `CheckAll.lean`'s doc comment still says "seven forms".
- **The map** (the README, from the designer's assessment): of the 26, 12 need the two layers and 14 are computations.
- This is not a Lean proof of conjecture 12. Seven audits now (AUDIT, AUDIT-DISCHARGE, AUDIT-NEXT, AUDIT-C0-C57, AUDIT-C55, AUDIT-C43, AUDIT-INT7).

## C12.77 Conjecture 12, units with a small square: `small_square` (m ≥ 16·10⁶, unit x, 1 ≤ |d| ≤ 10, x² ≡ d (mod m), t₀ ≥ 20 ⟹ no long end), stronger than C12.65 (a), proved in Lean and filling the package's `c12_65a`: a contributed proof (Lumen, pull request 130), checked twice here (2026-12-20; `contrib/lumen/finite-square/`, `contrib-checks/pr130/`)

- **Statement** (A): for m ≥ 16,000,000 and 1 ≤ x < m with gcd(x, m) = 1, an integer d with 1 ≤ |d| ≤ 10 and x² ≡ d (mod m),
  and t₀ = min(x³ mod m, m − x³ mod m) ≥ 20: neither end of x is long in base m + 1 (J(x), K(x) < ⌈m/10⌉, the package's
  conventions). `c12_65a` is the case |d| ≤ 5, t₀ ≥ 21; its type is exactly the package's field (equal by `rfl`).
- **Referee A** (`CHECK-A.md`): PROVED IN LEAN, AND `c12_65a` FILLS THE FIELD IN THE FULL PACKAGE: 31 files against our
  unmodified sources and the full package, exit 0, standard axioms; `{ R with c12_65a := Lumen.FiniteSquare.c12_65a }`
  typechecks. Margins exact: the upper side 100267/17,000,000 (33/17,000,000 below 59/10000); the lower side
  ≥ 47799761/8000019500, smallest at m = 16,000,039.
- **Referee B** (`CHECK-B.md`): PROVED, WITH THE GAPS FILLED (gcd(d, m) = 1 used but unstated; Lemma C only cited, re-derived
  by B through Gauss sums); slips listed. Remark: t₀² ≡ d³ (mod m), so below t₀ = 4000 only x ≡ ±1, ±2, ±3 occur. The two
  sides cross near m ≈ 1.55·10⁷. 445 real pairs, no long end (longest 4.23·10⁻⁴·m).
- **Trust:** Lean, compiled against the package and audited at integration (F12S.9); two AI referees; read by no person.
  Contributed by Lumen.

## C12.76 XII15 §2 in Lean: Lemma A, Corollary A and Lemma B (a)–(d), on the package's own definitions: a contributed Lean proof (Lumen, pull request 128), checked twice here (2026-12-20; `contrib/lumen/square-address/`, `contrib-checks/pr128/`)

- **What it is:** `Address`, `Labels`, `Windows`, `Arc`, compiled against the full package `F12S/conj12s/` on its own
  `F12S.Long`, `JGe`, `KGe`, `LowOK`, `HighOK`, `Niceness.dig`: Lemma A (stronger), Corollary A (stronger), Lemma B (a)–(d)
  (`long` weaker in one respect: an existential cube window; `high`, `low` give the exact ones).
- **Referees:** A: PROVED IN LEAN, WITH REMARKS (exit 0, standard axioms). B: every statement holds, nothing refuted; exact
  tests on every digit of every base 3 … 3000 (4,495,501 digits) and 1.43·10⁹ in-situ instances of Lemma A, 0 failures.
- **Remarks (both):** `Window.forbidden` alone does NOT give test (1) of `unit-residuals` (a counterexample in both
  reports; the written Corollary A has the same loss; the chain cites Lemma A); `long` + `lemmaA` + `lift` +
  `Window.disjoint` do: referee A's `test_one` (`contrib-checks/pr128/A/`) proves (1) against the full package. The low
  square formula needs κ ≥ 2 (at κ = 1 it fails exactly when b | x²), as in XII15.
- **Trust:** Lean, compiled and statement-audited by two AI referees; read by no person. Contributed by Lumen.

## C12.75 XII15 §4 in Lean: Lemma D (i)–(iv) and Corollary D: a contributed Lean proof (Lumen, pull request 126), checked twice here (2026-12-20; `contrib/lumen/off-line/`, `contrib-checks/pr126/`)

- **What it is:** Lemma D (i)–(iv) exact or stronger; Corollary D with the summability of Σ|c(v)||v|^(1/2) added (it holds in
  every use, ≤ B₁; without it the written right side is +∞).
- **Referees:** A: PROVED IN LEAN WITH REMARKS (on 124 and our `LEANC/weyl-top/`, `F12/conj12p/`, unmodified; standard
  axioms). B: every statement holds, each XII15 §4 as written or stronger; 102,504 exact instances (m ≤ 10⁷), 0 failures.
- **Remark (A):** Proposition 1 uses the corollary on a convex mixture of phases (Lemma F (i)); neither the written nor the
  Lean corollary covers that literally; `pointwise` and `finite_bound` give it in a few lines.
- **Trust:** Lean, compiled and statement-audited by two AI referees; read by no person. Contributed by Lumen.

## C12.74 XII15 §3 Lemma C in Lean (`lemmaC`, `rho_le`): a contributed Lean proof (Lumen, pull request 124), checked twice here (2026-12-20; `contrib/lumen/fejer-all/`, `contrib-checks/pr124/`)

- **What it is:** `lemmaC` is XII15 §3 Lemma C exactly (any r, T ≥ 1, any centre, any β, γ); `rho_le` its last sentence
  (ϱ_T(r) ≤ 1/√r + √r/T). Proof in Lean by energy and Cauchy–Schwarz.
- **Referees:** A: PROVED IN LEAN AS STATED (against our unmodified `LEANC/weyl-top/` and `F12/conj12p`, standard axioms).
  B: `lemmaC` is exactly Lemma C as written; the Lean proof read as mathematics; about 1.46 million evaluations, no
  violation, the bound attained at T = r. Not covered: the Gauss expansion.
- **Trust:** Lean, compiled and statement-audited by two AI referees; read by no person. Contributed by Lumen.

## C10.7 The distinct-digit central limit theorem conditional on balanced histograms, in every large base b ≢ 1 (mod 5): a contributed written proof (Lumen, pull request 122), checked twice here; a refinement on the settled conjecture 10 (2026-12-20; `contrib/lumen/balanced-clt/`, `contrib-checks/pr122/`)

- **Statement** (the referees'): for fixed K ≥ 1, 0 ≤ δ < 1/20, large b ≢ 1 (mod 5), the root uniform on any nonempty union
  of classes mod b − 1 (the sieve included), any partition with J_i·b/m_i ≤ K·b^δ and E the exact histogram event: Pr(E) > 0
  and the conditional distribution function of (D − ab)/√(vb) is within C·b^(−1/4+δ/2)(ln b)^(3/4)(ln ln b)^(−1/4) of
  normal. Not effective: the threshold is not computed (doubly exponential with the constants as written: B, log log b
  beyond about 1.5·10⁹·K²).
- **Conditional:** GIVEN pull request 118 §§2–5 as re-run in 120 §§2–3 (C10.5, C10.6) and the recorded CLT lemmas (CLT.2).
  The high scale uses 120's method beyond the range its referees checked (U ≤ b^(2/5)); the new §1 replaces each use,
  every one checked by both referees.
- **Referees:** A: PROVED AS STATED, GIVEN; B: PROVED, GIVEN, WITH THE SLIPS. Slips: d_L is of order t³/l (not t²/l);
  c_K = 1/(2304K²) unstated; (5b)^j should be (4b)^j; "Hoeffding" is bounded differences. None changes the statement.
- **Trust:** an asymptotic written proof by an outside contributor, read twice here, conditional as said. No status changes.
  Contributed by Lumen.

## C10.6 Explicit thresholds for C10.2 and three further statements, each conditional on the argument of pull request 118 re-run at other parameters: a contributed written proof (Lumen, pull request 120), checked twice here (2026-12-20; `contrib/lumen/explicit-intervals/`, `contrib-checks/pr120/`)

- **Statements** (A, "PROVED AS STATED, GIVEN" the inputs [118-§3], [118-§4], [118-§5] re-run at the exponents of 120,
  not vouched for there; B, "PROVED, GIVEN the named inputs from #118"): (J) the joint law (2) with explicit tests, with
  m = 45, γ = .047: δ = .001 from b ≥ 2^192, δ = .010 from 2^256, δ = .040 from 2^2048; (H) from b ≥ 2^256, on any nonempty
  union of residue classes of the length interval, in any integer base: an interval of ⌊b/2⌋ or ⌈b/2⌉ labels occurs exactly
  ⌊b/2⌋ times with probability ≥ .79/√b; for every fixed δ < 1/20, (2) for all large b; (C) the conditional law (3), up to
  ⌊b^.39⌋ prescribed interior digits, given (2).
- **Conditional, exactly as the referees say:** it reuses 118's argument (§3 initial block, lifting and assembly; §4 the
  coverage table; §5 (9)) re-run at other exponents, not 118's theorem; 120 replaces every base-specific item by its own.
- **The thresholds** (B): the δ = .001 row is nearly vacuous at its endpoint (at b = 2^192, b^δ = 1.14: every edge partition
  is a single interval, no two-part partition or half interval is eligible); 256 and 2048 are valid but chosen floors (the
  first B where the conditions hold is 192, 225 and 1587); the useful explicit statement is (H), through δ = .010.
- **What C10.2's earlier figure becomes** (A): C10.2 as written needed ln b ≈ 1.1·10⁵ (G ≤ b^(1/900)); with 118's coverage
  table the slope is 21, so γ ≈ 1/21 suffices, which brings ln b down to ≈ 125–135 (B ≈ 178–192 at δ = .001).
- **Trust:** a written proof by an outside contributor, read twice here, conditional on 118's argument; Lean only for
  `Relative.lean` (compiled by A). Contributed by Lumen.
- **Since** (2026-12-20 15:26 UTC): used by C10.7 (the CLT conditional on balanced histograms), whose high scale goes beyond
  the range checked here (U ≤ b^(2/5)), replaced there by its §1.

## C10.5 Conjecture 10's written cutoff lowered from k = 353 to k = 125 at c = 0.79: a contributed written proof (Lumen, pull request 118), checked twice here; nothing changes for the Lean theorem (2026-12-20; `contrib/lumen/cubic-cutoff/`, `contrib-checks/pr118/`)

- **Statement** (B): for every b = 2^k with k ≥ 125 and 4 ∤ k, on any residue class of the length interval,
  |P(S = b/2) − P(S_mod = b/2)| < 2b⁻², hence √b·P(S = b/2) > 0.79 in every class, and so on the sieve.
- **Referees:** A: PROVED AS STATED; every margin at k = 125 in exact arithmetic; the binding inequality (11),
  G^21.05 ≤ b, gives G^21.05/b ≈ 0.7412 at k = 125 and fails at every k ≤ 124: **125 is exactly the cutoff of this
  argument**; four conservative slips; `Lift.lean` compiled (no analytic content). B: PROVED AS STATED; §§2–6 re-derived;
  margin at 125 is 0.30 in ln b.
- **Trust:** a written proof by an outside contributor, read twice here; Lean only for the lifting identity. The Lean
  theorem `Conj10.conj10_holds` and its witnesses are unchanged. Contributed by Lumen.

## C10.4 §2 of C10.3 (equations (2) and (3)) proved in Lean: five theorems in `Lumen.Quadratic` on our `LEANC/weyl-top/` taken unmodified (Lumen, pull request 116), checked twice here (2026-12-20; `contrib/lumen/quadratic-inverse/`, `contrib-checks/pr116/`)

- **What it is:** `spacing` (equation (2), with zero tolerance also allowed), `leading`, `linear_transfer`,
  `quadratic_inverse` (a stronger form of (3): M ≥ 512/d⁴, B-numerator 3104) and `c10_3_eq3` (equation (3) exactly).
- **Referees:** A: PROVED IN LEAN AS STATED; all four files compiled against `WeylTop.Basic` and `WeylTop.VanDerCorput`
  unmodified, standard axioms only. B: the five statements are (2) and (3) of C10.3 §2, some stronger; none refuted in about
  18 million parameter cases (and 46 billion (n, q) pairs for `linear_transfer`).
- **What remains written:** §§1 and 3–6 of C10.3 and its cutoff.
- **Trust:** Lean, compiled and statement-audited by two referees. Contributed by Lumen.

## F12S.8 Conjecture 12 in Lean: the map of what remains after F12S.7 (the designer's assessment, not a result) (2026-12-20 04:09–04:15 UTC; `F12S/DESIGN-ROUND4.md` Part 1)

- **What it is:** for each hypothesis left, a judgment of what discharging it in Lean would take. It is an assessment by
  one designer, not a result. Two layers recur that do not exist in Lean: **(F)** the projection framework of XII15
  (Lemmas A–H: exponential sums of the labels, Fejér/tent kernels, the address/arc tests) as Lean theorems with explicit
  constants; **(I)** certified interval evaluation of the ledgers (sin, π and sinc sums with explicit tails).
- **Written mathematics needing (F) and (I) (13):** `c12_55f` (C12.55b), `c12_55s` (C12.55c), `c12_45`, `c12_39`, `c12_62`,
  `c12_63i`, `c12_64`, `c12_65a`, `c12_67`, `c12_68`, `c12_69` (its certificate alone is kernel-sized, its margins are not),
  `c12_32` (plus XII5's classification), `c12_34`.
- **Computations a kernel cannot replay (14), with what is trusted instead, in the table's words:** `c12_65b`: the
  certificate, run by the contributor and re-implemented and run by referee A of pr94; `c12_1`: two programs (C12.1, C12.7);
  `c12_9`: one program; 5,309 bases re-run by a second (C12.27); `c12_44`: one run, merged and checksummed; 355 bases re-run
  by a different program; `c12_15E`: `wit.c`/`wver.c`/`merge.py` run (the analytic part LATER F, I); `c12_16`: range A and
  the bridge, each run twice in full by independent programs (the written part LATER); `c12_13`: the bridge run and re-run
  in full (the written part LATER); `c12_37`: exhaustive runs by the contributor and our own program (e ≥ 30 LATER);
  `c12_41`: certifier run by two referees' programs; `c12_58`: full re-run by referee A's own certifier; `c12_35`: re-runs by
  independent programs (e ≥ 19 LATER); `c12_40`: re-run at all 37 exponents; `c12_38`: NEVER for j = 14–18, which the gap
  needs (j ≥ 19 LATER (F, I)); `c12_46`: full re-run.
- **The designer's conclusion:** the layers F and I are the decisive investment; F is "several days of legs, and unknown".
  (Written before `c12_43L0` was discharged, which it judged the one field to do now.)
- This is not a Lean proof of conjecture 12.

## F12S.7 Conjecture 12 in Lean: XII16 Theorem L₀ with Proposition L′ proved (`c12_43L0_holds`, about 1,500 lines, five provers), giving `conj12_of_remaining6 : Remaining6 → Niceness.conj12` with 27 hypotheses; audited CLEAN. This is not a Lean proof of conjecture 12. (2026-12-20 04:15–05:06 UTC; eventeo; `F12S/DESIGN-ROUND4.md` Part 2, `F12S/conj12s/F12S/C43/`, `F12S/conj12s/NOTES-C43.md`, `F12S/conj12s/AUDIT-C43.md`, `F12S/conj12s-audit6/`)

- **What it is:** `F12S.C43.c12_43L0_holds` (C12.43's wall part: for m ≥ 1.02·10¹⁰, an admissible base, a long digit in one
  of the eleven classes lies in the table of Theorem L₀ with Proposition L′'s constants), in `F12S/conj12s/F12S/C43/` (Final 45,
  ClassesA 245, ClassesB 397, StepsS1 297, ExclI 265, ExclH 145, Engines 80 lines); `Remaining6` has 27 fields.
- **Audit verdict (verbatim):** "**CLEAN.** `conj12_of_remaining6 : Remaining6 → Niceness.conj12` with the standard
  axioms, and `c12_43L0_holds` is exactly its discharged field, proved by a sound re-derivation of XII16 §6. The remarks in
  §7 are about dead lemmas, probes and notes; none is a defect."
- **What the audit says of the route:** a sound re-derivation of XII16 §6 (Steps 0–5 with Proposition L′'s table) with the
  engines' constants, the same table for the same range; two exclusion lemmas of the blueprint were too narrow, and general
  forms, which are XII16 Lemma 8(c) and B′(iv) as written, were proved beside them (the frozen statements unchanged).
- **The whole package** (`build-all.sh`): rebuilt from empty, 67 of 67 files exit 0, no `sorry`; `CheckAll`: 18 of 18
  axiom lines exactly [propext, Classical.choice, Quot.sound] (`build-all.log`, 05:01 UTC).
- This is not a Lean proof of conjecture 12. Its 27 hypotheses are recorded results taken as true; F12S.8 maps them.

## F12S.6 Conjecture 12 in Lean: the level above 9·10¹² — C12.55's statement proved (`c12_55_holds`), and its g = 9 re-proof (`c12_55n_holds`); `Remaining4` (29 fields), `Remaining5` (28); the integration files; audited CLEAN WITH REMARKS. This is not a Lean proof of conjecture 12. (2026-12-20 03:59–04:52 UTC; eventeo; `F12S/DESIGN-C55.md`, `F12S/AUDIT-STATEMENTS-C55.md`, `F12S/conj12s/F12S/C55/`, `NOTES-C55.md`, `NOTES-C55n.md`, `NOTES-INT.md`, `F12S/conj12s/AUDIT-C55.md`, `F12S/conj12s-audit5/`)

- **What it is:** `F12S.C55.c12_55_holds` (Assembly 113, Table 227, Smooth 105, Defs 90 lines). In the auditor's words:
  "It is C12.55's statement, proved in Lean from C12.62 and C12.63 (i) (from 10⁹) in place of C12.54 (a), (b), with the
  other inputs as recorded (C12.43 L₀ + L′, C12.39, C12.45, the three re-proofs recorded inside C12.55, the rows and
  cofactor theorems, Proposition V, [C12]). It is not a formalisation of pull request 76's synthesis as written." And
  `F12S.C55.N.c12_55n_holds` (C12.55a, from the contributed `nine` of `Hit.lean`; C55n 156 lines, `Lumen/Hit.lean` 266).
  The integration files: `build-all.sh` (the whole package rebuilds from empty), `CheckAll.lean`, `Lumen/SHA256SUMS`.
- **Statements audit** (`AUDIT-STATEMENTS-C55.md`): "No defect. No field is stronger than or different from its record."
  It proposed record entries for the three re-proofs inside C12.55 (now C12.55a–c) and the trust label of Theorem L₀ with
  Proposition L′ (now under C12.43).
- **Audit verdict (verbatim):** "**CLEAN WITH REMARKS.** None of the remarks is a defect in a Lean statement or proof. They
  concern doc comments and the README (§6)."
- This is not a Lean proof of conjecture 12.

## F12S.5 Conjecture 12 in Lean: the reduction [C12] (`c12_0_holds`) and C12.57 (`c12_57_holds`) proved; `Remaining3` (24 fields); audited CLEAN WITH REMARKS. This is not a Lean proof of conjecture 12. (2026-12-20 03:38–04:18 UTC; eventeo; `F12S/DESIGN-C57.md`, `F12S/conj12s/F12S/Next/C0.lean`, `F12S/conj12s/F12S/C57/`, `NOTES-C0.md`, `NOTES-C57.md`, `F12S/conj12s/AUDIT-C0-C57.md`, `F12S/conj12s-audit4/`)

- **What it is:** `F12S.Next.c12_0_holds` (XII2 §0 [C12], for every b ≥ 3: a nice two-run word has u + v = L, v ≤ J(c),
  u ≤ K(a); `C0.lean`, 511 lines; the case a = m, where XII2's forced-digit sentence fails, closed separately) and
  `F12S.C57.c12_57_holds` (C12.57, the six classes with g = 3, 4, 7, 8; Final 45, Cases37 264, Cases48 279, Engines 207
  lines, with the contributed `Lumen/Short.lean`, 213).
- **Audit verdict (verbatim):** "**CLEAN WITH REMARKS.** The remarks are about scope and the probes; none is a defect."
- This is not a Lean proof of conjecture 12.

## F12S.4 Conjecture 12 in Lean: the next level — the assemblies C12.59 and C12.63 proved (`c12_59_holds`, `c12_63_holds`) from twelve more primitive hypotheses, and C12.56 proved (`c12_56_holds`); `Remaining2` (27 fields); audited CLEAN. This is not a Lean proof of conjecture 12. (2026-12-20 03:35–04:01 UTC; eventeo; `F12S/DESIGN-NEXT.md`, `F12S/AUDIT-STATEMENTS-NEXT.md`, `F12S/conj12s/F12S/Next/`, `NOTES-NEXT.md`, `NOTES-C56.md`, `F12S/conj12s/AUDIT-NEXT.md`, `F12S/conj12s-audit3/`)

- **What it is:** `F12S.Next.c12_59_holds` (Assembly59 95, Shapes59 176, Fields 62, Defs 36 lines) and
  `F12S.Next.c12_63_holds` (Assembly63, 33 lines): the two hypotheses of F12S.3 that were assemblies, now proved from
  twelve more primitive ones; `F12S.Next.C56.c12_56_holds` (C12.56 from the contributed `nine_translates`; C56 161 lines
  with `Lumen/Large.lean` 190 and `Lumen/Combine.lean` 47).
- **Statements audit** (`AUDIT-STATEMENTS-NEXT.md`): "No defect. No field is stronger than or different from its record."
  It found XII2 §0's forced-digit sentence false at a = m (a correction under C12.2).
- **Audit verdict (verbatim):** "**CLEAN.** `F12S.conj12_of_remaining2 : F12S.Remaining2 → Niceness.conj12` depends on
  exactly `propext`, `Classical.choice` and `Quot.sound`."
- This is not a Lean proof of conjecture 12.

## C12.55c Conjecture 12, b − 1 = 7·2^i, i ≥ 41: a nice two-run number has no run ≥ m/10 of a digit with gcd(x², m) = 7 (the re-proof §5.3 of C12.55; a statement about pairs) (recorded inside C12.55, now with an entry of its own, 2026-12-20; `contrib/lumen/divisor-ranks/` §5.3, `contrib-checks/pr76/`, `F12S/AUDIT-STATEMENTS-C55.md` §3)

- **Statement** (the statements audit's wording): For m = 7·2^i, i ≥ 41, no nice two-run number [a]^u[c]^v in base m + 1 has a run of length ≥ m/10 whose digit x has gcd(x², m) = 7 (a statement about pairs). All seven numerical rows and the span conditions were checked at 9·10¹² by pr76 A, B and C (tightest row β, Q ≥ 4: ratio ≥ 1.04 at 9·10¹², ≥ 1.30 at 7·2⁴¹, where it is used). C12.49 §§1–5 are cited as checked under C12.49; pr76 C re-derived the partner gcds, parity and the sign step.
- **Trust:** as C12.55 (contributed by Lumen, pull request 76; checked by pr76 A, B and C as said). Not in Lean (a hypothesis `c12_55s` of the package).

## C12.55b Conjecture 12, the class (4; 2; 16) with A odd has no end ≥ ⌈m/10⌉ from 9·10¹² (the re-proof §5.2 of C12.55) (recorded inside C12.55, now with an entry of its own, 2026-12-20; `contrib/lumen/divisor-ranks/` §5.2, `contrib-checks/pr76/`, `F12S/AUDIT-STATEMENTS-C55.md` §3)

- **Statement** (the statements audit's wording): For every m ≥ 9·10¹², a digit 1 ≤ x < m with gcd(x², m) = 4 and 2x³ = 4mA ± 16, A odd, has J(x), K(x) < ⌈m/10⌉. The zero-mode test (r ≤ 21) and every size use of C12.47's sweep at N = 3·10⁶ were checked in exact arithmetic by pr76 A, B and C (tightest 9·98/N = 2.94·10⁻⁴ < 3·10⁻⁴). C12.47 §§1.2–4 and its §4.1 table are cited as checked under C12.47; pr76 C re-derived §1.2.
- **Trust:** as C12.55 (contributed by Lumen, pull request 76; checked by pr76 A, B and C as said). Not in Lean (a hypothesis `c12_55f` of the package).
- **Since** (2026-12-20 17:35 UTC): NOT proved in Lean; no longer used by the Lean derivation (F12S.11). What is left of it: m = 4P, 8P, 2^i, 3·2^i (`c12_55f_of_shapes`); at 2^i it would give the written part of C12.37 from e = 44 (lead L2).

## C12.55a Conjecture 12, g = 9 at 7 ≤ m₆ ≤ 10,560 from 9·10¹²: two equal cube digits in every window of m/20 (the re-proof §5.1 of C12.55) (recorded inside C12.55, now with an entry of its own, 2026-12-20; `contrib/lumen/divisor-ranks/` §5.1, `contrib-checks/pr76/`, `F12S/AUDIT-STATEMENTS-C55.md` §3)

- **Statement** (the statements audit's wording): For m = b − 1 ≥ 9·10¹² with m₆ = H, 7 ≤ H ≤ 10,560, every digit x with gcd(x², m) = 9 in one of the five g = 9 relations Q·x³ = 9mA ± 27 or ± 54 (no coprimality needed) has two equal cube digits Z(l) = Z(l + 2R), R = m/(9H), in every window of m/20 positions, hence no end ≥ ⌈m/10⌉. In Lean as `Hit.lean` `nine` (compiled by pr76 A, standard axioms). Its hypotheses at the use (R ≥ 7,000H ⟺ m ≥ 63,000H², true to H = 11,952) were checked in exact arithmetic by pr76 A, B and C.
- **Trust:** as C12.55 (contributed by Lumen, pull request 76; checked by pr76 A, B and C as said). Since 2026-12-20 also `c12_55n_holds`, proved in Lean in `F12S/conj12s/` (`F12S/conj12s/F12S/C55/C55n.lean`), audited (F12S.6); the written proof remains the record of the argument.

## F12S.3 Conjecture 12 in Lean: two of the 19 hypotheses of the assembly discharged, Proposition V (`propV_holds`) and the three residual triples (`c12_70_holds`), giving `conj12_of_remaining : Remaining → Niceness.conj12` with 17 hypotheses; audited CLEAN. This is not a Lean proof of conjecture 12 (2026-12-20 02:59–03:33 UTC; eventeo; `F12S/DESIGN-DISCHARGE.md`, `F12S/conj12s/`, `F12S/conj12s/AUDIT-DISCHARGE.md`, `F12S/conj12s-audit2/`)

- **What it is:** `F12S.propV_holds : ∀ b n, 2 ≤ b → 5 ∣ b − 1 ∨ (b − 1) % 4 = 2 → ¬Niceness.Nice b n` (Proposition V, XII14
  §5, `F12S/conj12s/F12S/PropV.lean`, 161 lines, `NOTES-V.md`) and `F12S.C70.c12_70_holds` (C12.70's local statement in its ends form,
  from the contributed engines of pull request 104, `placed`, `translate8`, `shortTranslate8`, copied byte-identically into
  `F12S/conj12s/Lumen/`, with a bridge and the shape exhaustion proved here, `NOTES-C70.md`); hence
  `F12S.conj12_of_remaining : F12S.Remaining → Niceness.conj12`, where `Remaining` is the 17 other fields of `Inputs`.
- **Audit** (`AUDIT-DISCHARGE.md`, an independent auditor): **CLEAN**. Standard axioms only (`propext`,
  `Classical.choice`, `Quot.sound`); each discharged theorem's type is Expr-equal to its field, and each of the 17 fields of
  `Remaining` is Expr-equal to the field of the same name; rebuilt from sha256-identical sources. Remarks: the synthesis of
  104 §5 is not in this discharge; each copied contributed file keeps its contributor's header line (byte identity).
- **Not a Lean proof of conjecture 12:** the 17 remaining hypotheses are recorded results taken as true. By the designer's
  inventory (`F12S/DESIGN.md` §5), seven of them contain computations judged beyond Lean's kernel (`c12_1`, `c12_9`,
  `c12_44`, `c12_15E`, `c12_16`, `c12_13`, `c12_65b`), and `c12_37` and `c12_59` contain such parts too.
- **Trust:** Lean, audited (statements and discharges); the hypotheses carry the labels of their records.

## F12S.2 Conjecture 12 in Lean as an ASSEMBLY: `conj12_of_inputs : Inputs → Niceness.conj12`, from 19 hypotheses, one per recorded result; Dan's statement imported byte-identically; audited CLEAN WITH REMARKS. This is not a Lean proof of conjecture 12 (2026-12-20 02:41–03:07 UTC; eventeo; `F12S/conj12s/`, `F12S/conj12s/AUDIT.md`, `F12S/conj12s-audit/`)

- **What it is:** the package `F12S/conj12s/` proves `F12S.conj12_of_inputs : F12S.Inputs → Niceness.conj12`, where `Inputs`
  is 19 hypotheses, each the statement of one recorded result (Proposition V, C12.1, C12.9, C12.44, C12.15 Theorem E,
  C12.16, C12.13, C12.32, C12.34, C12.37, C12.64, C12.65 (a) and (b), C12.67, C12.68, C12.69, C12.70, C12.59, C12.63) and
  `Niceness.conj12` is Dan's declaration compiled from files sha256-identical to his repository's. The joints between the
  records (ranges, conversions, the endpoints x = 0 and x = m) are proved in Lean (`NOTES-X.md`, `NOTES-Y.md`).
- **Audit** (`AUDIT.md`, an independent auditor who wrote none of it): **CLEAN WITH REMARKS**. Axioms `propext`,
  `Classical.choice`, `Quot.sound` only; no `sorry`; all 19 fields used, each where its hypotheses hold. Remarks (none
  affects soundness): `c12_70` takes Q : ℕ (weaker, harmless); `c12_59`'s premise covers x = 0, m, paid for by the proved
  `endpoints`; the K(m) convention has no effect; two deprecation warnings.
- **Statement audit** (`F12S/AUDIT-STATEMENTS.md`): no field is stronger than its record; eleven state their record exactly,
  seven are weaker in a harmless way; no field vacuous. Two corrections to the record came out of it: C12.66's wording
  (corrected under C12.66) and the bases of the runs below 16,000,000 (notes under C12.1, C12.9, C12.44).
- **Not a Lean proof of conjecture 12:** the 19 records are hypotheses, none proved in Lean here; two were discharged
  afterwards (F12S.3).
- **Trust:** Lean, audited; the hypotheses carry the labels of their records.

## F12S.1 Conjecture 12 in Lean: the design of the assembly and an independent audit of its statements (2026-12-20 02:23–02:50 UTC; eventeo and the M4; `F12S/DESIGN.md`, `F12S/AUDIT-STATEMENTS.md`, `F12S/audit-z/`)

- **Design** (`DESIGN.md`, one designer): every recorded result on the path of C12.72 written as a Lean hypothesis against
  its record, the definitions type-checked, a case tree followed for every kind of base; no misfit on the path. Findings:
  C12.66's recorded sentence is false as worded; the runs below 16,000,000 covered only b mod 5 ≠ 1 (Proposition V(i) supplies
  b ≡ 1 mod 5); the K(m) convention. Inventory (§5): about seven of the 19 fields contain computations beyond Lean's kernel;
  in reach: the package, `propV`, `c12_70`, possibly `c12_65a`.
- **Statement audit** (`AUDIT-STATEMENTS.md`, an independent auditor, no proofs read): no defect; C12.66's wording confirmed
  false (counterexample m = 16,000,017 = 11·1,454,547, x = 11: g = d = 11, in no row) with a corrected sentence; all three
  runs below 16,000,000 covered exactly the bases b mod 5 ≠ 1 (from b = 2) and abut; a citation to fix in `c12_59`'s doc
  comment.
- **Trust:** design and audit documents; the Lean follows in F12S.2 and F12S.3.

## C12.73 Conjecture 12, b − 1 = 8P: (O8) of XII14 §6 for every prime 1,890,000 ≤ P < 200,000,000 (every digit outside 𝒦₈ has J, K < 0.5994·P), hence with C12.30 for every P ≥ P₀(8): a contributed written reduction with an exhaustive computation (Lumen, pull request 108), checked twice here, the computation verified in full here (2026-12-20; `contrib/lumen/o8/`, `contrib-checks/pr108/`)

- **Statement** (A): for every prime P with 1,890,000 ≤ P < 200,000,000, m = 8P, b = m + 1, every digit x outside
  𝒦₈ = {x : gcd(x², m) = 4, x³ ≡ ±8 or ±24 (mod 4m)} has J(x), K(x) < 0.5994·P (J only for x = 0). Since
  0.5994·P < L − P − 1029 and P₀(8) ≈ 1,892,381 > 1,890,000, this is (O8) for P₀(8) ≤ P < 2·10⁸; with C12.30, (O8) holds for
  every prime P ≥ P₀(8). Not needed for conjecture 12 (C12.72 does not use it).
- **Referee A** (`CHECK-A.md`): computed part VERIFIED IN FULL by an independent program (own C program, 128-bit): every
  prime of the range (10,937,599 primes), 229,692,487 ordinary instances plus 21,875,198 §4 digits, a square/cube collision
  inside the windows at both ends of every instance (503,135,370 certificates, each re-verified by a separate exact formula),
  0 without a certificate; every count of the contributor's table reproduced. This is the clean full run that the
  contribution lacked. Written reduction (§§1–4): PROVED, WITH THE REMARKS (no gap; the §2.1 sums checked in floating point
  only).
- **Referee B** (`CHECK-B.md`): NOT REFUTED (the reduction re-derived; the full finite run not re-run by B); 13 primes
  sampled: longest end outside 𝒦₈ 0.50376·P (the §4 digit 4P − 2), the ten rows at most 0.4765·P; inside 𝒦₈ ends reach P.
- **Not checked:** the E8/B8/XII5 machinery (cited); a rigorous proof of the §2.1 closed-form sums; the contributed programs.
- **Trust:** a written reduction by an outside contributor, read twice here, with one exhaustive computation by a
  referee's own program; Lean for the reflection criterion and the hit arithmetic only. Contributed by Lumen.

## C3.1 Conjecture 3, the separation requirement alone at more than the requested count, for prime powers b ≥ b₀ (ineffective), b mod 5 ≠ 1: a contributed written proof (Lumen, pull request 110), checked twice here; conjecture 3 stays open (2026-12-20; `contrib/lumen/full-separation/`, `contrib-checks/pr110/`)

- **Statement** (the referees'): there is b₀ (not evaluated, ineffective; the proof's scales need at least log b > 3.5·10⁸)
  such that for every prime power b ≥ b₀ with b mod 5 ≠ 1, with L = ⌊(b+3)/5⌋, T = ⌈b/√log b⌉, s = L − 1 − T, there is an
  L-set M of labels, the same for every class, such that in every residue class r mod b − 1 at least
  exp(−0.624b)·#{n ∈ I_b : n ≡ r} roots have every middle cube digit in M, every other ordinary digit outside M, the low s
  digits of n² and n³ 2s-distinct, ≥ 0.5573b distinct exterior labels and ≥ 0.6838b in all. Hence for b = 2^k, 4 ∤ k, large:
  #{n ∈ A_b : no middle letter occurs in the exterior} ≥ exp(−0.624b)|A_b| > exp(−0.85b)|A_b|.
- **What it shows and what not:** the second conjunct of conjecture 3 (separation) alone, on the right sieve and family.
  **Conjecture 3 stays open**: the joint statement (the b − L exterior letters pairwise distinct AND separated) is not
  shown; counts of the two conjuncts separately do not combine. A's remark, a model estimate and not a proof: with M fixed
  the distinct exterior must be a permutation of the complement, model cost 1.300 > 0.85, so this route does not reach the
  joint statement; conjecture 3 needs the freedom in M.
- **Referee A** (`CHECK-A.md`): PROVED, WITH THE GAPS FILLED (a wording slip in §5.2; the relative-error structure sound).
  **Referee B** (`CHECK-B.md`): PROVED AS STATED, conditional only on the cited G (pull request 28) and MA (pull request 30)
  in the forms their referees confirmed. Not checked: G and MA themselves; the contributed `check.js`.
- **Trust:** an asymptotic written proof by an outside contributor, read twice here; no Lean. Contributed by Lumen.

## C10.3 Conjecture 10's written cutoff lowered from k = 36369 to k = 353 at c = 0.79: a contributed written proof (Lumen, pull request 114), checked twice here; nothing changes for the Lean theorem (2026-12-20; `contrib/lumen/half-353/`, `contrib-checks/pr114/`)

- **Statement** (A): for b = 2^k with k ≥ 353 and 4 ∤ k, in every residue class r mod b − 1, at least 0.79·|A_r|/√b of the
  n ∈ A_r have exactly b/2 digits < b/2 among the ordinary digits of n² and n³; summing, #{n ∈ A_b : S(n) = b/2} ≥
  0.79·|A_b|/√b. Conjecture 10's written cutoff goes from k₀ = 36369 to 353; the Lean theorem (`Conj10.conj10_holds`) and its
  witnesses are unchanged.
- **Referees:** A: PROVED AS STATED; every margin at k = 353 in exact rational arithmetic; the one tight inequality (8),
  G⁴⁵ ≤ b, holds at k = 353 and fails at 351 and 352: **353 is exactly the cutoff of this argument**; monotone beyond.
  B: PROVED AS STATED; §§2–6 re-derived; the envelope never exceeded in its tests. Slips (A, none matters): the spacing
  lemma proves more than stated; two conservative bounds.
- **Claim 115** (Lumen: a Lean proof of its §2) is open and acknowledged.
- **Trust:** a written proof by an outside contributor, read twice here; no Lean. Contributed by Lumen.
- **Since** (2026-12-20 05:34 UTC): its §2 is in Lean (C10.4); its written cutoff is superseded by 125 (C10.5).

## C10.2 The joint estimate, the interval local limit and the balanced-histogram law for the digits of n² and n³ in every large base b ≢ 1 (mod 5): a contributed written proof (Lumen, pull request 112), checked twice here; asymptotic only (2026-12-20; `contrib/lumen/interval-law/`, `contrib-checks/pr112/`)

- **Statement** (A): with δ = 1/1000, uniformly in the residue class of I_b mod b − 1 (or a union of classes, e.g. A_b), the
  partition and the interior tests, as b → ∞ with no explicit threshold: (3) the joint estimate (error ≤ b^(−A) p₀, with a
  common majorant for every interior string); (2) the interval local limit, sup_t |σ Pr(C = t) − φ((t − bp)/σ)| = o(1) for
  intervals with min(p, 1 − p) ≥ 2b^(−δ); (1) the balanced-histogram law Pr(C_i = m_i ∀i) = (1 + O((log b)² b^(−1+δ)))·
  (b!/b^b)·∏ m_i^(m_i)/m_i! for parts of size ≥ b^(1−δ).
- **Referees:** A: all three PROVED, WITH THE GAPS FILLED (omitted routine steps; no step fails); B: all three PROVED, WITH
  THE GAPS FILLED (gaps of exposition). Both: asymptotic only; "large b" is far out (A: the step G ≤ b^(1/900) alone needs
  ln b ≳ 1.1·10⁵), and no threshold may be quoted. C10's Lemma 6.2 (dyadic) fails in general bases (B: a denominator made of
  primes of b need not divide b^K) and is correctly replaced by a dichotomy with a logarithmic edge.
- **Trust:** an asymptotic written proof by an outside contributor, read twice here; no Lean. Contributed by Lumen.
- **Since** (2026-12-20 05:34 UTC): explicit thresholds, conditional on the argument of pull request 118 re-run at other
  parameters (C10.6): from 2^192 (δ = .001, nearly vacuous there), 2^256 (δ = .010), 2^2048 (δ = .040); the earlier ln b ≈ 1.1·10⁵
  becomes ≈ 125–135.

## C12.72 Conjecture 12 holds in every base: no nice two-run number for 16,000,000 < b − 1 < 10⁹, and with C12.44 and C12.63 the only nice root made of two constant runs of digits is 69 in base 10: a synthesis (Lumen, pull request 104 §5), proved as an implication by two referees, the chain in the gap read a third time (2026-12-19; `contrib/lumen/three-residuals/`, `contrib-checks/pr104/`)

- **Statement** (`CHECK-C.md`): for every base b with 16,000,000 < b − 1 < 10⁹ there is no nice two-run number. With
  C12.44 (b ≤ 16,000,000) and C12.63 (b − 1 ≥ 10⁹), conjecture 12 holds in every base: the only nice root made of two
  constant runs of digits is 69 in base 10.
- **Verdicts:** A: (S) PROVED AS STATED, as an implication (the inputs are not vouched for); B: (S) PROVED AS STATED,
  as an implication; C (third reading): THE CHAIN IN THE GAP HOLDS AS STATED IN 104 §5: every base with
  16,000,000 < m < 10⁹ is closed by exactly one leaf, every leaf's hypotheses hold at the threshold, no conversion
  between notations loses a case, the joints at b = 16,000,000 and at m = 10⁹ are tight; no gap (conditional on (L),
  which A and B upheld: C12.70).
- **The chain** (C §1): leaf 0, Proposition V (5 | m or m ≡ 2 mod 4; also m = 16,000,000 and m = 10⁹); leaf 1, the
  whole-base families 3P (C12.16), 4P (C12.32), 8P (C12.34), 9P (C12.13), 2^i (C12.37, 24 ≤ i ≤ 29, its exhaustive part);
  leaf 2, every other base: units by C12.64 + C12.65, non-units by C12.66 → C12.67 → C12.68 → C12.69 to the eleven
  classes or a residual triple, a residual triple excluded by C12.70 there, the eleven classes closed by C12.59 (its
  own exception shapes closed by C12.41, C12.58, C12.35, C12.40, C12.38, C12.46 and the five families). C12.71 gives a
  second route at the four prime shapes (not needed by 104 §5).
- **Inputs with their evidence, as `CHECK-C.md` §6 lists them:**
  - Proposition V (XII14 §5): written, ours; elementary.
  - [C12] (XII2 §0, XII5 §0, XII16 §1 (E)): written, ours, read many times.
  - C12.64 (unit list): written; checked twice; ledger recomputed in interval arithmetic by A of 92.
  - C12.65 (unit residuals): written; checked twice; certificate run by the contributor and re-implemented and run by
    A of 94; inside it XII15 Lemma T and C12.60 (checked twice).
  - C12.66: written; checked twice; margins recomputed by A of 96.
  - C12.67: written; checked twice; ledger by A of 98.
  - C12.68: written; checked twice; calculation redone by A of 100.
  - C12.69: written; checked twice; ledger and certificate redone by A of 102.
  - 104 (L) = C12.70: Lean for `placed`, `translate8` and `shortTranslate8`; §§1 and 4 in writing.
  - C12.59: conditional reduction; derived by two referees; read a third time (pr76 C); its inputs C12.56 and C12.57
    (checked twice; pieces in Lean), C12.35 (3^e, e = 16–18 by computation re-run; checked three times), C12.38 (checked
    twice), C12.39 and C12.40 (9·2^i, 21 ≤ i ≤ 57 by computation re-run; checked twice), C12.41 (checked twice), C12.46
    (computation re-run in full; checked twice), C12.58 (computation re-run in full; checked twice), the five families.
  - C12.16 (3P): written; checked three times; rests on C12.15 (H) (written, checked twice plus a third reading); its
    computations: range A, the author's prober, one run, sampled re-check by separate code; the bridge and X₂, one run,
    audited by sample.
  - C12.32 (4P) and C12.34 (8P): contributed, written, checked twice.
  - C12.13 (9P): written; checked three times; computation X re-done by its checker; the bridge run and re-run in full.
  - C12.37 (2^i): checked three times; in the gap entirely by the exhaustive computation for e = 24–29, run by the
    contributor and re-run in full.
  - C12.63 (m ≥ 10⁹): checked twice; third reading pr88 C.
  - C12.44 with C12.1, C12.7, C12.9 and C12.27: exact computation (one cluster run; a different program re-ran 355
    bases with all digits and checked 600 bases on every reported value; below 10⁶ two programs to 10⁵, one program to
    10⁶ with 5,309 bases re-run independently).
- **A's table of ranges** (`CHECK-A.md` §4): C12.16 needed for P ≥ 5,333,334 (recorded P ≥ 3,700,000; 5.33–10.82·10⁶ in
  range A); C12.32 for P > 4,000,000 (recorded ≥ 4,000,000); C12.34 for P > 2,000,000 (recorded ≥ 2,000,000, pairs only);
  C12.13 for P ≥ 1,777,778 (recorded ≥ 10⁶; Theorems A, B and the bridge 1,777,778–4,775,436, Theorem C from 4,775,437);
  C12.37 for 24 ≤ e ≤ 29 (24–29 computed); C12.64 + C12.65, C12.66–C12.69, C12.59 and C12.63 (ii) in their recorded
  ranges; C12.44 for b ≤ 16,000,000.
- **Weakest inputs:** (i) the computations of C12.16 for b − 1 = 3P (range A for 5,333,334 ≤ P ≤ 10,819,335; the bridge and a second computation for 10,819,336 ≤ P < 44,184,955), run once by this program and until 2026-12-19 checked on samples only, were run a second time in full that day by an independent program: identical at every base for range A, identical totals and digit-list hash for the others (`PUSH24/XII13/rangeA2/REPORT.md`, `PUSH24/XII13/bridge2/REPORT.md`); the thresholds of its Theorems A1, A3 and B, recorded from floating-point computation, were recomputed that day in rigorous interval arithmetic: each is exactly the least integer at which its inequality holds, and no class list or decision changes (`PUSH24/XII13/thresholds2/REPORT.md`; not checked there: that each inequality stays true for every larger M, spot points only); (ii) below 16,000,000 everything rests on the exact run C12.44, one cluster run with partial re-runs by a second program (355 bases with all digits, 600 bases on every reported value), with C12.1, C12.7, C12.9, C12.27 below 10⁶; (iii) the ledgers of C12.64, C12.66 and C12.67 were each recomputed by one referee only (the third reading re-did the tightest line of C12.69 and the bound of C12.68, not those).
- **Wording slips in 104 §5** (A and C): the 3P row says "bridge" where range A of C12.16 is meant for
  5,333,334 ≤ P < 10,819,336; the list of computations below 10⁶ is incomplete (in full: C12.1, C12.7, C12.9, C12.27,
  C12.44, and Proposition V(i) for b ≡ 1 mod 5). No effect.
- **Spot recomputations by C:** the second test of C12.69 at (4,4,3,6), r = 3: margin .00336 (floating point with tail
  bounds; A's interval [.0026696, .0038613]); C12.68's largest bound 14,617,908 < 16,000,000 exact. Controls: 11,234
  digits at six real bases of the gap, exact ends, no long end.
- **Status of conjecture 12:** **Settled (2026-12-19): the only nice root made of two constant runs of digits is 69 in base 10** (C12.72). Evidence: a written proof with computed parts for every base with b − 1 > 16,000,000 and an exact computation for b ≤ 16,000,000; every contributed step checked at least twice by independent AI referees; the computed parts above 16,000,000 run by their authors and re-run in full by a referee's own program; the chain read a third time as one argument at 10¹⁴, 9·10¹², 10⁹ and in the gap; parts in Lean (the lemmas named in the entries, and separately every b ≥ 10^5,592,406 + 1); not in Lean as a whole; not read by a person. The mathematics above 16,000,000 is mostly by the contributor Lumen (pull requests 60–106) on top of this program's XII-series. Weakest inputs: (i) the computations of C12.16 for b − 1 = 3P (range A for 5,333,334 ≤ P ≤ 10,819,335; the bridge and a second computation for 10,819,336 ≤ P < 44,184,955), run once by this program and until 2026-12-19 checked on samples only, were run a second time in full that day by an independent program: identical at every base for range A, identical totals and digit-list hash for the others (`PUSH24/XII13/rangeA2/REPORT.md`, `PUSH24/XII13/bridge2/REPORT.md`); the thresholds of its Theorems A1, A3 and B, recorded from floating-point computation, were recomputed that day in rigorous interval arithmetic: each is exactly the least integer at which its inequality holds, and no class list or decision changes (`PUSH24/XII13/thresholds2/REPORT.md`; not checked there: that each inequality stays true for every larger M, spot points only); (ii) below 16,000,000 everything rests on the exact run C12.44, one cluster run with partial re-runs by a second program (355 bases with all digits, 600 bases on every reported value), with C12.1, C12.7, C12.9, C12.27 below 10⁶; (iii) the ledgers of C12.64, C12.66 and C12.67 were each recomputed by one referee only (the third reading re-did the tightest line of C12.69 and the bound of C12.68, not those).
- **Not checked by C:** the Lean statements of (L) and its §§2–3 (A's and B's part); the ledgers of 92, 96, 98; the cap
  r = 108 of 100; the certificates of 94 and 102; the whole-base theorems beyond their recorded statements; the cluster
  run's sieve completeness.
- **Trust:** a written proof with computed parts for every base with b − 1 > 16,000,000 and an exact computation for b ≤ 16,000,000; every contributed step checked at least twice by independent AI referees; the computed parts above 16,000,000 run by their authors and re-run in full by a referee's own program; the chain read a third time as one argument at 10¹⁴, 9·10¹², 10⁹ and in the gap; parts in Lean (the lemmas named in the entries, and separately every b ≥ 10^5,592,406 + 1); not in Lean as a whole; not read by a person.
- **Since** (2026-12-20 03:39 UTC): the weakest-inputs list above is superseded by: Still weak: (i) below 16,000,000 everything rests on the exact runs, above all C12.44, one cluster run with partial re-runs by a second program (355 bases with all digits, 600 bases on every reported value), with C12.1 (two programs) and C12.9 (one program, 5,309 bases re-run independently) below 10⁶; (ii) the whole is not in Lean (only its assembly is, and that is not a Lean proof of conjecture 12) and has not been read by a person; (iii) the monotonicity of the XII13 inequalities beyond their thresholds was spot-checked only (spot points to 10¹²). Strengthened since 2026-12-19: the 3P computations of C12.16 (range A, the bridge and X₂) re-run in full by an independent program; its thresholds recomputed in rigorous interval arithmetic; the ledgers of C12.64, C12.66 and C12.67 recomputed a third time by fresh programs; the assembly checked in Lean (F12S.2); Proposition V and C12.70 proved in Lean (F12S.3). the assembly of the chain is checked in Lean (`F12S/conj12s/`, F12S.2–F12S.3): `conj12_of_remaining : Remaining → Niceness.conj12` derives Dan's statement, imported unchanged, from 17 recorded results taken as hypotheses, with Proposition V and C12.70 proved there; this is not a Lean proof of conjecture 12, and seven of the 17 hypotheses (the runs C12.1, C12.9, C12.44, and C12.15's Theorem E, C12.16, C12.13, the certificate of C12.65) contain computations that the designer judges beyond Lean's kernel, with parts of C12.37 and C12.59 too [superseded 2026-12-20 05:08 UTC: the assembly now has 27 hypotheses and eleven statements proved in Lean (F12S.4–F12S.8)].
- **Since** (2026-12-20 05:08 UTC): the derivation of conjecture 12 from recorded results is checked in Lean (`F12S/conj12s/`, F12S.2–F12S.7): `conj12_of_remaining6 : Remaining6 → Niceness.conj12` derives Dan's statement, imported unchanged, from 27 recorded results taken as hypotheses, with eleven statements proved there (Proposition V; the reduction [C12]; C12.56; C12.57; C12.70; XII16 Theorem L₀ with Proposition L′; the assemblies C12.59 and C12.63; C12.55's statement, from C12.62 and C12.63 (i) in place of C12.54 (a), (b); C12.55a; the endpoints x = 0 and x = m); this is not a Lean proof of conjecture 12 [superseded 2026-12-20 15:26 UTC: now 26 hypotheses, twelve statements proved, seven audits (F12S.9)]. By the designer's assessment (`F12S/DESIGN-ROUND4.md` Part 1; an assessment, not a result), of the 27 hypotheses **13 are written mathematics that could enter Lean only after two layers that do not exist** (the projection framework of XII15, and certified interval evaluation of the sinc/π ledgers): C12.55b, C12.55c, C12.45, C12.39, C12.62, C12.63 (i), C12.64, C12.65 (a), C12.67, C12.68, C12.69, C12.32, C12.34; and **14 contain computations a kernel cannot replay**: C12.65 (b), C12.1, C12.9, C12.44, C12.15 (Theorem E), C12.16, C12.13, C12.37, C12.41, C12.58, C12.35, C12.40, C12.38, C12.46.
- **Since** (2026-12-20 15:26 UTC): the derivation of conjecture 12 from recorded results is checked in Lean (`F12S/conj12s/`, F12S.2–F12S.9; 99 files, seven audits): `conj12_of_remaining7 : Remaining7 → Niceness.conj12` derives Dan's statement, imported unchanged, from 26 recorded results taken as hypotheses, with twelve statements proved there (Proposition V; the reduction [C12]; C12.56; C12.57; C12.70; XII16 Theorem L₀ with Proposition L′; the assemblies C12.59 and C12.63; C12.55's statement, from C12.62 and C12.63 (i) in place of C12.54 (a), (b); C12.55a; C12.65 (a), discharged by contributed Lean (pull request 130 on top of 124, `Denominator` of 126, and 128) checked by two AI referees and an independent audit of the integration, read by no person; the endpoints x = 0 and x = m); this is not a Lean proof of conjecture 12 [superseded 2026-12-20 17:35 UTC: now 25 hypotheses, two narrowed, 14 statements proved, eight audits (F12S.11)]. By the designer's assessment (`F12S/DESIGN-ROUND4.md` Part 1; an assessment, not a result), of the 26 hypotheses **12 are written mathematics that could enter Lean only after two layers that do not exist** (the projection framework of XII15, and certified interval evaluation of the sinc/π ledgers): C12.55b, C12.55c, C12.45, C12.39, C12.62, C12.63 (i), C12.64, C12.67, C12.68, C12.69, C12.32, C12.34; and **14 contain computations a kernel cannot replay**: C12.65 (b), C12.1, C12.9, C12.44, C12.15 (Theorem E), C12.16, C12.13, C12.37, C12.41, C12.58, C12.35, C12.40, C12.38, C12.46.
- **Since** (2026-12-20 17:35 UTC): the derivation of conjecture 12 from recorded results is checked in Lean (`F12S/conj12s/`, F12S.2–F12S.11; 105 files, eight audits): `conj12_of_remaining9 : Remaining9 → Niceness.conj12` derives Dan's statement, imported unchanged, from 25 recorded results taken as hypotheses, two of them narrowed (C12.45 only for 3 ≤ i ≤ 10; C12.46 only at its 194 bases with i ≤ 10 or m < 10⁹), with 14 statements proved there; `c12_55f` (C12.55b) is NOT proved, it is no longer used; `c12_43L0_holds` and `c12_55n_holds` stay proved but are no longer used by the main theorem; this is not a Lean proof of conjecture 12 [superseded 2026-12-20 19:08 UTC: now 23 hypotheses, two narrowed, 16 statements proved, nine audits (F12S.12)]. By the designers' assessment (`F12S/DESIGN-ROUND5.md` §2.4 and `F12S/DESIGN-ROUND4.md` Part 1; an assessment, not a result), of the 25 hypotheses **11 are written mathematics** (in Round 5's ranking: C12.45 for 3 ≤ i ≤ 10, C12.62, C12.69, C12.64, C12.67, C12.68, C12.63 (i), C12.55c, C12.39, C12.32, C12.34), each more than eight legs away and, for ranks 4 to 10, needing a certified evaluator, and **14 contain computations a kernel cannot replay** (C12.1, C12.9, C12.44, C12.15 (Theorem E), C12.16, C12.13, C12.37, C12.65 (b), C12.41, C12.58, C12.35, C12.40, C12.38, C12.46 as narrowed).
- **Since** (2026-12-20 19:08 UTC): the derivation of conjecture 12 from recorded results is checked in Lean (`F12S/conj12s/`, F12S.2–F12S.12; 118 files, nine audits): `conj12_of_remaining10 : Remaining10 → Niceness.conj12` derives Dan's statement, imported unchanged, from 23 recorded results taken as hypotheses, two of them narrowed (C12.45 only for 3 ≤ i ≤ 10; C12.46 only at its 194 bases with i ≤ 10 or m < 10⁹), with 16 statements proved there; `c12_37` and `c12_58` are DERIVED in Lean from six other hypotheses, which remain hypotheses; they are not proved outright; `c12_55f` (C12.55b) is NOT proved, it is no longer used; this is not a Lean proof of conjecture 12. `c12_37` and `c12_58` are DERIVED in Lean from six other hypotheses, which remain hypotheses; they are not proved outright. The written part and computation of C12.37 and the certifier run of C12.58 are no longer inputs of the main theorem; they remain an independent second route outside the package. By the designers' assessment (`F12S/DESIGN-ROUND5.md` §2.4 and `F12S/DESIGN-ROUND4.md` Part 1; an assessment, not a result), of the 23 hypotheses **11 are written mathematics** (in Round 5's ranking: C12.45 for 3 ≤ i ≤ 10, C12.62, C12.69, C12.64, C12.67, C12.68, C12.63 (i), C12.55c, C12.39, C12.32, C12.34), each more than eight legs away and, for ranks 4 to 10, needing a certified evaluator, and **12 contain computations a kernel cannot replay** (C12.1, C12.9, C12.44, C12.15 (Theorem E), C12.16, C12.13, C12.65 (b), C12.41, C12.35, C12.40, C12.38, C12.46 as narrowed).
- **Since** (2026-12-21), to the weakest-inputs paragraph (item (i)): below 16,000,000 the record rests on one full run (C12.44);
  bases re-run by an independent program: 355 + 121,712 (the latter a 1 % sample by the second program of C12.81, all
  agreeing; not a second full run).
- **Since** (2026-12-21 07:19 UTC): the derivation of conjecture 12 from recorded results is checked in Lean (`F12S/conj12s/`, F12S.2–F12S.14; 140 files, ten audits): `conj12_of_remaining11 : Remaining11 → Niceness.conj12` derives Dan's statement, imported unchanged, from 20 recorded results taken as hypotheses, one of them narrowed (`c12_65o`, the ordinary part of C12.65 (b)), with 20 statements proved there; `c12_37`, `c12_58`, `c12_38`, `c12_46r` and `c12_45r` are DERIVED in Lean from six other hypotheses, which remain hypotheses; they are not proved outright; `c12_55f` (C12.55b) is NOT proved, it is no longer used; this is not a Lean proof of conjecture 12. The six are `c12_64`, `c12_65b` (rebuilt in Lean from `c12_65o`), `c12_67`, `c12_68`, `c12_69` and `c12_63i`. The written proofs and computations of the five derived rows are no longer inputs of the main theorem; they remain an independent second route outside the package. By the designers' assessment (`F12S/DESIGN-ROUND5.md` §2.4 and `F12S/DESIGN-ROUND4.md` Part 1; an assessment, not a result), of the 20 hypotheses **10 are written mathematics** (in Round 5's ranking: C12.62, C12.69, C12.64, C12.67, C12.68, C12.63 (i), C12.55c, C12.39, C12.32, C12.34; ranks 4 to 12 each more than eight legs away, ranks 4 to 10 needing a certified evaluator) and **10 contain computations a kernel cannot replay** (C12.1, C12.9, C12.44, C12.15 (Theorem E), C12.16, C12.13, C12.65 (b) narrowed to its ordinary part, C12.41, C12.35, C12.40).

## C12.71 Conjecture 12, the residual triples at m = GP, G ∈ {3, 4, 8, 9}, in the gap: every residual digit has both ends below ⌈m/10⌉ (an exhaustive computation over 88,334,944 digits), and the hypothesis of C12.59 in the whole gap: a contributed proof with an exhaustive computation (Lumen, pull request 106), checked twice here, the computation re-run in full here (2026-12-19; `contrib/lumen/prime-residuals/`, `contrib-checks/pr106/`)

- **(P)** (the referees' statement): for G ∈ {3, 4, 8, 9}, (g, Q, T) = (3, 1, 18), (4, 1, 24), (4, 1, 24), (9, 4, 27), every
  prime P with 16,000,000 < m = GP < 10⁹ and every 1 ≤ x < m with gcd(x², m) = g and Q·x³ ≡ ±T (mod g·m) (no condition on
  A): J(x) < ⌈m/10⌉ and K(x) < ⌈m/10⌉. A: PROVED AS STATED (its own C++ exhaustion reproduces every count of
  `expected.txt`: 44,172,276 prime rows, 88,334,944 digits, a witness at both ends of every digit, none without; probe
  counts differ, as they may; §2 tested by brute force for 4 ≤ b ≤ 126). B: NOT REFUTED (§2 proved from the definitions
  and tested for every b ≤ 1,700; primes and positive roots counted independently, equal; exact ends at 1,216 bases,
  2,284 residual digits, no long end, longest 0.0556·m (3P), 0.0832·m (4P), 0.0828·m (8P), 0.0373·m (9P); the full
  exhaustion not run by B).
- **(H)**: if C12.70 holds, then for every m with 16,000,000 < m < 10⁹, 5 ∤ m, m ≢ 2 (mod 4), every digit with a long
  end lies in the eleven classes (inputs C12.64, C12.65, C12.66–C12.69, C12.70, (P), C12.37): the hypothesis of C12.59
  in the whole gap. A and B: PROVED AS STATED, as an implication.
- **Lean:** `Check.lean` compiled by A (exit 0); the rejection step only (`reject`, `cube`).
- **Not checked:** the contributor's search procedure and `controls.py` (A); B did not run the exhaustion or compile.
- **Trust:** a proof with an exhaustive computation by an outside contributor, read twice here, the computation
  re-implemented and re-run in full by one referee; Lean for the rejection step; not read by a person. Contributed by
  Lumen.

## C12.70 Conjecture 12, the three residual triples (3; 1; 18), (4; 1; 24), (9; 4; 27) for b − 1 > 16,000,000: outside the shapes 3P / 4P, 8P, 2^i / 9P of its row, every window of 49m/500 positions holds two equal cube labels, so both ends are below ⌈m/10⌉: a contributed proof, engines in Lean (Lumen, pull request 104 §§1–4), checked twice here (2026-12-19; `contrib/lumen/three-residuals/`, `contrib-checks/pr104/`)

- **Statement (L)** (the referees'): let m = b − 1 > 16,000,000 with 5 ∤ m and m ≢ 2 (mod 4), 1 ≤ x < m, X = x³,
  g = gcd(m, x²), and Q·X = g·m·A + τ (no coprimality) with (g; Q; |τ|) = (3; 1; 18), (4; 1; 24) or (9; 4; 27). Unless
  m = 3P (first), m ∈ {4P, 8P, 2^i} (second), m = 9P (third), P prime: for every integer a there are a ≤ i < j <
  a + 49m/500 with Z(i) = Z(j); hence J(x) ≤ ⌈49m/500⌉ − 1 and K(x) ≤ ⌈49m/500⌉ + 5, both < ⌈m/10⌉. No upper bound on m.
- **Referee A** (`CHECK-A.md`): PROVED AS STATED; the statements of `placed`, `translate8`, `shortTranslate8` audited
  against the text (they match the written use exactly) and compiled with their imports (exit 0, standard axioms); the
  factor choice of §4 and the dictionary to ends checked line by line, every arithmetic claim recomputed exactly; tests
  of the engines at their edges and on real residual digits, no failure. Two wording slips in §4, no gap.
- **Referee B** (`CHECK-B.md`): PROVED AS STATED; §§2–4 and the dictionary re-derived independently as mathematics (Lean
  not compiled); controls: 69 moduli of every §4 shape off the exceptions, all 180 residual digits, about 1.5·10¹⁰
  windows, no window without a coincidence; longest end 0.0504·m; the exceptions are real (windows of m/9 … m/8).
- **Third reading** (`CHECK-C.md`, assembly): §4's case split and the dictionary checked; 11,234 digits at six bases of
  the gap, exact ends, no long end; the 14 residual digits' label runs ≤ ⌈49m/500⌉ − 1 over 6·10⁷ starts each.
- **In Lean:** the two engines (`placed`, `translate8`, `shortTranslate8`); **in writing:** the factor choices, the
  dictionary to ends and the exhaustion of shapes.
- **Trust:** a contributed proof read twice here, engines in Lean, the rest in writing; not read by a person.
  Contributed by Lumen.
- **Since** (2026-12-20 03:39 UTC): proved in Lean in its ends form (`F12S.C70.c12_70_holds`, F12S.3, audited).
- **Note** (2026-12-20 05:08 UTC): the file is `F12S/conj12s/F12S/C70/Final.lean` (with `Bridge.lean`, `Shapes.lean`); the written proof remains the record of the argument.

## C12.69 Conjecture 12, 16,000,000 ≤ b − 1 < 10⁹: a non-unit digit in the table of C12.68 is in the eleven classes or in three residual triples (3, 1, 6), (4, 1, 6), (9, 4, 3): a contributed written proof with a computed ledger and an exact certificate (Lumen, pull request 102), checked twice here; with C12.66–C12.68 the chain sentence below (2026-12-19; `contrib/lumen/progression-grid/`, `contrib-checks/pr102/`)

- **Statement** (the referees'): let 16,000,000 ≤ m = b − 1 < 10⁹, 5 ∤ m, m ≢ 2 (mod 4), 1 ≤ x < m, g = gcd(m, x²) > 1,
  X = x³, d = gcd(m, X), with a long end; suppose Q·X/g = m·A + u, gcd(Q, A) = 1, t = |u| > 0 and (g, d, Q, t) in the
  table of C12.68 (a hypothesis here). Then (g, Q, t) is one of the eleven classes or one of (3, 1, 6), (4, 1, 6),
  (9, 4, 3); in (g; Q; |τ|) form (τ = g·u) the three residuals are (3; 1; 18), (4; 1; 24), (9; 4; 27). The certificate
  covers m ≤ 10⁹ (closed).
- **Referee A** (`CHECK-A.md`): PROVED AS STATED (a conditional, partial result). Completeness: 267 quadruples, 175
  triples; without the eleven, the three residuals and 44 quadruples failing gcd(g, Q·step) | t, exactly the 199 rows of
  `choices.txt`. All 199 rows in exact arithmetic: least margin the second test at (4,4,3,6), r = 3, in
  [0.0026696, 0.0038613]; with the parameters kept, that line fails between 14·10⁶ and 15·10⁶ (about 7 % room in m).
  The §5 certificate implemented a second time (own C program): 6,416 cases (72, 512, 5,832 for h = 3, 4, 9), none
  unresolved; leaf counts differ from the contributor's (11,273 against 15,070; another split strategy), as they may.
  `Grid.lean` compiled (exit 0; auxiliary algebra only).
- **Referee B** (`CHECK-B.md`): NOT REFUTED; §1, the §2 arithmetic, the transfer of the joint bound, (5), the parity step
  and the §5 identities re-derived; the 199 margins and the certificate not redone. Controls: no long end at any excluded
  quadruple (16,296 real in-table digits; all 126 quadruples that have a digit). **The three residual triples (evidence,
  not proof):** no long end among 5,982 digits at 1,831 moduli in 16,000,000 ≤ m < 10⁹; longest ends .05555·m (3,1,6),
  .08352·m (4,1,6), .03727·m (9,4,3), near 1/18, 1/12, 1/27 of m (the end-length law). Below 16,000,000 four long ends at
  those triples, all at m < 2,000: b = 1,294, 1,757, 1,865, 1,965; none for 2,000 < b ≤ 10⁶; none in the exact run's
  class table to 1.6·10⁷.
- **Chain sentence (A, every hypothesis now checked twice):** for every m = b − 1 with 16,000,000 ≤ m < 10⁹, 5 ∤ m, m ≢ 2 (mod 4), a non-unit digit with a long end lies in the eleven classes or in the three residual triples (C12.66–C12.69; written proofs with computed ledgers and an exact certificate, each checked twice, not in Lean, not read by a person; no third reading yet: the whole chain at 16,000,000 gets one when the residual triples are settled). This does not yet give the hypothesis of C12.59.
- **Not checked:** XII15 Lemmas A, B, C, G, H, Corollary A, SL §5 and (9) beyond their stated forms; the rank-three lemma;
  parameter searches for the residual triples (A); B did not redo the margins or the certificate, or compile.
- **Trust:** written proof with a computed ledger and an exact certificate by an outside contributor, read twice here,
  the ledger and the certificate recomputed by one referee; not in Lean beyond auxiliary algebra; not read by a person.
  Contributed by Lumen.
- **Since** (2026-12-19 12:44 UTC): the three residual triples are excluded in the gap by C12.70 (with C12.71 at the
  prime shapes); conjecture 12 settled (C12.72).
- **Since** (2026-12-20 19:08 UTC): one of the six hypotheses of the Lean package from which `c12_37` and `c12_58` are derived (C12.79, C12.80, F12S.12); unchanged, and still a hypothesis: nothing proves it in Lean. This is not a Lean proof of conjecture 12.

## C12.68 Conjecture 12, non-unit digits from b − 1 ≥ 16,000,000 under the relation of C12.67: (g, d, Q, t) lies in an explicit table of 175 triples (g, Q, t) out of 27,456: a contributed written proof with a computed ledger (Lumen, pull request 100), checked twice here; partial (2026-12-19; `contrib/lumen/box-descent/`, `contrib-checks/pr100/`)

- **Statement** (the referees'): let m = b − 1 ≥ 16,000,000, 5 ∤ m, m ≢ 2 (mod 4), x with g = gcd(m, x²) > 1, X = x³,
  d = gcd(m, X), and a long end. If Q·X/g = m·A + u with gcd(Q, A) = 1, 1 ≤ Q ≤ 64, 1 ≤ t = |u| ≤ 300, then (g, d, Q, t)
  lies in the table at the head of `PROOF.md`: seven (g, d) rows, t a positive multiple of the step up to the listed
  bound for that Q, plus (Q, t) = (6, 12) at g = 4 for both d; 175 triples (g, Q, t) after forgetting d, the eleven
  classes among them. No claim that every triple occurs.
- **Referee A** (`CHECK-A.md`): PROVED AS STATED (a partial result). Its own run of all 43,456 inputs (27,456 after
  forgetting d) gives a table identical to the contributor's in every row. Tightest origin margin (9,27) ≥ 15.6 ppm at
  (Q, t) = (2, 39). The largest group-test left side is 14,617,908 = 27·108·(57² + 9·14²) at (9,27), group 5, line
  (1,1,108). Below 16,000,000 the argument holds at 15,000,000 (the table grows by 17 pairs), fails at 14,500,000
  (at that line) and holds again at 14,000,000: failure is not monotone in M. `Descent.lean` compiled (exit 0;
  auxiliary). Slip: "the first (q₀, t₀)" in §4 (wording only).
- **Referee B** (`CHECK-B.md`): NOT REFUTED; the structural steps re-derived; the finite calculation not recomputed.
  Controls: every non-unit long end in the data below 10⁶ (with m ≢ 2 mod 4) has its quadruple in the table, including
  four non-class long ends at m < 2,000 (m = 1,293, 1,756, 1,964, 1,864; residual triples of C12.69); above 16,000,000,
  62,685 constructed digits: 30,014 outside the table at 6,556 bases (no long end, longest .02351·m) and 32,671 inside,
  non-class, at 11,731 bases (no long end, longest .08316·m at (4,4,1,6)).
- **Not checked:** NB's constants and caps (cited from the pull request 96 reports); B did not redo the computation or
  compile; why (7, 14), (8, 16), … at g = 4 fall out (B).
- **Trust:** a written proof with a computed ledger by an outside contributor, read twice here, the computation redone
  by one referee; Lean for auxiliary steps; not read by a person. Contributed by Lumen.
- **Since** (2026-12-20 19:08 UTC): one of the six hypotheses of the Lean package from which `c12_37` and `c12_58` are derived (C12.79, C12.80, F12S.12); unchanged, and still a hypothesis: nothing proves it in Lean. This is not a Lean proof of conjecture 12.

## C12.67 Conjecture 12, non-unit digits from b − 1 ≥ 16,000,000: a long digit satisfies Q·x³ = g·m·A + τ, gcd(A, Q) = 1, Q ≤ 64, |τ|/g ≤ 300 (branch (ii) of C12.66 no longer needed): a contributed written proof with a computed ledger (Lumen, pull request 98), checked twice here (2026-12-19; `contrib/lumen/phase-box/`, `contrib-checks/pr98/`)

- **Statement** (the referees'): for m = b − 1 ≥ 16,000,000 with 5 ∤ m and m ≢ 2 (mod 4) and a digit x with
  g = gcd(m, x²) > 1 and J(x) or K(x) ≥ ⌈m/10⌉: Q·x³ = g·m·A + τ with gcd(A, Q) = 1, 1 ≤ Q ≤ 64, 1 ≤ |τ|/g ≤ 300 (g | τ).
  No upper bound on m. It uses C12.66, its statement and parts of its proof.
- **Referee A** (`CHECK-A.md`): PROVED, WITH THE GAPS FILLED (one slip in §6, repaired: the stated reason
  "3(1/w′ + 1/a′)/8 < 6" is false, 6.1086; the bound ≤ 6/B holds by another line, and even with 6.1086 the §6 margin
  stays above .005). The finite calculation of §5 over all 2,666 triples in its own code (interval arithmetic): minimum
  margin at (4,8),(1,1,4) in [0.00085167, 0.00095752]; with the same triples the ledger first fails between 12.4·10⁶
  and 12.5·10⁶. Completeness: the 2,666 triples are a superset of everything C12.66 allows. §6 (the diagonal
  (3,3),(1,1,1)): margin .0052187, holding down to about 3.84·10⁶. `Pair.lean` compiled (exit 0; the separation lemma
  only). A reused the interval code of the pull request 96 referee A for one function.
- **Referee B** (`CHECK-B.md`): PROVED, WITH THE GAPS FILLED, conditional on A's certification of §5 (the §6 slip
  repaired, one typo, unwritten steps of §2 written out). Numerical attack: eight moduli ≥ 16,000,000, 1,278,323 exact
  ends of digits in branch (ii) but not (i): none long, longest .00076·m; true alias sums at most .995 of the §4
  allowance; no block ever held two aliases with δ < λ (the block statement is true in that sense).
- **Not checked:** SL (6)–(7) and XII15 Lemma C (as cited); the §5 ledger at (3,3),(1,1,1) (A); B did not certify §5
  or compile.
- **Trust:** a written proof with a computed ledger by an outside contributor, read twice here, the ledger recomputed
  in interval arithmetic by one referee; Lean for the separation lemma only; not read by a person. Contributed by Lumen.
- **Since** (2026-12-20 03:39 UTC): the ledger of §5 and the inequality of §6 recomputed a third time by a fresh program
  (`contrib-checks/pr98/RECOMP.md`): THE LEDGER HOLDS; all 2,665 triples and §6; minimum (4,8),(1,1,4) in
  [.0008516541, .0008516542]; with the triples fixed the ledger first fails between 12.4·10⁶ and 12.5·10⁶.
- **Since** (2026-12-20 19:08 UTC): one of the six hypotheses of the Lean package from which `c12_37` and `c12_58` are derived (C12.79, C12.80, F12S.12); unchanged, and still a hypothesis: nothing proves it in Lean. This is not a Lean proof of conjecture 12.

## C12.66 Conjecture 12, non-unit digits from b − 1 ≥ 16,000,000 (5 ∤ m, m ≢ 2 mod 4): a long digit is in branch (i) (Q ≤ 64, |τ|/g ≤ 300) or branch (ii) (an explicit list of directions): a contributed written proof (Lumen, pull request 96), checked twice here; a PARTIAL result that closes nothing by itself (2026-12-19; `contrib/lumen/nonunit-box/`, `contrib-checks/pr96/`)

- **Statement** (the referees'; FALSE AS WORDED, superseded 2026-12-20: see the correction below): let m = b − 1 ≥ 16,000,000 with 5 ∤ m and m ≢ 2 (mod 4), 1 ≤ x < m, X = x³,
  g = gcd(m, x²) > 1, d = gcd(m, X), Z = m/d. Then (g, d) is one of (3,3), (4,4), (4,8), (7,7), (8,8), (9,9), (9,27). If
  J(x) or K(x) ≥ ⌈m/10⌉, then (i) Q·X = g·m·A + τ with gcd(Q, A) = 1, 1 ≤ Q ≤ 64, 1 ≤ |τ|/g ≤ 300, or (ii) for a listed
  coprime (l, |n|) with l ≤ 7, |n| ≤ 8 and either sign of n, r = Z/gcd(Z, l + nR) is at most the row's cap (all caps
  ≤ 340). The eleven classes lie in branch (i) (Q ≤ 3, |τ|/g ≤ 8).
- **Referee A** (`CHECK-A.md`): PROVED AS STATED (a partial result). The seven margins μ in fixed-point interval
  arithmetic (millionths): (3,3) [4787.3, 4876.6], (4,4) [4558.1, 4635.4], (4,8) [2897.1, 3002.9], (7,7) [5001.6, 5069.1],
  (8,8) [5010.2, 5075.9], (9,9) [5931.8, 5994.0], (9,27) [2019.9, 2108.9]; the smallest, row (9,27), is ≥ 0.0020199
  (the contributor's printed 0.002009); with these parameters the rows fail only near 5.6–10.9·10⁶. A's own caps
  (with its lower bound on μ) are the same as or tighter than the stated ones; with the contributor's printed μ the
  largest r per row is 222, 256, 336, 210, 198, 142, 276 against the stated 222, 260, 340, 210, 198, 142, 276, so the
  stated caps hold as upper caps. `Charge.lean` compiled (exit 0, the contributor's pin; auxiliary steps only: the
  determinant divisibility, the interchange of sums, the positive-part excess). Slip: "B = 32 or 64" (128 and 256 also
  listed in `price.py`, inadmissible, no effect).
- **Referee B** (`CHECK-B.md`): PROVED, WITH THE GAPS FILLED (three, none changes the statement: the reduction keeps
  |τ|/g ≤ 300; α(kP) = √gcd(k, r)·α(P) needs gcd(Z/G, (L + nR)/G) = 1; the exceptional box charge is at the clip),
  conditional on the directed arithmetic of §5 and `cap.py` (A's part). Adversarial test of (3): largest ratio 0.436.
  Controls: all 46,319 distinct non-unit digits with a long end below 10⁶ and all 932,898 E lines of the exact run (by its
  class table) are in branch (i). Above 16,000,000, at six moduli (its table; one sentence of the report says five),
  exact ends of every digit in the (ii) envelope and not in (i), 1,360,586 digits: no long end, longest 0.00067·m.
- **Planning measurements (referees' estimates, not results):** A: roughly 10³–10⁴ candidates per row and base, about
  10¹²–10¹³ candidate digits over the gap; checking each exactly "does not look within reach". B: about 3·10⁵ core-hours
  for branch (ii) alone at 1.0–1.7 ms per digit (M4), with the per-base counts of its table; "not within reach as a direct
  computation over every base".
- **Not checked:** the directed arithmetic of §5 and `cap.py` by B; SL (6)–(7) and XII15 Lemma B(d) (as cited in C12.63);
  `cap.py`'s full dictionaries (A did not run it); B did not compile.
- **What is open now:** Conjecture 12 is still open only for 16,000,000 < b − 1 < 10⁹, and there only for digits that share a factor with b − 1: by C12.59 it remains to show that a non-unit digit with a long end lies in the eleven classes, which by C12.66 means (1) reducing branch (i) to the eleven classes and (2) excluding branch (ii) (claimed by Lumen, issue 97). [superseded 2026-12-19: C12.67–C12.69]
- **Trust:** a written proof by an outside contributor, read twice here, the margins in interval arithmetic by one
  referee; Lean for auxiliary steps; not read by a person. Contributed by Lumen.
- **Since** (2026-12-19 06:34 UTC): branch (ii) is no longer needed (C12.67); branch (i) is reduced by C12.68 and
  C12.69 to the eleven classes and three residual triples for 16,000,000 ≤ m < 10⁹.
- **Correction (2026-12-20 03:39 UTC; `F12S/DESIGN.md` §0, `F12S/AUDIT-STATEMENTS.md` §4):** the statement above puts the seven
  (g, d) rows before the long-end hypothesis, so it reads as a claim about every non-unit digit, which is false: at
  m = 16,000,017 = 11·1,454,547 the digit x = 11 has g = d = 11, in no row. The rows come from XII15 Lemma B(c) (g ≤ 10) under
  the long-end hypothesis. Corrected sentence: "Let m = b − 1 ≥ 16,000,000 with 5 ∤ m and m ≢ 2 (mod 4), 1 ≤ x < m, X = x³,
  g = gcd(m, x²) > 1, d = gcd(m, X), Z = m/d. If J(x) or K(x) ≥ ⌈m/10⌉, then (g, d) is one of (3,3), (4,4), (4,8), (7,7),
  (8,8), (9,9), (9,27), and (i) … or (ii) …." The same slip is in both referees' recordable statements of pull request 96.
  The summary copies in the READMEs, FINDINGS and OPEN already state the rows under the long-end hypothesis. C12.66 is not
  a hypothesis of the Lean assembly (it enters only through C12.67).
- **Since** (2026-12-20 03:39 UTC): the §5 ledger recomputed a third time by a fresh program (`contrib-checks/pr96/RECOMP.md`):
  THE LEDGER HOLDS; all seven margins positive, tightest (9,27) in [.002019913777, .002019913778]; caps at or below the
  contributor's; the ledger first fails just below m ≈ 1.0888·10⁷.

## C12.65 Conjecture 12: with C12.64, no unit digit has a long end for every b − 1 ≥ 16,000,000, of any factorisation: (a) small squares, (b) rational shifts with an exact certificate, (c) the assembly: a contributed proof (Lumen, pull request 94), each part checked twice here (2026-12-19; `contrib/lumen/unit-residuals/`, `contrib-checks/pr94/`)

- **(a) Small squares** (statement of both referees): for m ≥ 16,000,000, a unit x with x² ≡ d (mod m), 1 ≤ |d| ≤ 5, and
  m‖x³/m‖ ≥ 21 has J(x), K(x) < ⌈m/10⌉. A and B: PROVED AS STATED. Margin at m = 16,000,000: ≥ 0.0019589 (A, exact
  rationals; first failure near 8.72·10⁶), +0.001929 at t₀ = 21 (B); at that m, t₀ ≥ 16 would already suffice (both).
- **(b) Rational shifts:** for m ≥ 16,000,000, a unit x, Z ∈ {±1, ±2}, h = m/gcd(m, x − Z): both ends are short if
  |Z| = 1 and h ≤ 100; |Z| = 1, h ≤ 231 and x³ ≡ Z³; |Z| = 2 and h ≤ 64; or |Z| = 2, h ≤ 159 and x³ ≡ Z³. A: PROVED, WITH
  ONE-LINE GAPS FILLED (six, none changes the statement). B: NOT REFUTED (coordinates, grouping and tests re-derived;
  the certificate's logic read; not re-run). Closed by (A's report): |Z| = 1, h = 1 (x = ±1) by XII15 Lemma T; |Z| = 1,
  2 ≤ h ≤ 9 by C12.60 (size condition at most 14,108,672); every other row for 16,000,000 ≤ m < 10⁹, including x = 2 and
  x = m − 2, by the exact certificate; rows with h > 1 and h | u by (a); m ≥ 10⁹ by C12.62.
- **The certificate, run twice:** referee A implemented it again with its own C program (exact 128-bit interval
  arithmetic) and ran all rows: rows 68,027,880, rows sent to (a) 1,092,528, shift bits 4,657,183,832, unresolved 0 — the
  same as the contributor's run. The refinement counts differ, as they may (other k lists, integer bisection, exact
  member tests): bits needing refinement 146,391 (contributor) against 141,734 (A); interval nodes 3,365,551 against
  4,753,186.
- **(c) Assembly:** IF C12.64 holds THEN no unit digit has a long end for any m ≥ 16,000,000: correct as a conditional
  (A and B, case by case).
- **Recorded consequence of C12.64 + C12.65:** for every m = b − 1 ≥ 16,000,000, of any factorisation, no unit digit has a long end (C12.64 with C12.65; written proof with a computed ledger and an exact certificate, each part checked twice, the ledger of pull request 92 recomputed by one referee, the certificate run by the contributor and by one referee; not in Lean; not read by a person; no third reading yet: the chain at 16,000,000 will be read as one argument when the non-unit half is in).
- **Controls:** A: 119 real (m, x) against the definitions, 0 failures. B: 64,598 digits at 27 moduli from 16·10⁶ to
  10⁹, exact ends: no long end, longest 6.41·10⁻⁴·m in the claim's rows.
- **Lean:** `Coordinates.lean` compiled by A against this program's packages (not the author's pin), exit 0; seven local
  identities only (`lift`, `cell`, `address`, `shift`, `stable`, `binomial`, `locate`).
- **Not checked:** C12.64, C12.60, C12.62 and XII15 Lemmas A–C, T beyond their stated forms; B did not re-run the
  certificate or compile; the contributed programs (not run).
- **Trust:** written proof with a computed ledger and an exact certificate, each part checked twice; not in Lean; not
  read by a person. Contributed by Lumen.
- **Since** (2026-12-20 15:26 UTC): part (a) is proved in Lean in a stronger form (C12.77, `small_square`, filling the
  package's `c12_65a`, F12S.9); part (b) unchanged; the written proof remains the record of the argument.
- **Since** (2026-12-20 19:08 UTC): one of the six hypotheses of the Lean package from which `c12_37` and `c12_58` are derived (C12.79, C12.80, F12S.12); unchanged, and still a hypothesis: nothing proves it in Lean. This is not a Lean proof of conjecture 12.

## C12.64 Conjecture 12, unit digits from b − 1 ≥ 16,000,000: a necessary condition for a long end (a short list of shapes): a contributed written proof with a computed ledger (Lumen, pull request 92), checked twice here (2026-12-19; `contrib/lumen/unit-list/`, `contrib-checks/pr92/`)

- **Statement** (the referees'): for m = b − 1 ≥ 16,000,000 (any factorisation) and a unit x with J(x) or K(x) ≥ ⌈m/10⌉,
  with t₀ = m‖x³/m‖ and H_Z = m/gcd(m, x − Z): if t₀ ≤ 20, x³ ≡ Z³ (mod m) for a Z ∈ {±1, ±2} and H_Z ≤ 231 (|Z| = 1) or
  ≤ 159 (|Z| = 2); if t₀ ≥ 21, x² ≡ ±N (mod m) for some 1 ≤ N ≤ 5, or H_Z ≤ 100 for a Z = ±1, or H_Z ≤ 64 for a Z = ±2.
  A necessary condition only.
- **Referee A** (`CHECK-A.md`): PROVED AS STATED; the whole ledger recomputed in interval arithmetic (865 phase cases,
  same caps and D sequence): worst ratio [0.975012, 0.975013] (line (1,6), r = 1, u₀ = 0; claimed ≤ .975107). With the caps
  allowed to move, the argument closes at 14,200,000 and first fails at about 14,100,000. Sharpenings: t₀ ∈ {1, 8} in the
  first case, and gcd(H_Z, 10) = 1; the 100 and 64 are upper caps: the same ledger proves the second case with 36 and 15
  (thin at 36). **Referee B** (`CHECK-B.md`): NOT REFUTED; every structural step re-derived (spacing lemma, row
  maximisation, §3 tails, §4 surcharge, r = H_Z, gcd(r, 10) = 1, §§5–7 coherence and exhaustiveness); caps 231, 159 and
  the §5 caps reproduced; the numerical ledger not redone. Controls: the row DP against exhaustive subsets (4,024
  instances) and real gcd rows (18,138 pairs), 0 mismatches; below 16,000,000 unit long ends stop at m = 900 (all-digit
  run m ≤ 4,000); above, 26,592 digits at 15 moduli: no long end, longest unit end 0.000736·m.
- **Lean:** `Spacing.lean` compiled by A (exit 0); it proves the pair and triple gap bounds only.
- **Planning (B; moot since C12.65):** the unit list has about 130–280 digits per open base, ≈ 6·10⁴–1.3·10⁵ core-hours
  for an exact check over the gap.
- **Not checked:** the author's brute-force controls (A); the ledger by B; TL §3 (8)–(10) as used in §6 by B; B did not
  compile.
- **Trust:** a written proof with a computed ledger by an outside contributor, read twice here, the ledger recomputed by
  one referee; not in Lean beyond the gap bounds; not read by a person. Closed with C12.65. Contributed by Lumen.
- **Since** (2026-12-20 03:39 UTC): the ledger recomputed a third time by a fresh program that did not see the first referee's
  code (`contrib-checks/pr92/RECOMP.md`): THE LEDGER HOLDS; every table reproduced, 865 phase cases; tightest (1,6), r = 1,
  u₀ = 0, ratio in [0.97501282311, 0.97501282312]; holds at 14,440,000, fails at 13,690,000.
- **Since** (2026-12-20 19:08 UTC): one of the six hypotheses of the Lean package from which `c12_37` and `c12_58` are derived (C12.79, C12.80, F12S.12); unchanged, and still a hypothesis: nothing proves it in Lean. This is not a Lean proof of conjecture 12.

## C12.63 Conjecture 12: no nice two-run number in any base with b − 1 ≥ 10⁹; (i) the non-unit classification from 10⁹ and (ii) the synthesis there: a contributed written proof with a finite calculation and a conditional synthesis (Lumen, pull request 90), checked twice here; supersedes C12.55 in range (2026-12-18; `contrib/lumen/spaced-lifts/`, `contrib-checks/pr90/`)

- **(i) Theorem** (the referees' statement): let m = b − 1 ≥ 10⁹ with 5 ∤ m and m ≢ 2 (mod 4), 1 ≤ x < m,
  g = gcd(m, x²) > 1. If J(x) ≥ ⌈m/10⌉ or K(x) ≥ ⌈m/10⌉, then Q·x³ = g·m·A + τ with gcd(A, Q) = 1 and (g; Q; |τ|) one of
  the eleven classes (3;1;9), (4;1;8), (4;1;16), (4;2;16), (7;1;49), (8;1;64), (9;1;27), (9;1;54), (9;2;27), (9;2;54),
  (9;3;27). Label: contributed, checked twice (A: proved as stated, the whole calculation recomputed in exact
  arithmetic, tightest lines cost/margin 0.903 and 0.9185; B: not refuted, 171,152 exact ends of digits outside the
  classes at 34 moduli in [10⁹, 9.6·10⁹], longest 0.0761·m; B did not redo the ledger).
- **(ii) Synthesis (conditional):** IF C12.62 (no unit digit with a long end from 10⁹; it uses C12.60 for x = ±1 + j·m/H,
  2 ≤ H ≤ 24, where 2048(H² + 2)² ≤ 684,204,032 < 10⁹), (i), C12.59 (its range 16,000,000 < m < 9·10¹² contains
  [10⁹, 9·10¹²)), C12.55 (m ≥ 9·10¹²) and XII14 Proposition V (5 | m or m ≡ 2 mod 4), with [C12], THEN no base b with
  b − 1 ≥ 10⁹ has a nice two-run number. Logic checked by both referees: units by C12.62, non-units by (i), so the
  hypothesis of C12.59 holds on [10⁹, 9·10¹²); every input used in its stated form and range. Pull request 86
  (C12.61) is not used.
- **Consequence:** **no nice two-run number in any base with b − 1 ≥ 10⁹**; with the exact run, conjecture 12 is open only
  for 16,000,000 < b − 1 < 10⁹, where it reduces (C12.59) to the classification of long ends (no unit digit with an end ≥ ⌈m/10⌉; long non-unit digits only in the eleven classes) for 16,000,000 < b − 1 < 10⁹.
- **Referee A** (`CHECK-A.md`): §§2–6 recomputed in directed exact arithmetic, every table of the text reproduced; tightest
  analytic line §3 at g = 3 (cost/margin ≤ 0.90296, failing below about 8.64·10⁸), then §6 Q = 3, d = 4 (≤ 0.91854,
  about 8.44·10⁸): the threshold has 14–16 % room in m; 19,720 bridge combinations and the 2,826-triple grid reproduced
  (kept: exactly the eleven); some grid steps are thin ((val/μ)² ≤ 0.999652) but not load-bearing (backed by (11));
  `Translate.lean` compiled (exit 0). Slips: "origin 19999" truncates 19999.99992; (10) is stated weaker than proved.
  **Referee B** (`CHECK-B.md`): the spaced lift, Lemma G divisibilities, (11), the g = 3 bridge, (10) re-derived; the
  ledger of §§2–6 taken from A. Warning (not a gap): the row (4,1,6) reaches 0.0761·m above 10⁹ and 0.0836·m at
  1.44·10⁷ (the law (g − 2Q)/|τ| = 0.0833), so the bar is about 17 % above it; the g = 4 caps are only in `first.py`'s
  output (B re-derived the g = 3 bridge only).
- **Not checked:** C12.60 and C12.62 by these referees; XII15 lemmas and Ranks §1 beyond their stated forms; monotonicity
  between bisection points (A); B's samples are not exhaustive; contributed programs (not run).
- **Supersedes in range:** C12.55 (9·10¹²), which stays as recorded (read a third time at 9·10¹²), and C12.61 (4·10¹⁰).
- **Trust:** contributed (Lumen) on top of this program's XII15 and XII16; written proofs with finite computations; each input checked twice by independent referees here; the two ledgers that decide the cutoff were recomputed in exact arithmetic by one referee each, and the tightest of them holds by 1.6 %; a third reading then read the chain at 10⁹ as one argument and recomputed both ledgers a second time in exact arithmetic (`contrib-checks/pr88/CHECK-C.md`, 2026-12-18 19:43 UTC: holds as recorded, no gap; worst ratio of the unit ledger in [0.98001, 0.98406] over all 354 cases, of the non-unit ledger at most 0.91853); pieces in Lean, not the chain; not read by a human.
- **Since** (2026-12-20 05:08 UTC): the assembly (ii) is proved in Lean in `F12S/conj12s/` (`F12S/conj12s/F12S/Next/Assembly63.lean`), audited (F12S.4); the written proof remains the record of the argument, from its inputs taken as hypotheses.
- **Since** (2026-12-20 19:08 UTC): part (i) is one of the six hypotheses of the Lean package from which `c12_37` and `c12_58` are derived (C12.79, C12.80, F12S.12); unchanged, and still a hypothesis: nothing proves it in Lean. This is not a Lean proof of conjecture 12. Part (ii) rests on C12.55 and so on C12.37 at 2^i (audit INT9, remark R5); only part (i) is a field.

## C12.62 Conjecture 12: from b − 1 ≥ 10⁹ no unit digit has an end ≥ ⌈m/10⌉, for every factorisation of m: a contributed written proof with a finite ledger (Lumen, pull request 88), checked twice here (2026-12-18; `contrib/lumen/two-lifts/`, `contrib-checks/pr88/`)

- **Theorem** (the referees' statement): for every m = b − 1 ≥ 10⁹, with no condition on the factorisation of m (5 | m
  allowed), every digit x with gcd(x, m) = 1 has J(x) < ⌈m/10⌉ and K(x) < ⌈m/10⌉. C12.60 enters only for
  x = ±1 + j·m/H, 2 ≤ H ≤ 24, H | m, gcd(j, H) = 1 (its size condition is at most 684,204,032 < 10⁹); x ≡ ±1 with H = 1
  is XII15 Lemma T; x ≡ ±2 mod m/H with H ≤ 8 is closed inside (§4).
- **Label:** contributed, checked twice (A: proved, the whole ledger of 354 phase cases recomputed in exact arithmetic,
  worst ratio [.98353, .98377]; B: not refuted, foundations re-derived, about 877,000 exact ends at 38 moduli from 10⁹ to
  10¹⁰ with the longest unit end at 0.0000998·m; B did not redo the ledger).
- **Referee A** (`CHECK-A.md`): the two-tent test, the periodization, the shift identity, the §2 cost terms re-derived;
  the four §2 direction rounds recomputed (caps identical to the text); all 354 phase cases and the eight ±2 progression
  bounds in outward-rounded interval arithmetic: every case passes, worst (1, 1) row [0.98353, 0.98377] (the author's
  looser .989243); the ledger fails below m ≈ 6.25·10⁸, and the §2 caps change below about 9·10⁸; `Alias.lean` compiled
  (exit 0; against the program's v4.36.0 packages, not the author's pin). **Referee B** (`CHECK-B.md`): the two-tent test,
  (2), the shift identity, the ten directions (floating point) and the (8) bound re-derived; exhaustive below: every unit
  of every m from 8 to 20,000, unit long ends only up to m = 900; samples at 24 moduli from 10⁷ to 9·10⁸ (longest unit end
  0.00088·m) and at 38 moduli from 10⁹ to 10¹⁰ (longest 0.0000998·m). A control, not a proof.
- **Two gaps to fill in the text (both true):** (1) §4's "m | s₂H²(4i + j)": combining the congruences by multiplying
  gives only s₂Q²H; the stated H² holds by the lcm argument (lcm(s₂Q², H) divides s₂·Q·H ≤ s₂H² since Q | H; s₂H for
  Q = 1) (B), equivalently by a valuation argument using 4R ≡ 1 mod m/H, m/H odd, tested on 299,464 cases (A).
  (2) "(9) ⇒ t² ≥ Δ" for both signs of n needs one line: the other branch is empty because Δ > 0 is required (B; A
  agrees).
- **Not checked:** C12.60 itself; XII15 lemmas and Ranks §1 beyond their hypotheses; B did not redo the ledger (the 354
  cases, the eight ±2 bounds, the constants in (5), §5's tails) and did not compile; contributed scripts (not run).
- **Trust:** a written proof with a finite ledger by an outside contributor, read twice here; the ledger recomputed in
  exact arithmetic by one referee; Lean for three algebraic identities; no human has read it. A third reading with a
  second exact recomputation started 2026-12-18 19:18 UTC (`contrib-checks/pr88/CHECK-C.md` when in). Contributed by
  Lumen.
- **Since** (2026-12-19 01:55 UTC): extended down to 16,000,000 by C12.64 with C12.65.

## C12.61 Conjecture 12: the classification from b − 1 ≥ 4·10¹⁰ (non-units in the eleven classes without C12.60; no long unit digit, five diagonal cases through C12.60): a contributed written proof (Lumen, pull request 86), checked twice here; with C12.59 and C12.55 no nice two-run number from 4·10¹⁰ (superseded in range by C12.63, kept as an independent route) (2026-12-18; `contrib/lumen/short-direction/`, `contrib-checks/pr86/`)

- **Theorem** (the referees' statement): let m = b − 1 ≥ 4·10¹⁰. (a) If 5 ∤ m, m ≢ 2 (mod 4), gcd(x, m) > 1 and an end
  of x is ≥ ⌈m/10⌉, then x is in one of the eleven classes; this does not use C12.60. (b) For every unit digit x (no
  condition on m) J(x), K(x) < ⌈m/10⌉; this uses C12.60 for exactly the five diagonal families g = 1, Q·x³ ≡ ±Q (mod m),
  Q ∈ {1, …, 5}: x = ±1 + a·m/h, 2 ≤ h ≤ 50 (the largest size condition 12,820,488,192 at h = 50 < 4·10¹⁰).
  (ii) With C12.59 (4·10¹⁰ ≤ m < 9·10¹²) and C12.55 (m ≥ 9·10¹²): no nice two-run number for b − 1 ≥ 4·10¹⁰.
- **Referee A** (`CHECK-A.md`): PROVED AS STATED, in two parts (the unit part through C12.60 at the five diagonal
  cases); the whole directed calculation re-done in exact code, the author's counts in every column; binding line first
  pass g = 1 (3.3 % margin), holding down to about 3.74·10¹⁰; `Eliminate.lean` compiled (exit 0). **Referee B**
  (`CHECK-B.md`): PROVED, with one dependency (C12.60); its own first pass and grid: exactly the eleven kept; binding line
  g = 1, margin/cost ≥ 1.0439, holding down to about 3.67·10¹⁰.
- **Slips/differences:** B's diagonal caps R₀ = 16, 2, 2, 2, 2 against the author's (and A's) 17, 3, 2, 2, 2; B's D² at
  g = 3 is 117 against 118. No effect.
- **Not checked:** C12.60 itself (by these referees); XII15 lemmas and the rank lemma beyond their readings; B did not
  compile; the direction bound cannot be tested on real long ends at these sizes.
- **Trust:** a written proof by an outside contributor, read twice here, the calculation recomputed in exact arithmetic by
  one referee and independently by the other; Lean for three algebraic lemmas; no human has read it. Superseded in
  range by C12.63; kept as an independent route from 4·10¹⁰. Contributed by Lumen.

## C12.60 Conjecture 12: units x = ±1 + a·m/h (h ≥ 2) have no end ≥ ⌈m/10⌉ from m ≥ 2048(h² + 2)², which covers XII15 Proposition 6 for every m ≥ 14,108,672; and the diagonal application: a contributed written proof (Lumen, pull request 84), checked twice here (2026-12-18; `contrib/lumen/unit-arcs/`, `contrib-checks/pr84/`)

- **Theorem** (the referees' statement): let h ≥ 2, m = b − 1 = hN ≥ 2048(h² + 2)², 1 ≤ a < h, gcd(a, h) = 1, Z = ±1,
  x = Z + aN with gcd(x, m) = 1. Then J(x) < ⌈m/10⌉ and K(x) < ⌈m/10⌉; at each end a cube digit at some k with
  |k| ≤ √(2m) + 3h² + 1 equals a square digit of the window. At h ∈ {2, 3, 9} this covers XII15 Proposition 6 (stated
  from 10¹²) for every m ≥ 14,108,672. **Diagonal application:** if x is a unit with m | Q(x³ − Z) and m | rQ²(x² − 1),
  then h = m/gcd(m, x − Z) divides gcd(m, rQ²); either x ∈ {1, m − 1} (Lemma T) or x has the form above, so no long end
  once m ≥ 2048(B² + 2)² for any B ≥ rQ². Cited: XII15 Lemmas A, B (g = 1) and T.
- **Referee A** (`CHECK-A.md`): PROVED AS STATED; §§1–3 and the diagonal checked line by line and in exact arithmetic for
  every h ≤ 300 (worst margin of the size chain 1.31·10⁻⁴ at h = 300; the chain first holds at 0.96–0.99 of the bound);
  the construction executed for 1,172 units with every cube–square collision present; 581,636 diagonal cases; `Arcs.lean`
  compiled (exit 0; local lemmas only). Slips: one-line omissions (gcd(m, Q) | D; a closed side and spacing ≤ 1/2).
  **Referee B** (`CHECK-B.md`): PROVED AS STATED; every step re-derived by hand; its own construction checked on 944,640
  ends; 109,064 ends at h = 2…40 above the bound, no long end (longest 0.0039·m); below the bound long ends only at
  m ≤ 480 (h ≤ 6); the proof's construction first fails at 0.07–0.25 of the bound. Largest h allowed: 9 at 1.6·10⁷, 26 at
  10⁹, 66 at 4·10¹⁰, 148 at 10¹², 257 at 9·10¹².
- **Not checked:** XII15 Lemmas A, B, T beyond their statements; the caps of `divisor-ranks` (A checked only rQ² ≤ 45);
  B did not compile; the sweep and the application are in writing only.
- **Trust:** a written proof by an outside contributor, read twice here; Lean for the selection and period steps only;
  no human has read it. Used by C12.61 (h ≤ 50) and C12.62 (h ≤ 24). Contributed by Lumen.

## C12.59 Conjecture 12: what is left is one statement, the classification of long ends for 16,000,000 < b − 1 < 9·10¹²: a conditional reduction, derived independently by both referees of pull request 80 (not a theorem of ours) (2026-12-18; `contrib-checks/pr80/CHECK-A.md`, `CHECK-B.md`)

- **Statement (conditional):** for 16,000,000 < m = b − 1 < 9·10¹² with 5 ∤ m and m ≢ 2 (mod 4): IF every digit with an end ≥ ⌈m/10⌉ lies in one of the eleven classes (in particular no unit digit has such an end), THEN there is no nice two-run number in that base.
- **Inputs:** [C12] (XII2 §0: a nice two-run word [a]^u[c]^v has u + v = ⌈b/5⌉, so one run, hence one end, is
  ≥ ⌈m/10⌉); the class-conditional bounds C12.56 (g = 9) and C12.57 (g = 3, 4, 7, 8) outside their exception shapes; at
  the exception shapes the recorded whole-base results; XII14 Proposition V for 5 | m and m ≡ 2 (mod 4).
- **The exception shapes, each threshold checked against m > 16,000,000:**
  - 3P: C12.16 needs P ≥ 3,700,000; m > 16,000,000 gives P > 5,333,333. Covered.
  - 4P: C12.32 needs P ≥ 4,000,000; m > 16,000,000 gives P > 4,000,000. Covered.
  - 8P: C12.34 needs P ≥ 2,000,000; m > 16,000,000 gives P > 2,000,000. Covered.
  - 9P (excluded from C12.56): C12.13 needs P ≥ 10⁶; m > 16,000,000 gives P > 1,777,777. Covered.
  - 2^e: C12.37 needs e ≥ 24; 2^23 = 8,388,608 < 16,000,000 < 2^24. Covered.
  - 3·2^i: C12.41 needs i ≥ 23; 3·2^22 = 12,582,912 < 16,000,000 < 3·2^23. Covered.
  - m/9 = 2^i·3^j (excluded from C12.56): m = 3^e (C12.35, e ≥ 16; 3^15 = 14,348,907 < 16,000,000), 9·2^i (C12.39 +
    C12.40, i ≥ 21; 9·2^20 = 9,437,184 < 16,000,000), 4·3^j (C12.38, j ≥ 14; 4·3^13 = 6,377,292 < 16,000,000),
    2^i·3^j with i, j ≥ 3 (C12.46 below 10¹⁶, C12.45 above), 2·3^j (Proposition V). Covered.
  - 7·2^i: i ≥ 22 since 7·2^21 = 14,680,064 is inside the exact run (C12.44); 22 ≤ i ≤ 43 by C12.58; i ≥ 44 by the chain
    (C12.53; i ≥ 41 by C12.55). 7·2^40 = 7.70·10¹² < 9·10¹² ≤ 7·2^41, so the range needs only i ≤ 40. Covered.
  No threshold leaves a base of 16,000,000 < m < 9·10¹² out.
- **So what remains of conjecture 12 is one statement:** the classification of long ends (no unit digit with an end ≥ ⌈m/10⌉; long non-unit digits only in the eleven classes) for 16,000,000 < b − 1 < 9·10¹². It is proved from 9·10¹² (C12.54, and from 10¹⁴ by
  C12.51); below 16,000,000 the exact run found no nice number, which does not verify the classification there.
- **What it is not:** it covers only long digits in the listed classes; a long unit digit, or a long digit outside the
  eleven classes, below 9·10¹² is exactly what is not known.
- **Trust:** a conditional statement whose inputs are recorded results with their own labels; the reduction itself was
  derived by two referees independently; no human has read it.
- **Since** (2026-12-18 19:19 UTC): unchanged; with C12.62 and C12.63 (i) its range of interest is now 16,000,000 < m < 10⁹.
  The exact run (C12.44) listed, in every base 10⁶ < b ≤ 1.6·10⁷ with b mod 5 ≠ 1, the digits with an end ≥ ⌈L/2⌉ (L = ⌈b/5⌉; ⌈L/2⌉ ≥ ⌈m/10⌉) that its search found, all in five of the eleven classes or their additions for m ≡ 2 (mod 4), with completeness outside its candidate digits re-checked by a different program at 355 bases; whether the classification over 16,000,000 < b − 1 < 10⁹ could be covered by computation is an open question.
- **Since** (2026-12-19 01:55 UTC): the unit half of its hypothesis holds for every m ≥ 16,000,000 (C12.64 with C12.65);
  what remains is the non-unit half, reduced by C12.66 to its branches (i) and (ii).
- **Since** (2026-12-19 06:34 UTC): for every m = b − 1 with 16,000,000 ≤ m < 10⁹, 5 ∤ m, m ≢ 2 (mod 4), a non-unit digit with a long end lies in the eleven classes or in the three residual triples (C12.66–C12.69; written proofs with computed ledgers and an exact certificate, each checked twice, not in Lean, not read by a person; no third reading yet: the whole chain at 16,000,000 gets one when the residual triples are settled). This does not yet give the hypothesis of C12.59; what is open is the three residual triples (issue 103).
- **Since** (2026-12-19 12:44 UTC): its hypothesis holds in the whole gap (C12.71 (H)); conjecture 12 settled (C12.72).
- **Since** (2026-12-20 05:08 UTC): the assembly is proved in Lean in `F12S/conj12s/` (`F12S/conj12s/F12S/Next/Assembly59.lean`), audited (F12S.4); the written proof remains the record of the argument, from its inputs taken as hypotheses.

## C12.58 Conjecture 12, the 22 bases b − 1 = 7·2^i, 22 ≤ i ≤ 43: every digit has both ends < ⌈.092m⌉, so no nice two-run number; with the exact run and the chain the row 7·2^i is closed for every i: a contributed proof with a finite computation (Lumen, pull request 82), checked twice here, the computation re-run in full here (2026-12-18; `contrib/lumen/seven-dyadic/`, `contrib-checks/pr82/`)

- **Theorem** (the referees' statement): for m = b − 1 = 7·2^i, 22 ≤ i ≤ 43, every digit has J(x), K(x) < L′ = ⌈.092m⌉,
  and < E = ⌈.09m⌉ except possibly the low end of x = 122,067,316,497 at i = 36; so no nice two-run number in these
  bases (2(L′ − 1) < ⌈b/5⌉ at all 22 exponents). It assumes no classification and uses no pending pull request.
- **Coverage of the row:** i ≤ 21 inside the exact run (7·2^21 + 1 = 14,680,065 ≤ 16,000,000; C12.44); 22 ≤ i ≤ 43 here;
  i ≥ 44 by C12.53 (7·2^43 = 6.16·10¹³ < 10¹⁴ ≤ 7·2^44). So the row 7·2^i has no nice two-run number for every i.
- **The i = 36 end** (m = 481,036,337,152, x = 7·17,438,188,071, x³ ≡ 49 mod m): below L′; the contribution's witness
  gives ≤ 0.091503m (A, recomputed exactly); B's exhaustive scan finds the first square–cube collision earlier, so the end
  is < 0.091216·m. Whether it is below ⌈.09m⌉ is open (no exhaustive cube–cube search) and immaterial to the claim.
- **Referee A** (`CHECK-A.md`): PROVED AS STATED; the necessary list re-derived, every constant recomputed exactly at all
  22 exponents (thinnest §2 margin: d = 7 cost .486464 against ½, 2.7 %); the finite computation re-run in full with its
  own generator and certifier: 428,420 digits, all 856,840 ends certified, exactly one above E (the i = 36 end); brute
  force at i = 7–13 (controls); `Wall.lean`, `Spacing.lean` compiled. **Referee B** (`CHECK-B.md`): PROVED AS STATED;
  brute force over every digit at i = 22 and i = 23 (no end reaches E) and at every i ≤ 21; its own list (same counts)
  and a certifier over a superset (5,982 digits per exponent) at every i = 24–43: only the i = 36 low end left.
- **B's caution (recorded):** the family x = 7y with 49y³ ≡ ±7 (mod m) has ends near .09m along the row (0.0955 at
  i = 16, 0.0999 at i = 18, 0.0970 at i = 20, 0.0897 at i = 22, at i = 36 as above); the 22 exponents happen to fall below
  L′. This is a finite check, not a pattern that extends.
- **Slips:** the contribution's i = 36 witness is not the first collision (B); counts of witness types depend on the
  search (A).
- **Not checked:** XII5 Lemmas 3–9, XII16 Lemmas 1–2 and Corollary 5(b) themselves (cited, hypotheses checked); the exact
  length of the i = 36 end; the contributed programs (not run); B did not compile.
- **Trust:** a proof by an outside contributor with a finite computation, read twice independently here, the computation
  re-run in full here by separate code and two exponents by brute force; Lean for local wall steps only; no human has read
  it. Contributed by Lumen.
- **Since** (2026-12-20 19:08 UTC): a WEAKER statement (bar m/10, not 0.092·m) is derived in Lean from six other recorded results taken as hypotheses (C12.64, C12.65 (b), C12.67, C12.68, C12.69 (below 10⁹) and C12.63 (i) (from 10⁹)) by the contributed `Lumen.Seven.c12_58` (pull request 136, C12.80); it gives exactly the field `c12_58`, which is DERIVED in the package, not proved outright (F12S.12). This entry's certifier run is no longer an input of the main theorem and remains an independent second route; its sharper bar 0.092·m is not derived.

## C12.57 Conjecture 12, CLASS-CONDITIONAL: for b − 1 > 16,000,000 (5 ∤ m, m ≢ 2 mod 4) a digit assumed in one of the six classes with g = 3, 4, 7, 8 has two equal cube labels in every window of 49m/500, outside an exception table: a contributed proof (Lumen, pull request 80), checked twice here; it classifies no digit and by itself closes no base (2026-12-18; `contrib/lumen/six-classes/`, `contrib-checks/pr80/`)

- **Theorem** (the referees' statement): let m = b − 1 > 16,000,000 with 5 ∤ m and m ≢ 2 (mod 4), and let x be a digit with
  g = gcd(x², m) and Q·x³ = g·m·A ± T, (g; Q; T) one of (3;1;9), (4;1;8), (4;2;16), (4;1;16), (7;1;49), (8;1;64). Then
  every window [a, a + 49m/500), a ∈ ℤ, contains two equal cube labels, so J(x) ≤ ⌈49m/500⌉ − 1 and
  K(x) ≤ ⌈49m/500⌉ + 5, both < ⌈m/10⌉, except at these shapes (P prime):

  | class | exceptions |
  |---|---|
  | (3;1;9) | 3P, 3·2^i |
  | (4;1;8), (4;2;16) | 4P, 8P, 2^i, 3·2^i |
  | (4;1;16) | 4P |
  | (7;1;49) | 7·2^i |
  | (8;1;64) | none |

- **CLASS-CONDITIONAL:** it bounds digits assumed to lie in these classes; it classifies no digit and by itself closes no base. Against XII16 Theorem L: 3·2^i is added
  to (4;1;8) (a weaker claim); for (4;2;16) the family 2^e·H, H ≤ 21,510, is cut down to 2^i and 3·2^i (new, by
  `small_four` and the walls).
- **Referee A** (`CHECK-A.md`): PROVED AS STATED (class-conditional); the zero-residue chain, the divisor choice for every
  m, the placement and the end dictionary checked in writing (tightest width .0963m < .098m); 42 moduli up to 1.8·10¹³
  replayed, 0 failures; brute force shows the exceptions are real; `Short.lean`, `Scaled.lean` compiled (`scaled`: the
  wall step; `small_four`: the whole case 4·2^e·H, 7 ≤ H ≤ 255). Slips: a bound stated for g = 7 used for g = 3; c = 17
  where only c = 9 occurs. **Referee B** (`CHECK-B.md`): PROVED AS STATED (class-conditional), as far as B checked it;
  every size inequality recomputed; 507 digits at 82 moduli, about 5.65·10¹⁰ window starts: no window without a
  collision outside the exceptions (tightest 12P at m/12 + 7); the exceptions reach the bar. Slip: NOTES cites C12.46
  where the rows C12.37 and C12.41 are meant.
- **Not checked:** all window starts at real sizes (period 2m²); nothing scanned above 5.4·10⁸ (B); XII16 Lemma 1 and
  `Wall.lean` not re-derived (B); B did not compile; the contributed programs (not run).
- **Derived by both referees:** the reduction C12.59.
- **Trust:** a class-conditional proof by an outside contributor, read twice independently here; Lean for the wall step
  and one sub-case; no human has read it. Contributed by Lumen.
- **Since** (2026-12-20 05:08 UTC): proved in Lean in `F12S/conj12s/` (`F12S/conj12s/F12S/C57/`), audited (F12S.5); the written proof remains the record of the argument.
- **Since** (2026-12-20 17:35 UTC): its Lean proof now also closes the class (4; 2; 16) above 9·10¹² in the derivation, replacing C12.55b there (F12S.11).

## C12.56 Conjecture 12, CLASS-CONDITIONAL: for b − 1 > 16,000,000 (5 ∤ m, m/9 composite with a prime factor other than 2 and 3) a digit assumed in one of the g = 9 classes has two equal cube labels in every window of m/12: a contributed proof, collision step in Lean (Lumen, pull request 78), checked twice here; it classifies no digit and by itself closes no base (2026-12-18; `contrib/lumen/nine-translates/`, `contrib-checks/pr78/`)

- **Theorem** (the referees' statement): let m = b − 1 > 16,000,000 with 5 ∤ m, 9 | m, and m/9 composite with a prime
  factor other than 2 and 3; let x have gcd(x², m) = 9 and Q·x³ = 9mA ± T with (Q, T) a g = 9 class ((1,27), (1,54),
  (2,27), (2,54); (3,27) is empty here, mod 81, both referees). Then for every integer a there are a ≤ i < j < a + m/12
  with Z(i) = Z(j), so J(x) ≤ ⌈m/12⌉ − 1 and K(x) ≤ ⌈m/12⌉ + 5, both < ⌈m/10⌉. Excluded: m = 9P and m/9 = 2^i·3^j.
- **CLASS-CONDITIONAL:** it bounds digits assumed to lie in a class; it classifies no digit and by itself closes no base.
- **Referee A** (`CHECK-A.md`): PROVED AS STATED; `nine_translates` compiled with its dependencies (exit 0, standard
  axioms), the label equals XII16's Z at every integer position, the written divisor choice gives a certificate for every m
  in the claim (tightest size margin 0.12 % at m just above 1.6·10⁷); 20 moduli to 10⁹, no window without a collision.
  Slips (wording only): the H-prime-to-6 certificate is not named; H is not identified in one sentence. **Referee B**
  (`CHECK-B.md`): PROVED, WITH THE GAPS FILLED: the large- and small-cofactor branches derived independently; the branch
  7 ≤ H ≤ 60 was not derived by B (it rests on A's Lean compile and B's tests); 616 tasks on 79 moduli, 1.72·10¹¹ window
  starts, no window without a collision (tightest 2P, run/W = 2/3).
- **Not checked:** the proofs inside Lean were not re-derived (the compile carries them); XII5 Lemma 1(c) / XII16 (E) not
  re-read; the contributed programs (not run).
- **Used by:** the reduction C12.59.
- **Trust:** a class-conditional proof by an outside contributor, read twice independently here; the collision step in
  Lean (compiled here), the divisor choice and the end dictionary in writing; no human has read it. Contributed by Lumen.
- **Since** (2026-12-20 05:08 UTC): proved in Lean in `F12S/conj12s/` (`F12S/conj12s/F12S/Next/C56.lean`, from the contributed `nine_translates`), audited (F12S.4); the written proof remains the record of the argument.
- **Since** (2026-12-20 17:35 UTC): its Lean proof is one of the inputs of `c12_55_holds'` (F12S.11).

## C12.55 Conjecture 12: no nice two-run number in any base with b − 1 ≥ 9·10¹²: a conditional synthesis (Lumen, pull request 76 (ii)), the logic checked by two referees; supersedes C12.53 in range (2026-12-18; `contrib/lumen/divisor-ranks/`, `contrib-checks/pr76/`)

- **Statement (conditional):** IF the inputs below hold, THEN no base b with b − 1 ≥ 9·10¹² has a nice two-run number.
  **Re-proved at 9·10¹²:** C12.54 (unit digits, the eleven classes, Corollary 12 for m₆ > 10,560); the g = 9 collision for
  7 ≤ m₆ ≤ 10,560 with R ≥ 7,000·H (`Hit.lean`, `nine`; 9·7,000·10,560² = 7,025,356,800,000 < 9·10¹²); the class
  (4; 2; 16) at the bar ⌈m/10⌉ (C12.47 §§1.2–4 with §1.1 replaced by a zero-mode test, r ≤ 21); the row 7·2^i for i ≥ 41
  (C12.49's argument with new rows; 7·2^40 = 7.70·10¹² < 9·10¹² ≤ 7·2^41). **Cited in their own ranges:** XII14
  Proposition V; XII16 Theorem L₀ with its table and Proposition L′ (from 1.02·10¹⁰), [C3], [C4], [C8], [C9] (P ≥ m/9 ≥
  10¹²); XII15 Lemma T and Proposition 6 (from 10¹²); the rows C12.35 (3^e, e ≥ 16), C12.37 (2^e, e ≥ 24), C12.38
  (4·3^j, j ≥ 14), C12.39 + C12.40 (9·2^i, i ≥ 21), C12.41 (3·2^i, i ≥ 23); C12.46 (2^i·3^j, i, j ≥ 3,
  1.6·10⁷ < m < 10¹⁶) and C12.45 (m ≥ 10¹⁶).
- **Logic checked by two referees:** every open (class, shape) cell left by Theorem L₀'s table and Proposition L′ at
  m ≥ 9·10¹² lands in exactly one input, used in its stated range or re-proved at 9·10¹² (`CHECK-A.md`: "the LOGIC IS
  CORRECT"; `CHECK-B.md`: "PROVED AS A CONDITIONAL STATEMENT").
- **Consequence:** no nice two-run number in any base with b − 1 ≥ 9·10¹²; with the exact run, conjecture 12 is open only
  for 16,000,000 < b − 1 < 9·10¹² (and there it reduces to one statement, C12.59).
- **The re-proofs, numerically:** §5.1 (A: the condition holds up to H = 11,952); §5.2 (zero mode .12075 against cost
  ≤ .00723; the tightest size check 9·98/N = 0.000294 < .0003); §5.3 (all seven rows; the β row, Q ≥ 4, is the tightest:
  A ratio [1.0397, 1.0468], failing below about 8.2·10¹²; B ≥ 1.0423 at 9·10¹² and ≥ 1.302 at 7·2^41; it is used only at
  m = 7·2^i ≥ 1.54·10¹³).
- **Not checked:** the threshold-free algebra of C12.47 §§1.2–4 and C12.49 §§1–5 (cited as read there); C12.47's §4.1
  table (B); the cited rows and cofactor theorems; no exact digit controls near 9·10¹².
- **Supersedes in range:** C12.53 (10¹⁴), which stays as recorded.
- **Trust:** contributed (Lumen) on top of this program's XII15 and XII16; written proofs with finite computations; checked twice by independent referees here, the tight inequalities in exact arithmetic by both; the chain has the structure of C12.53, which was read a third time as one argument at 10¹⁴ (`contrib-checks/pr72/CHECK-C.md`); the chain at 9·10¹² and the reduction C12.59 were then read a third time as well (`contrib-checks/pr76/CHECK-C.md`, 2026-12-18 14:27 UTC: both hold as recorded; every leaf closes at 9·10¹² and no base or class falls through the reduction; tightest inequality, the unit diagonal at Q = 1, r = 5, at least 1.4 % in that reading's one-sided rigorous arithmetic, 1.6–1.7 % in the first two referees'); pieces in Lean, not the chain; not read by a human.
- **Since** (2026-12-18 19:19 UTC): superseded in range by C12.63 (from 10⁹); this entry stays as recorded (read a third
  time at 9·10¹², `contrib-checks/pr76/CHECK-C.md`).
- **Since** (2026-12-20 05:08 UTC): the three re-proofs have entries of their own (C12.55a–c). C12.55's STATEMENT is proved in Lean in `F12S/conj12s/` (`F12S/conj12s/F12S/C55/Assembly.lean`), audited (F12S.6), from C12.62 and C12.63 (i) in place of C12.54 (a), (b), with the other inputs as recorded; not a formalisation of the recorded synthesis as written; the written proof remains the record of the argument.
- **Since** (2026-12-20 17:35 UTC): its §5.2 with C12.47 (C12.55b) is no longer an input of the Lean derivation: C12.55's statement is proved in Lean without it (`c12_55_holds'`, F12S.11) from C12.57 and C12.56 and the rows; the written chain is unchanged.
- **Since** (2026-12-20 19:08 UTC): pull request 132 (C12.78) proves in Lean that the class (4; 2; 16) has no long digit at m ≥ 9·10¹² when m/2 has an odd divisor 7 ≤ t ≤ 3000; none of the four shapes m = 4P, 8P, 2^i, 3·2^i left of C12.55b's field has one, so C12.55b stays NOT proved in Lean and unused there. This is not a Lean proof of conjecture 12.

## C12.54 Conjecture 12: from b − 1 ≥ 9·10¹² no unit digit has a long end, a long digit lies in the eleven classes (5 ∤ m, m ≢ 2 mod 4), and Corollary 12 holds for m₆ > 10,560: a contributed written proof (Lumen, pull request 76 (i)), checked twice here, the tight inequalities in exact arithmetic by both (2026-12-18; `contrib/lumen/divisor-ranks/`, `contrib-checks/pr76/`)

- **Theorem** (the referees' statement): for every m = b − 1 ≥ 9·10¹²: (a) no digit x with gcd(x, m) = 1 has J(x) or
  K(x) ≥ ⌈m/10⌉; (b) if 5 ∤ m and m ≢ 2 (mod 4), a digit with an end ≥ ⌈m/10⌉ satisfies Q·x³ = g·m·A + τ, gcd(Q, A) = 1,
  with (g; Q; |τ|) one of (3;1;9), (4;1;8), (4;1;16), (4;2;16), (7;1;49), (8;1;64), (9;1;27), (9;1;54), (9;2;27),
  (9;2;54), (9;3;27); (c) hence XII16 Corollary 12 from 9·10¹² (no nice two-run number when m₆ > 10,560; with L₀, L′
  from 1.02·10¹⁰, Proposition V, [C3], [C4], [C8], [C9] at P ≥ m/9 ≥ 10¹²). Cited in their own ranges: XII15 Lemmas A–H,
  Corollaries A, D, R′, Lemma T, Proposition 5′'s algebra, Proposition 6 (from 10¹²).
- **New ingredient:** a rank lemma for three and four divisors in a block (`Ranks.lean`: `rankThree`, `rankFour`),
  giving a weighted estimate (1) for the off-line modes.
- **Tight margins in exact arithmetic** (ratio margin/cost as an interval):

  | line | A | B | fails below about |
  |---|---|---|---|
  | unit diagonal Q = 1, r = 5 | [1.01628, 1.01748] | [1.01719, 1.01745] | 2.83·10¹² (A), 2.69·10¹² (B) |
  | unit first pass, g = 1 (sets the cutoff) | [1.051, 1.092] | [1.060, 1.085] | 7.71·10¹² (A), 7.49·10¹² (B) |
  | unit (Q, t) = (4, 4) | [1.116, 1.178] | [1.134, 1.163] | 6.70·10¹² (A), 6.43·10¹² (B) |

  The (4, 4) row's plateau slack is 10⁻⁶ (both).
- **Referee A** (`CHECK-A.md`): PROVED AS STATED; every ledger line recomputed in exact rational arithmetic with rigorous
  tails (60+ rows pass); the rank lemma and formula (1) derived independently; 279,778 windows attacked, no violation;
  `Ranks.lean`, `Hit.lean` compiled (exit 0, standard axioms). Slips: §6's tail factor looser than needed. **Referee B**
  (`CHECK-B.md`): PROVED AS STATED; the rank lemma proved independently and tested on 1.54·10⁹ sets; unit lines and
  diagonal in directed-rounding arithmetic (N = 20,000 + rigorous tails). Slip: the Q = 2 diagonal cap is 6, not 7.
- **Not checked:** XII15/XII16 lemmas beyond their hypotheses; `test.py` (not run); B did not compile; no digit-level
  controls near 9·10¹².
- **Trust:** a written proof by an outside contributor, read twice independently here, the tight inequalities in exact
  arithmetic by both; Lean for the rank lemma (and `Hit.lean` for C12.55) only; no human has read it. Its §5 is C12.55.
  Contributed by Lumen.
- **Since** (2026-12-18 19:19 UTC): superseded in range by C12.62 (units) and C12.63 (i) (non-units), from 10⁹.

## C12.53 Conjecture 12: no nice two-run number in any base with b − 1 ≥ 10¹⁴; with the exact run, open only for 16,000,000 < b − 1 < 10¹⁴: three conditional syntheses (Lumen, pull requests 68 §6, 70 §6, 72 §5), each input recorded with its own label, the logic of each checked by two referees (2026-12-18; `contrib/lumen/heavy-seven/`, `contrib/lumen/unit-cutoff/`, `contrib/lumen/joint-cutoff/`, `contrib-checks/pr68/`, `pr70/`, `pr72/`)

- **(S1) At 2·10¹⁷** (pull request 68 §6). IF XII14 Proposition V (5 | m or m ≡ 2 mod 4: no nice number; written, checked
  twice); XII15 Theorem S(a) from 10¹⁶ and (b) from 2·10¹⁷ (C12.42, written, checked twice); XII16 Theorem L, its table,
  Proposition L′ and Corollary 12 with [C3], [C4], [C8], [C9] at m ≥ 2·10¹⁷ (C12.43, written, checked three times; the
  cofactor theorems with their own labels); the rows C12.35 (3^e, e ≥ 16), C12.37 (2^e, e ≥ 24), C12.38 (4·3^j, j ≥ 14),
  C12.39 + C12.40 (9·2^i, i ≥ 21), C12.41 (3·2^i, i ≥ 23) (contributed, checked twice or three times); C12.45 (2^i·3^j,
  i, j ≥ 3, m ≥ 10¹⁶; contributed, checked three times); C12.47 ((4; 2; 16) from 10¹⁶; contributed, checked twice);
  C12.48 (g = 9, 7 ≤ m₆ ≤ 31,886, from 10¹⁶; contributed, checked twice); C12.49 (7·2^i ≥ 2·10¹⁷; contributed, checked
  twice) — THEN no base b with b − 1 ≥ 2·10¹⁷ has a nice two-run number. logic checked by two referees: every open cell of Theorem L's table lands in exactly one input, used in its stated form and range (`pr68/CHECK-A.md`, `CHECK-B.md`).
  Every input is used in its stated form and range.
- **(S2) At 10¹⁶** (pull request 70 §6). IF C12.50 (unit digits from 10¹⁶, and Corollary 12 from 10¹⁶ for m₆ > 10,560;
  contributed, checked twice; with S(a) from 10¹⁶, V, XII16 L₀ from 1.02·10¹⁰, L′, [C3], [C4], [C8], [C9] with
  P ≥ m/9 > 1.1·10¹⁵); the five rows as in (S1); C12.45; C12.47; C12.48; and C12.49 **extended to m = 7·2^i ≥ 10¹⁶
  (i ≥ 51)** — THEN no base b with b − 1 ≥ 10¹⁶ has a nice two-run number. logic checked by two referees: every open cell of Theorem L's table lands in exactly one input, used in its stated form and range, except the one extended use: C12.49
  at 10¹⁶ is NOT its stated range (2·10¹⁷); both referees of pull request 70 recomputed its seven numerical rows at 10¹⁶
  (all hold; left/cost 3.10–15.92 in B's run) and its other size uses, and found no other size use; its algebra is
  unchanged (`pr70/CHECK-A.md`, `CHECK-B.md`).
- **(S3) At 10¹⁴** (pull request 72 §5). IF C12.51 (i) (unit digits from 10¹⁴, the eleven classes, Corollary 12 from 10¹⁴
  for m₆ > 10,560; contributed, checked twice; with XII16 L₀, L′ (from 1.02·10¹⁰), V, [C3], [C4], [C8], [C9] (P ≥ m/9 ≥
  1.1·10¹³), XII15 Proposition 6 (from 10¹²) and Lemma T, at their own thresholds); the five rows as in (S1) (thresholds
  below 5·10⁷); C12.46 (2^i·3^j, i, j ≥ 3, 1.6·10⁷ < m < 10¹⁶; contributed, checked twice, computation re-run) and C12.45
  (m ≥ 10¹⁶) for the family 2^i·3^j; C12.47 §§1.2–4 **with its §1.1 replaced** by pull request 72's zero-mode test at the
  bar .1 (giving the line ±(1, −1) and m | 4r(X − 4x); every size use of §§2–4 re-checked at N = √m ≥ 10⁷); C12.48's Lean
  theorem `nine` (size-free) **with its size hypothesis** R = m/(9H) ≥ 50,000·H checked at 10¹⁴ for 7 ≤ H ≤ 10,560 (its
  written passage citing S(a) at 10¹⁶ replaced by C12.51 (i)(b)); C12.49 **re-proved at 10¹⁴** (i ≥ 44) with pull request
  72's error bound and new progression lengths (all rows re-checked) — THEN no base b with b − 1 ≥ 10¹⁴ has a nice two-run
  number. logic checked by two referees: every open cell of Theorem L's table lands in exactly one input, used in its stated form and range; the extended or re-proved uses are the three named in bold, each re-checked by both referees of pull
  request 72 (`pr72/CHECK-A.md`, `CHECK-B.md`).
- **Consequence:** no nice two-run number in any base with b − 1 ≥ 10¹⁴; with the exact run (C12.44), conjecture 12 is open only for 16,000,000 < b − 1 < 10¹⁴.
- **Supersedes in range:** C12.43 (2·10¹⁷ outside the heavy-smooth family), C12.26 (10^72,000) and C12.24 (10^5,592,406,
  which stays the lowest threshold IN LEAN). (S1) and (S2) are kept: they use fewer extended inputs.
- **Not checked by these referees:** the inputs themselves (each has its own entry and readings); XII15 and XII16 lemmas
  beyond their readings; no interval arithmetic for the 10¹⁴ ledgers (floating point with rigorous tails; least margin
  ratio 1.26–1.28); exact ends near 10¹⁴ (out of reach).
- **Trust:** contributed (Lumen) on top of this program's XII15 and XII16; written proofs with finite computations; each input checked twice by independent referees here (C12.45 three times), the logic of each synthesis by two; a third reading of the whole chain at 10¹⁴ as one argument found no gap (`contrib-checks/pr72/CHECK-C.md`, 2026-12-18 06:14 UTC: every leaf of the case tree has exactly one closing statement, each input used inside its range; tightest inequality, the diagonal exclusion at Q = 1, r = 5 at 10¹⁴, holds by at least 1.8 % in exact arithmetic); pieces in Lean (the local lemmas of the contributions and C12.52), not the chain; not read by a human.
- **Since** (2026-12-18): superseded in range by C12.55 (from 9·10¹², contributed, logic checked by two); this entry stays
  as recorded.

## C12.52 Conjecture 12: XII16 Lemmas 1–3, Proposition 4 and its two sufficient tests in Lean (integer form): contributed (Lumen, pull request 74); Lean, statements audited by one referee (2026-12-18; `contrib/lumen/two-pair/`, `contrib-checks/pr74/`)

- **Statement** (referee A): in Lean (Mathlib v4.36.0, `fc4f59e`; axioms ⊆ {propext, Classical.choice, Quot.sound}): for
  all integers with m > 0, m = D·N, q·X = m·ζ + τ, τ(s − 1) + 2ζ = N·t, and the wall parity (s even, or s odd, qD odd and
  t even): Lemma 1 (`pair`, `pair_raw`, `indices`) for every j ≡ s (mod 2); Lemma 2 (`miss`) for any integer drift,
  without jε < 1; Lemma 3 (`left_difference`) as an exact integer identity before reduction mod 1, with the parity claims
  (`even_halfTerm`); Proposition 4 (`criterion`) for all i, j ≥ 0 of the parity of s, without j₁ < j₂ and without
  j₂ε < 1; the two tests (`even_far`: H even and ‖Ω‖ ≥ pε; `double_far`: ‖2Ω‖ ≥ 2pε). The digit is ⌊b·P/T⌋ mod b with
  Euclidean division, T = 2m³, and equals Z(k) of XII16 §1 for every integer k (`digit_eq` plus the written step
  φ = (P mod T)/T).
- **Referee A** (`CHECK-A.md`): PROVED AS STATED in Lean, and the Lean statements are the statements of XII16 Lemmas 1, 2,
  3, Proposition 4 and its two tests, read through the dictionary of `NOTES.md` (checked line by line and tested): every
  Lean hypothesis is implied by the paper's, every Lean conclusion implies the paper's. Scan clean; `Wall.lean` compiled
  (exit 0, warnings as errors); independent exact tests (dictionary 17,784 cases; Lemma 1 113,310; walls 56,655;
  Proposition 4 at 3,061 applying instances; `two_misses` exhaustively, 4.37 M cases), 0 failures; the XII16 §0 example
  reproduced. Slip (harmless): NOTES says nine printed axiom lists (ten with `pair_raw`).
- **In writing only:** the rational reading of the integer statements (the dictionary, one line each); Corollary 5, the
  "data form fails" analysis, Propositions 6 and 7, §§4–8; the identification Z(k) ↔ cube digits ([X5.1], cited).
- **Not checked:** Lemma W of XII-14 as a special case (not stated in Lean); non-vacuity in Lean (tested numerically
  only); `test.py` not run. One referee only.
- **Trust:** Lean, statements audited by one referee. Contributed by Lumen.

## C12.51 Conjecture 12: from b − 1 ≥ 10¹⁴ no unit digit has a long end, a long digit lies in the eleven classes (5 ∤ m, m ≢ 2 mod 4), and Corollary 12 holds for m₆ > 10,560: a contributed written proof (Lumen, pull request 72 (i)), checked twice here (2026-12-18; `contrib/lumen/joint-cutoff/`, `contrib-checks/pr72/`)

- **Theorem** (the referees' statement): let m = b − 1 ≥ 10¹⁴ and 1 ≤ x ≤ m − 1. (a) If gcd(x, m) = 1 then J(x),
  K(x) < ⌈m/10⌉ (no condition on m). (b) If 5 ∤ m, m ≢ 2 (mod 4) and J(x) or K(x) ≥ ⌈m/10⌉, then Q·x³ = g·m·A + τ,
  gcd(Q, A) = 1, g = gcd(x², m), with (g; Q; |τ|) one of the eleven classes (3;1;9), (4;1;8), (4;1;16), (4;2;16),
  (7;1;49), (8;1;64), (9;1;27), (9;1;54), (9;2;27), (9;2;54), (9;3;27). (c) Hence XII16 Corollary 12 for every m ≥ 10¹⁴
  with m₆ > 10,560 (through XII16 Theorem L₀ from 1.02·10¹⁰, Proposition L′, XII14 V, [C3], [C4], [C8], [C9] with
  P ≥ m/9 > 1.1·10¹³). It does not use Theorem S below its thresholds: both passes are re-run at 10¹⁴; it cites XII15
  Lemmas A–H, R′, the proofs of Propositions 1–3, 5′, 7, and Lemma T and Proposition 6 at their own thresholds.
- **New ingredient:** a reduced modulus Z = m/gcd(m, Q²X) with the block lemma of pull request 70 (all but two l per
  block of 100 cost 10·(dQ²/m)^{1/3}); `Reduced.lean` proves the reduced-denominator criterion, the gcd factor and the
  axis bound.
- **Referee A** (`CHECK-A.md`): PROVED AS STATED; all 45 ledger lines at 10¹⁴ hold; binding line unit pass 2,
  (Q, t) = (4, 4), ratio 1.267, failing below m ≈ 5.57·10¹³ (5.46·10¹³ with 40,000 terms); exact tests on 14,760
  (m, x, Q), 0 failures; `Reduced.lean` compiled (exit 0, standard axioms). Slips: the diagonal cap is 9, not 10, with
  40,000 terms; §5's R ≤ 22, H ≤ 968: in fact R ≤ 21. **Referee B** (`CHECK-B.md`): PROVED AS STATED; its own ledger
  (N = 200,000), at least 27 % slack on every cost; binding Q = t = 4 fails below ≈ 5.4·10¹³; exact controls on 243,780
  cases, 0 failures. Slips: §5's "r ≤ 22" is loose (r ≤ 4 with exact gcd weights, so R ∈ {1, 3}); §1's "Q ≤ 80" (the
  passes use 60).
- **Not checked:** XII15/XII16 lemmas themselves (their readings); `bounds.py`, `test.py` (not run); B did not compile;
  interval arithmetic (both ledgers floating point with rigorous tails); exact ends near 10¹⁴.
- **Trust:** a written proof by an outside contributor, read twice independently here; Lean for three algebraic lemmas
  only; no human has read it. Its §5 (the synthesis at 10¹⁴) is C12.53 (S3). Contributed by Lumen.

## C12.50 Conjecture 12: from b − 1 ≥ 10¹⁶ no unit digit has a long end, and Corollary 12 holds from 10¹⁶ for m₆ > 10,560: a contributed written proof (Lumen, pull request 70 (i) and §5), checked twice here (2026-12-18; `contrib/lumen/unit-cutoff/`, `contrib-checks/pr70/`)

- **Theorem** (the referees' statement): (1) for every m = b − 1 ≥ 10¹⁶ and every x with 1 ≤ x < m, gcd(x, m) = 1:
  J(x) < ⌈m/10⌉ and K(x) < ⌈m/10⌉ (XII15 Theorem S(b) with 2·10¹⁷ replaced by 10¹⁶). (2) Corollary 12 from 10¹⁶: every
  base with m ≥ 10¹⁶ and m₆ > 10,560 has no nice two-run number (inputs: (1), XII15 Theorem S(a) from 10¹⁶, XII14
  Proposition V, XII16 Theorem L₀ (from 1.02·10¹⁰), Proposition L′, [C3], [C4], [C8], [C9] with P ≥ m/9 > 1.1·10¹⁵).
- **New ingredient:** a three-divisor block lemma (no three gcds > L·m^{1/3} in a block of L), replacing Corollary D's
  off-line estimate in XII15 Proposition 1's first pass; `Block.lean` (`triple`, `block`, `diagonal`).
- **Referee A** (`CHECK-A.md`): PROVED AS STATED (both); ledger recomputed in integer fixed point with upward rounding
  at 10¹⁶ (every line holds); smallest relative margin the diagonal exclusion Q = 1, r = 5 (3.6 %, independent of m);
  binding m-dependent line Q 8–15, least m ≈ 7·10¹⁵; block lemma tested (112,500 translates, 4,000 CRT constructions,
  200,000 triples: never three; the divisibility is sharp); `Block.lean` compiled (exit 0). Slips: `bounds.py` tails
  coarse but rigorous; NOTES' axiom list for `diagonal` is a superset. **Referee B** (`CHECK-B.md`): (1) PROVED AS
  STATED, §5 PROVED; the lemma tested exhaustively for m ≤ 40 and on every cyclic window for m ≤ 2,000 (19,974,680
  windows): never three; its ledger (floating point) holds; pass 1 alone would hold down to ≈ 2.0·10¹⁴. Remarks: a loose
  bound in §2; XII16's "> 2·10¹⁶" becomes "> 1.1·10¹⁵" at 10¹⁶, harmless.
- **Not checked:** XII15 Proposition 6 / Lemma U and its 17,656-class table (cited); interval evaluation (B floating
  point); B did not compile.
- **Trust:** a written proof by an outside contributor, read twice independently here; Lean for the block lemma and two
  identities only; no human has read it. Extended to 10¹⁴ by C12.51. Its §6 (the synthesis at 10¹⁶) is C12.53 (S2).
  Contributed by Lumen.

## C12.49 Conjecture 12, b − 1 = 7·2^i ≥ 2·10¹⁷: a nice two-run number has no run ≥ m/10 of a digit with gcd(x², m) = 7: a contributed written proof (Lumen, pull request 68 (i)), checked twice here (2026-12-18; `contrib/lumen/heavy-seven/`, `contrib-checks/pr68/`)

- **Theorem** (the referees' statement): let m = b − 1 = 7·2^i ≥ 2·10¹⁷ (i ≥ 55). If n = [a]^u[c]^v (a ≠ c) is a nice
  two-run number in base b, then neither run has length ≥ m/10 with a digit x such that gcd(x², m) = 7 (a statement
  about pairs, not single digits). On the way: a digit with gcd(x², m) = 7 and an end ≥ ⌈.085m⌉ has x³ ≡ ±49 (mod 7m)
  (exactly two such digits, summing to m), and no such digit has an end ≥ ⌈.115m⌉. Inputs: [C12], [X5.1], XII15 Lemmas
  A–F, H and the proofs of Propositions 1, 2 (re-run with d = 7 and an external cube), XII8 Lemmas 1, 3; not Theorem S,
  not any pending pull request.
- **Referee A** (`CHECK-A.md`): PROVED, WITH THE GAPS FILLED (four unstated verifications, none changes the statement:
  the external cube in Lemma A; the axis bound gcd(RX, m) = 7; Lemma B for a run; the span constants); all seven ledger
  rows recomputed; exact digit tests (177,084 checks at i = 8–10; 33,552 addresses at i = 55–128, all equal);
  `Seven.lean` compiled (the §4 algebra and the circuit lemma only). **Referee B** (`CHECK-B.md`): PROVED AS STATED (two
  harmless slips: a plateau condition stronger than needed; a crude error column); all rows recomputed; 2,700 digit
  comparisons and 34,782 predicted collisions at i = 55–100, all equal; exact ends at i = 6–13: longest .0915m, none
  ≥ .115m.
- **Extended forms used by the syntheses (C12.53):** at 10¹⁶ (m = 7·2^i ≥ 10¹⁶, i ≥ 51), used by pull request 70: not
  its stated range; it rests on its seven numerical rows and size facts re-evaluated at 10¹⁶ by both referees of pull
  request 70 (all hold), its algebra unchanged. At 10¹⁴ (i ≥ 44), used by pull request 72: re-proved there with 72's
  error bound and new progression lengths; all rows re-checked by both referees of pull request 72 (A: lowest ratio 1.32).
- **Not checked:** XII15's lemmas themselves (their readings); `bounds.py`, `test.py` (not run); B did not compile.
- **Trust:** a written proof by an outside contributor, read twice independently here; Lean for the algebra and the
  circuit lemma only; no human has read it. Its §6 (the synthesis at 2·10¹⁷) is C12.53 (S1). Contributed by Lumen.
- **Since** (2026-12-18): with C12.58 (22 ≤ i ≤ 43) and the exact run, the row 7·2^i has no nice two-run number for
  every i.

## C12.48 Conjecture 12, digits with gcd(x², m) = 9 when 7 ≤ m₆ ≤ 31,886: no end ≥ ⌈m/10⌉ for b − 1 ≥ 10¹⁶: a contributed proof, local step in Lean (Lumen, pull request 66), checked twice here (2026-12-18; `contrib/lumen/heavy-nine/`, `contrib-checks/pr66/`)

- **Theorem** (the referees' statement): let m = b − 1 ≥ 10¹⁶ and H = m₆ = m/(2^{v₂(m)}·3^{v₃(m)}) with 7 ≤ H ≤ 31,886
  (no condition on 5 | m or m mod 4). Every digit x with gcd(x², m) = 9 has J(x) < ⌈m/10⌉ and K(x) < ⌈m/10⌉. Conditional
  only on XII15 Theorem S(a) (at its own threshold 10¹⁶ and bar ⌈m/10⌉) and XII16 §1 (E) / [X5.1]. Shape: S(a) puts a
  long-end digit in one of the five g = 9 classes; three are impossible by congruences; for the two survivors (1; 27),
  (2; 54) the Lean theorem `Lumen.HeavyNine.nine` gives a collision Z(l) = Z(l + 2R) within every ⌈m/20⌉ consecutive
  cube positions, so J ≤ ⌈m/20⌉ − 1, K ≤ ⌈m/20⌉ + 5. The local part needs only R = m/(9H) ≥ 50,000·H, i.e.
  m ≥ 450,000·H² (A); H ≤ (m/450,000)^{1/2}, 149,071 at m = 10¹⁶ (B).
- **Referee A** (`CHECK-A.md`): PROVED AS STATED; statement audit of `nine` (Euclidean division, each hypothesis case by
  case); `Nine.lean` compiled (propext, Classical.choice, Quot.sound); 504/504 collisions confirmed by independent digits
  at 12 moduli (seven ≥ 10¹⁶); a class-digit search found exactly the two surviving classes. No gap. **Referee B**
  (`CHECK-B.md`): PROVED AS STATED, re-derived by its own route; slips of presentation only.
- **Not checked:** Theorem S(a) itself (two readings) and nothing below 10¹⁶; `check.py`, `reproduce.sh` (not run); the
  remark on XII16 O1 (B); B did not compile.
- **Trust:** a proof by an outside contributor, read twice independently here; the local step in Lean (compiled here),
  the reduction to it in writing; rests on Theorem S(a) (written, checked twice); no human has read it. Contributed by
  Lumen.

## C12.47 Conjecture 12, the class (4; 2; 16): for b − 1 ≥ 10¹⁶ its ends are < m/16 + 100√m (closes XII16 O2 from 10¹⁶): a contributed written proof with a finite table (Lumen, pull request 64), checked twice here (2026-12-18; `contrib/lumen/four-sixteenth/`, `contrib-checks/pr64/`)

- **Theorem** (the referees' statement): for every m = b − 1 ≥ 10¹⁶ and every digit 1 ≤ x < m with gcd(x², m) = 4 and
  x³ = 2mA + 8ε (equivalently 2x³ = 4mA + 16ε), A odd, ε = ±1: J(x) < m/16 + 100√m and K(x) < m/16 + 100√m. No condition
  on the odd part of m, on v₂(m) ≥ 2 or on 5 | m. Hence no digit of this class has an end ≥ ⌈m/10⌉ from 10¹⁶; this removes
  (4; 2; 16) from Theorem L's table (XII16 O2).
- **Sharpness** (B's controls): x = m/2 + 2ε is always a class digit and reaches m/16; the √m term is needed (at
  m = 2,400,000,712 = 8P, K = m/16 + 1.715√m); the largest (end − m/16)/√m over every class digit for m = 4M,
  3 ≤ M ≤ 25,000 is 2.335; the constant 100 is not sharp.
- **Referee A** (`CHECK-A.md`): PROVED AS STATED; 49 ledger checks in exact fractions at 10¹⁶, 0 failures; the
  18,848-case table recomputed; brute force over every class digit for every 4 | m ≤ 16,000 (25,678 digits); `Sweep.lean`
  compiled (two local algebraic steps, not the theorem). At m = 9.8·10¹⁵ two of the text's constants fail. Slips: r ≤ 361
  and R ≤ 361 where r ≤ 360, R ≤ 359 (only more conservative); a remark on (L3). **Referee B** (`CHECK-B.md`): PROVED AS
  STATED (on the analytic side, given XII15's lemmas as checked in their readings); its own ledger; 103,309 exact pairs
  for §3, 0 failures; exact ends of 189,424 class digits and at 16 moduli up to 2.5·10⁹; the threshold 10¹⁶ is bound by
  the sweep (H/N < 1/380: m ≥ 9.8·10¹⁵), not by the Fourier step. Remarks: the true bounds are smaller than r ≤ 361,
  H ≤ 260,642 (B: r ≤ 300).
- **Not checked:** B did not recompute the R = 1, 7 interval table (A did); `sweep.py`'s extra bisection tests (read,
  not run); XII15 beyond the lemmas named; B did not compile.
- **Correction to XII16:** its §8 O2 remark "ends ≤ m/16 at 4P, 8P" is not exact; a dated note points here
  (`PUSH24/XII16/PROOF.md` §8).
- **Trust:** a written proof with a finite table by an outside contributor, read twice independently here, the table
  recomputed here; Lean for two local steps only; no human has read it. Contributed by Lumen.

## CUBE.3 Conjecture 9: the full independent recount; every chunk of the cube counts at bases 27, 28, 30 recounted by separate code, all equal (2026-12-16 18:44 → 2026-12-17 about 16:15 UTC; the M4, collected and compared on eventeo 2026-12-18; `REVERIFY/RC9-LAUNCH.md`, `REVERIFY/c89/rc9/collected/`)

- **What:** every one of the 19,779 chunks of the published conjecture 9 count (183 at base 27, 6,696 at 28, 12,900 at
  30) recounted on the M4 by the verifier's own code (`REVERIFY/c89/cube.c`, not the program behind the published
  counts), six low-priority processes for about 21 hours.
- **Validation before the launch:** 31 chunks eventeo had recounted (identical apart from the CPU field), 30 published
  chunks with the full build (levels and hit lists equal), and 16 diagnostic windows (all lines identical).
- **Result** (`collected/compare_rc9.out`, last line EQUAL): chunks 183 / 6,696 / 12,900 all present; candidates
  195,528,140,641 / 7,181,322,244,728 / 13,808,714,635,451 equal to the published totals; exact hits 97 / 1,743 / 509
  equal; every chunk's level counts equal; disagreements 0. Collected by the coordinator on 2026-12-18 (sha256 of
  19,878 files equal; the comparison run on eventeo). Raw outputs: one archive `collected/rc9-1216.tar.gz` (1.4 MB,
  sha256 beside it).
- **So** the item "not checked: a full independent recount" of CUBE.2 is done: conjecture 9's count is recounted in full
  by separate code. Conjecture 8 at base 30 stays at its 1 % sample (C8.2).
- **Trust:** measured: exact count by this program's code, recounted in full by separate code on another machine; equal.

## C12.46 Conjecture 12, the 591 bases b − 1 = 2^i·3^j with i, j ≥ 3 and 16,000,000 < b − 1 < 10¹⁶: no nice two-run number: a contributed proof with a finite computation (Lumen, pull request 62), checked twice here, the computation re-run in full here; with C12.45 the whole family 2^i·3^j is settled (2026-12-18; `contrib/lumen/smooth-bridge/`, `contrib-checks/pr62/`)

- **Theorem** (the referees' statement): for the 591 bases b − 1 = m = 2^i·3^j, i, j ≥ 3, 16,000,000 < m < 10¹⁶ (from
  17,006,112 = 2⁵·3¹² to 9,882,774,340,543,152 = 2⁴·3³¹), every digit has both ends < E = ⌈.0888·m⌉; so there is no nice
  two-run number there. It does not use pull request 60, the exact run or the five rows.
- **Referee A** (`CHECK-A.md`): PROVED AS STATED. A full re-run with its own lists: 228,153,294 digits (units
  198,280,230, e = 2 28,807,020, e = 3 1,066,044), both ends of every one certified, none uncertified; its unit list
  (its own weights) is smaller than the contribution's (271,708,482) and it finds ten direct bases against the
  contribution's eleven; all 4,156 cube–cube certificates and 34,711 sampled square–cube certificates replayed in Python
  big integers; brute-force completeness at all 97 members below 1.6·10⁷ and at the 21 smallest in-range bases (no long
  end); `Adjust.lean` compiled (the §2.2 step only). **Referee B** (`CHECK-B.md`): PROVED AS STATED; its own enumeration
  reproduces the contribution's three counts (units 271,708,482, e = 2 28,807,020, e = 3 1,066,044, total 301,581,546)
  and the eleven direct bases; its own certifier at 19 bases plus a 300,000-digit sample at a 20th; brute force at the
  four smallest affordable members (no digit with an end ≥ E).
- **Combined:** with C12.45, C12.46, the exact run (C12.44), the rows (C12.35 3^e, C12.37 2^e, C12.38 4·3^j, C12.39/C12.40
  9·2^i, C12.41 3·2^i) and the case b − 1 ≡ 2 (mod 4) (Proposition V, for 2·3^j), conjecture 12 holds for every base
  with b − 1 = 2^i·3^j (only base 10 has a nice two-run number). Each part keeps its own label; the combined statement
  is in writing and by computation, each part checked at least twice; nothing in Lean. What is left of the
  heavy-smooth family above 2·10¹⁷: the heavy-smooth members above 2·10¹⁷ whose cofactor prime to 6 is greater than 1: m of the forms (α′) 2^e·H′,
  (β′) 3^f·W, (γ′) 2^e·3^f·H of C12.43 (Corollary 12, Proposition L′) with m₆ = m/(2^{v₂(m)}·3^{v₃(m)}) between 2 and
  10,560. Bases with 16,000,000 < b − 1 < 2·10¹⁷ outside the settled
  families remain open [superseded 2026-12-18: C12.53].
- **Trust:** a proof by an outside contributor with a finite computation, read twice independently here, the
  computation re-run in full here by separate code; not formalised (the Lean file proves one auxiliary step); no human
  has read it. Contributed by Lumen.
- **Since** (2026-12-20 17:35 UTC): in Lean for its bases with i ≥ 11 at m ≥ 10⁹ (`smooth_big`, F12S.11), given C12.62 and C12.63 (i); a hypothesis of the package only at its 194 bases with i ≤ 10 or m < 10⁹ (`c12_46r`).

## C12.45 Conjecture 12, b − 1 = 2^i·3^j with i, j ≥ 3 and b − 1 ≥ 10¹⁶: no nice two-run number: a contributed written proof (Lumen, pull request 60), checked three times here (2026-12-18; `contrib/lumen/smooth-interior/`, `contrib-checks/pr60/`)

- **Theorem** (the referees' statement): for b − 1 = m = 2^i·3^j with i, j ≥ 3 and m ≥ 10¹⁶, E = ⌈.0888·m⌉: a digit with an
  end ≥ E is x = 3y with y a unit and y³ ≡ ±1 (mod m/6) (at most 12 digits per base); base b has no nice two-run number.
  It uses neither the exact run nor pull request 58.
- **Referee A** (`CHECK-A.md`): PROVED, WITH THE GAPS FILLED (three small slips: a monotonicity claim in §2.1 replaced by
  a direct bound; Q ≤ 243 rather than 248; an unexplained "q ≤ 1280"; plus the cited mixed-square period re-derived);
  all 26 ledger lines recomputed (binding: pass 2, g = 4, margin 13 %; with these parameters the ledger fails below about
  7·10¹⁵); all 6,564 interval certificates recomputed exactly; brute force on all 62 members ≤ 2·10⁶; direct tests at 41
  real members ≥ 10¹⁶; `Local.lean` compiled (auxiliary lemmas only). **Referee B** (`CHECK-B.md`): PROVED AS STATED
  (two cosmetic slips); its own ledger; brute force on all 72 members 216 ≤ m ≤ 2,985,984; the §4 conclusion tested at
  41 members ≥ 10¹⁶.
- **What neither checked:** the cited lemmas of XII5, XII15 and XII16 themselves (used as their readings state them);
  the XII15 propositions at the bar .0888 (taken from §13.2 and its readings); the ledger is in floating point (double
  precision with a safety factor), not interval arithmetic. A third reading of exactly these analytic inputs was
  started at 05:25 UTC (`contrib-checks/pr60/CHECK-C.md` when in) [done 2026-12-18: next bullet].
- **Third reading** (`CHECK-C.md`, 2026-12-18 05:36 UTC; the analytic inputs only): SOUND AS USED. The XII15
  projection inequalities at the bar .0888 (the bar enters in exactly four places, each re-derived), the ledger in
  rigorous interval arithmetic (all 23 projection lines hold at 10¹⁶; binding line pass 2, g = 4, Q 3–5, U 6–11, margin
  in [2.0886·10⁻³, 2.2589·10⁻³], 13 %; it fails near 6.2·10¹⁵), the unit argument through XII5 Lemma 9 with two
  residues (tested exactly), and the size hypotheses of the XII16 reflections (the false form of Corollary 5 is never
  used). Not redone: §1 case table, §4 certificates, brute force, §5, Lean.
- **Trust:** a written proof by an outside contributor, read twice independently here and its analytic inputs a third
  time, no gap that changes the statement; not formalised (the Lean file proves auxiliary lemmas only); no human has
  read it. Contributed by Lumen.
- **Since** (2026-12-20 17:35 UTC): in Lean for i ≥ 11 at m ≥ 10⁹ (`smooth_big`, F12S.11), given C12.62 and C12.63 (i); a hypothesis of the package only for 3 ≤ i ≤ 10 (`c12_45r`).

## C1.1 Conjecture 1 at base 32: the count is finished; R(32) = 1.0209 ± 0.0254, inside [½, 2]; the last step shows no deficit at the level measured (verdict by the rule fixed beforehand) (2026-12-10 → 2026-12-16 17:31 UTC; the M4, collected on eventeo and ivory; `C1/`, `C1/runs/`)

- **The count** (`runs/sum_b32.txt`): 720 pieces, all ended rc = 0; 315,360 chunks; candidates 338,267,855,850,524,
  **equal to the exact count**; error files clean; every copied file equal by sha256; all 98,024 listed level-0/1 roots
  re-verified with Python integers (`runs/roots_b32.txt`). It ran on the M4 from 2026-12-10 to 2026-12-16 17:31 UTC
  (about 6.5 days at low priority; no cost recorded).
- **Levels against the model frozen before the count** (`runs/compare_b32.out`; v3, the primary model):

  | level j | counted Q_j | v3 prediction | ratio | z |
  |---|---|---|---|---|
  | 0 | 1,640 | 1,594.0 | 1.0288 | +1.15 |
  | 1 | 96,384 | 96,475.4 | 0.9991 | −0.29 |
  | 2 | 1,107,415 | 1,107,102.5 | 1.0003 | +0.30 |
  | 3 | 4,102,348 | 4,095,791.1 | 1.0016 | +3.24 |
  | 4 | 5,819,959 | 5,812,261.0 | 1.0013 | +3.19 |
  | 5 | 3,289,234 | 3,285,128.8 | 1.0012 | +2.26 |
  | 6 | 690,631 | 690,897.9 | 0.9996 | −0.32 |
  | 7 | 43,145 | 42,710.5 | 1.0102 | +2.10 |
  | 8 | 312 | 337.0 | 0.9258 | −1.36 |
  | total | 15,151,068 | 15,132,298 | 1.0012 | +4.83 |

- **R(32)** = m(m − 1)·Q₀/(4·Q₁) = 1.0209 ± 0.0254 (1 σ), m = 16: inside the band [½, 2], about four times the quarter
  of the conjecture's inequality; the frozen model says 0.9914.
- **Last step** (level 0 hits against v3): base 32 alone H = 1,640, E = 1,594.03, ratio 1.0288, σ 0.0247; base 30 was
  866 against 926.86 (0.9343, σ 0.0340); pooled H = 2,506, E = 2,520.89, ratio 0.9941, σ 0.0200, 2 σ interval
  [0.9541, 1.0340]. **Verdict by rule 3 of `C1/SKETCH.md`: no deficit at the level measured.** Base 30's shortfall
  is not reproduced at base 32 (1.15 σ high).
- **The frozen model is not exact at the 0.1 % level:** levels 3, 4, 5 are 0.12–0.16 % above v3 (z = +3.24, +3.19,
  +2.26), the total is z = +4.83 above v3; level 8 has 312 against 337.0 (z = −1.36). The step ratios counted/fair for
  j = 2 … 6 are 0.990–0.992; the model's are 0.991.
- **What it establishes and what not:** data at one base, the first power of two with enough hits; the conjecture is
  a statement for large b = 2ᵏ and stays open. A penalty of "a few percent" at the last step is now bounded by the
  pooled interval (not below 0.954 at 2 σ under the frozen model); a fourfold penalty is excluded at base 32 as it was
  at base 30.
- **Collection** (`runs/COLLECT-2026-12-16.md`): the collection script stopped at its time limit during the file copy,
  and the same steps were done by hand with a compressed copy (every file equal by sha256) and the summaries computed
  on eventeo with the frozen-prediction checksums checked. The 1,440 raw log and error files are kept in one archive,
  which is not published.
- **Trust:** measured (exact count, one program validated beforehand as in C1.0, one machine; roots re-verified by
  separate code; no second full count).

## C12.44 Conjecture 12 verified in every base b ≤ 16,000,000 with b mod 5 ≠ 1 (b ≡ 1 mod 5: Proposition V): the exact run over 1,000,001 … 16,000,000 on a cluster, merged and verified here; with the recorded theorems, b − 1 = P, 3P, 4P, 7P, 8P, 9P closed for every prime and the five power rows for every exponent (2026-12-16, merge and sample 12:28–14:58 UTC; a cluster and eventeo; `PUSH24/XII6/anvil/`, `PUSH24/XII6/anvil/RESULT.md`, `PUSH24/XII6/anvil/result/`)

- **What:** the exact run of the compiled search (`PUSH24/XII6/bridge.c`, the program of C12.7 and C12.9) for every base
  1,000,001 … 16,000,000 with b mod 5 ≠ 1 (12,000,000 bases, 20,400 blocks), run by the project owner on a cluster with our
  package `PUSH24/XII6/anvil/`, merged and verified by our `merge.py` on eventeo: **VERIFIED**, every block complete,
  every base present exactly once and in order, every per-base checksum recomputing, 0 errors. Totals: pass-2 bases
  432,019; lines for a digit with an end ≥ ⌈L/2⌉ 932,898; end-passing pairs 320,829; words with u + v = L enumerated
  50,266,556,499; words through the digit-sum congruence 7,522; **nice two-run words: 0**. Every job reported its
  built program's self-test (15 reference bases byte-identical).
- **Trust:** measured: exact computation by one program; merge and checksums verified here; a different program
  (`PUSH24/XII15/exp1/c12pairs.c` with three additions) re-ran 205 bases with all digits, checked 600 bases (300 random
  over the whole range) on every reported value and on the slow-coset candidates, and checked all 208 pairs at the
  sampled bases split by split; no difference. **Limits** (RESULT.md §6): completeness on digits outside the slow-coset
  candidates was checked by a different program only at the 205 bases, and the random bases among them only up to
  7.6·10⁶; the 7,522 congruence words were not re-derived; the hash of the built program is not in the logs (the job
  script stops on a mismatch, and every job went on); no proof was re-read.
- **Consequences**, each resting on this computation together with the named theorem under its own existing label:
  1. Conjecture 12 is verified in every base b ≤ 16,000,000 (with C12.1, C12.9, and the fact that b ≡ 1 (mod 5) has no
     nice number at all).
  2. b − 1 = P: closed for every prime (Theorem P, C12.8, written, checked twice, with an exact computation, from
     m ≥ 6,880,923; in Lean from b ≥ 2²⁴, C12.11): every prime m ≤ 15,999,999 is in the run; what rests on the written
     Theorem P alone is now 16,000,000 ≤ m ≤ 16,777,214.
  3. b − 1 = 3P: closed for every prime (C12.16, written, checked three times, from P ≥ 3,700,000; largest prime below
     3,699,961, base 11,099,884).
  4. b − 1 = 4P: closed for every prime (C12.32, contributed, checked twice, from P ≥ 4,000,000; the run reaches exactly
     P ≤ 3,999,999).
  5. b − 1 = 7P: closed for every prime (C12.33, contributed, checked twice, from 7P ≥ 16,000,000; the run reaches
     exactly P ≤ 2,285,714; no prime in 2,285,712 … 2,285,740).
  6. b − 1 = 8P: closed for every prime (C12.34, contributed, checked twice, from P ≥ 2,000,000, pairs only; the run
     reaches exactly P ≤ 1,999,999); (O8) itself is no longer needed for conjecture 12.
  7. b − 1 = 9P: closed for every prime (C12.13, written, checked three times, from P ≥ 10⁶; the 67,954 bases with
     111,119 ≤ P ≤ 999,983 are in the run).
  With Proposition V (d = 2, 5, 6, 10: no nice number at all), every cofactor d ≤ 10 is now closed for every prime;
  d ≥ 11 stays as in C12.23 (Theorem U from P ≥ P₀(d); small P below P₀(d) open).
  8. The five power rows are closed for every exponent: 2^e (e = 20 … 23 in the run; e ≥ 24 C12.37), 3^e (e = 13, 14, 15
     in the run; e ≥ 16 C12.35), 4·3^j (j = 12, 13 in the run; j ≥ 14 C12.38), 9·2^i (i = 17 … 20 in the run; i ≥ 21
     C12.39, C12.40), 3·2^i (i = 19 … 22 in the run; i ≥ 23 C12.41); none of the 17 members in the run has b ≡ 1
     (mod 5), and all 17 were also checked with all digits by the independent program.
- **Statistics (data only):** all 320,829 end-passing pairs occur at m = G·P with G ∈ {3, 4, 6, 8, 9} and P the largest
  prime factor, 0 exceptions (extends XII15.E1 from 10⁶ to 1.6·10⁷): G = 4: 274,189 pairs at 144,468 bases; G = 8:
  44,118 at 37,119; G = 9: 1,247 at 1,123; G = 3: 1,108 at 985; G = 6: 167 at 161. By class: both digits g = 4 with
  |τ| ∈ {8, 16, 24}: 318,307 (no |τ| = 32); both g = 3, |τ| = 9: 1,275; both g = 9 with 2x³ ≡ ±27: 1,247; no pair mixes
  classes. The 932,898 long ends lie in five classes, (4; 1; 8) 874,739, (3; 1; 9) 24,074, (4; 1; 16) 21,786, (9; 2; 27)
  12,279, (9; 1; 27) 20, all inside Theorem L's table (with L⁺'s additions); a consistency check only, since the table
  is stated for m ≥ 2·10¹⁷.
- **What stays open for conjecture 12:** (i) bases with 16,000,000 < b − 1 < 2·10¹⁷ outside the settled families and
  rows; (ii) the heavy-smooth family above 2·10¹⁷ outside the settled rows (the family 2^i·3^j as a whole claimed,
  issue 59). The prime-m run on eventeo (`xii6prime`) is now a cross-machine check only.
   **Done 2026-12-17 05:45 UTC (coordinator):** the prime-m run finished (400 of 400 blocks); `merge.py` on eventeo: VERIFIED, 390,565
   bases (b − 1 prime, 10⁶ < b − 1 < 6,880,923), no digit with an end ≥ L/2, 0 nice two-run words
   (`PUSH24/XII6/runprime/MERGE.txt`). Cross-machine check (`PUSH24/XII6/runprime/crosscheck.py`, on eventeo): the
   output lines of all 390,565 bases are byte-identical in the eventeo run and in the cluster run
   (`PUSH24/XII6/runprime/CROSSCHECK.txt`: identical 390,565, different 0, missing 0). Same program on both
   machines: this checks the machines and the run machinery, not the program. A random all-digit sample by the
   different program (`c12pairs_e`, 150 random bases in 7,600,001 … 16,000,000, seed 20261217) was started on
   eventeo at 05:44 UTC to close the gap named in the limits above; result at the next cycle.
   **Note (2026-12-18 05:25 UTC, updated 06:04 UTC):** 146 of the 150 random bases in 7,600,001 … 16,000,000 compared
   with the cluster run by `compare_full.py` at 05:54 UTC, 0 differences; four still running; the final count will be
   added by the coordinator.
   **Final (2026-12-18 08:46 UTC, coordinator):** all 150 random bases finished (2026-12-17 05:44 → 2026-12-18 06:51 UTC on eventeo,
   122.1 core-hours, five processes); `compare_full.py` against the cluster run: 150 compared, 0 differences (the same E
   lines, the same pairs, the run's S line with nice = 0, bad = 0; five of the bases have long ends, one has an
   end-passing pair). Files: `PUSH24/XII6/anvil/result/random150_bases.txt`, `random150_compare_final.txt`,
   `random150_times.txt`. With this, random bases with the full all-digit treatment by the different program cover the
   whole range 1,000,001 … 16,000,000 (7 up to 7.6·10⁶ in sample (A), 150 above); the trust label of C12.44 is unchanged.
- **Cost:** cluster core-hours not recorded here; eventeo about 6.2 CPU-hours for the all-digit sample plus the merge.
- **Since** (2026-12-19 12:44 UTC): one of the two pillars of C12.72 (conjecture 12 settled); it is a named weak input
  there (one cluster run with partial re-runs).
- **Correction** (2026-12-20 03:39 UTC): [Correction 2026-12-20: the exact runs C12.1, C12.9 and C12.44 covered every base 2 ≤ b ≤ 16,000,000 with b mod 5 ≠ 1 and no other base was skipped; the bases b ≡ 1 (mod 5) are settled by Proposition V (`F12S/AUDIT-STATEMENTS.md`).]
- **Since** (2026-12-21): a second, independent program (C12.81) re-ran a 1 % sample of 121,712 of these bases and agrees at
  every one; it is not a second full run, and this entry remains the only full run.

## C12.43 Conjecture 12: no nice two-run number for every base with b − 1 ≥ 2·10¹⁷ that is not heavy-smooth (Corollary 12), with the walls for every divisor, Law B′, Theorem L and Theorem P (written, checked three times) (2026-12-16 05:39–09:08 UTC; ivory and eventeo; `PUSH24/XII16/`)

- **Results** (`PUSH24/XII16/PROOF.md`, m = b − 1): walls for every divisor D of m at integral and half-integral centres
  (Proposition 4, Corollary 5 (a)–(e), Proposition 6) and **Law B′** (Theorem B′): an explicit upper bound for the ends
  of a digit of a class (g; Q; |τ|) in terms of the divisors of m/g; tight on the data (largest ratio 0.99999).
  **Theorem L:** for m ≥ 2·10¹⁷ with 5 ∤ m and m ≢ 2 (mod 4), a digit with an end ≥ ⌈m/10⌉ exists only if
  m ∈ {3P, 4P, 8P, 9P}, P prime, or m is heavy-smooth: m of the form (α′) 2^e·H′ with H′ odd ≤ 2,177, (β′) 3^f·W with 3 ∤ W ≤ 10,560, or (γ′) 2^e·3^f·H with
  gcd(H, 6) = 1, H ≤ 2,688 (so m divided by its powers of 2 and 3 is at most 10,560); with a table class by class; Theorem L⁺ without the congruences;
  Theorem L₀ (the wall part from m ≥ 1.02·10¹⁰ without Theorem S); Proposition M; **Theorem P** (an end-passing pair only
  at those m).
- **Corollary 12: for every base with b − 1 ≥ 2·10¹⁷ that is not heavy-smooth there is no nice two-run number.** It uses
  C12.42 (Theorem S (a), (b)), the feasibility facts for 5 | m and m ≡ 2 (mod 4) (Proposition V), and for m = 3P, 4P,
  8P, 9P the earlier cofactor theorems (C12.16 with C12.15, C12.32, C12.34, C12.13), whose statements both readings
  opened and found to cover every prime in range with no further hypothesis.
- **Readings:** reading A (`READING-A.md`, written by the coordinator from the referee's returned text: the harness
  refused the referee's own write; scripts in `readA/`) re-derived every lemma and the ledger and wrote an independent
  table; reading B (`READING-B.md`, `readB/`) attacked the case split and hunted counterexamples on about 3.6 million
  wall checks and 90,000 exact ends: none. All their corrections were applied (revision of 07:37; list at the end of
  `PROOF.md`, checks in `rev1216/`); no statement changed. **A third reading (`PUSH24/XII16/READING-C.md`, 2026-12-16, finished 09:08 UTC) agrees: Corollary 12 proved as stated, no gap.** It did what the first two had not: it opened the proofs of the cited results (Theorem S (a), (b); the feasibility facts for 5 | m and m ≡ 2 mod 4; the cofactor theorems for 3P, 4P, 8P, 9P; [C12] and XII5 Lemma 1) and found each citation sound for every prime P ≥ 2.2·10¹⁶ (no cited proof assumes P below some size or rests on a computation over a limited range at this size; it did not referee those proofs again), and it computed exact ends with its own program for 234 class digits at 57 moduli between 1.02·10¹⁰ and 10¹² (G·P for G = 3, 4, 7, 8, 9, 12; composite and balanced cofactors; moduli just above and below the heavy-smooth cut-offs; 5 | m): no violation of Theorem B′ (tight to an additive 9–17 at G·P), three long ends, all in Theorem L's table (3P, 4P, 8P). The referee reported that a shell read of the earlier readings was refused by the harness and that it then read them with the file tool, at the end, as its brief allowed.
- **What it means:** the uniform exclusion that started at b − 1 ≥ 10^72,000 (contributed, C12.26) now starts at
  2·10¹⁷ outside the heavy-smooth family. Conjecture 12 remains OPEN: (i) the heavy-smooth family above 2·10¹⁷ (of which the rows 2^e, 3^e (e ≥ 16), 4·3^j (j ≥ 14), 9·2^i (i ≥ 21),
  3·2^i (i ≥ 23) are settled by contributed proofs, and the family 2^i·3^j as a whole is claimed, issue 59; the forms
  with a small extra factor are open); (ii) every base with 1.6·10⁷ < b − 1 < 2·10¹⁷ outside the settled families (no
  method; computation reaches 1.6·10⁷); (iii) the range up to 1.6·10⁷ once the exact run is merged. Also open inside
  the proof's own list: the class (4; 2; 16) is not sharp; the bars below 1/10.
- **Trust:** written proof, checked twice; not in Lean; no human has read it; the cited earlier theorems were not
  re-proved by these readings (each was checked when recorded); exact ends were computed up to m ≈ 10⁶–10⁷ by the first two readings and for 234 digits at 10¹⁰–10¹² by the third, far
  below the theorem's range.
- **Since** (2026-12-18): superseded in range by C12.53 (no nice two-run number for every b − 1 ≥ 10¹⁴; contributed,
  each input checked twice, the logic of each synthesis by two).
- **Correction (2026-12-20 05:08 UTC; `F12S/AUDIT-STATEMENTS-C55.md` §0):** for Theorem L₀ and Proposition L′ as statements the
  label is "checked twice (XII16 readings A, B), with a third reading that tested them on data" (the third reading certified
  Corollary 12 and tested the table with the L′ constants on exact ends at 1.02·10¹⁰–10¹²); "three times" in the title holds
  for Corollary 12. Since 2026-12-20: Theorem L₀ with Proposition L′ (the wall part) is proved in Lean in `F12S/conj12s/` (`F12S/conj12s/F12S/C43/`), audited (F12S.7); the written proof remains the record of the argument.

## XII15.E2 Conjecture 12: the unproved §13 of Theorem S's text tested on exact data (an experiment, not a result) (2026-12-16 04:02–05:36 UTC; eventeo; `PUSH24/XII15/exp2/`)

- **Data:** every base to 2·10⁵ including 5 | m (a copy of the bridge with the 5 | m skip removed, validated against
  exact big-integer ends), the long-end data to 10⁶ (5 ∤ m), families to 1.6·10⁷ (`RESULT.md` has the table of ranges).
- **Observations:** no kill. Conjecture L holds from m = 784 (bases with a long end are 3P, 4P, 8P, 9P or 2^i·3^j);
  Conjecture P holds (largest exception m = 768); the general-divisor wall holds at every tested centre, also with the
  weaker hypothesis q·D ≥ 2 (FALSE, see the correction below); a second family of walls at half-integral centres appears in the data ([W-D½], not
  proved); Law B′ is tight in seven classes. Of the four open items, G = 7 and the balanced semiprime cofactor look
  like artefacts; the heavy-smooth family (2^i·3^j) is the one real obstacle.
- **What it is not:** observations on exact data; nothing here is proved.
- **Correction** (2026-12-16): the finding "[W-D] holds with the weaker hypothesis q·D ≥ 2" is FALSE for the pairs
  c ∓ qD, c ∓ 2qD: 135 counterexamples among 310,755 walls for b ≤ 2,200, the first at b = 70, x = 7, q = 2, τ = −4,
  D = 1, c = 3 (confirmed by both readings of C12.43 from the digits). The correct statements are Corollary 5 (a)–(e) of
  `PUSH24/XII16/PROOF.md` (C12.43).

## C12.42 Conjecture 12: Theorem S, a classification of long ends uniform in the factorisation of b − 1 (written, checked twice; it settles no new base by itself) (2026-12-16 01:39–04:07 UTC; ivory and eventeo; `PUSH24/XII15/`)

- **Theorem S** (`PUSH24/XII15/PROOF.md` §0) with m = b − 1 and g = gcd(x², m): (a) for every m ≥ 10¹⁶, whatever its factorisation, every non-unit digit x with
  an end J(x) or K(x) ≥ ⌈m/10⌉ has 2 ≤ g ≤ 9 and satisfies Q·x³ = g·m·A + τ with gcd(Q, A) = 1, τ ≠ 0 and
  2Q + |τ|/g ≤ 10, and lies in one of 15 explicit classes (g; Q; |τ|) (11 when 5 ∤ m and m ≢ 2 mod 4), with no
  exceptional digits; (b) for every m ≥ 2·10¹⁷ no unit digit has such an end (the proof includes a finite table of
  17,656 residue classes computed exactly); (c) Theorem S′: the same at the bar 3m/40 for non-unit digits, m ≥ 10²⁰,
  25 classes.
- **Readings:** reading A (`READING-A.md`, written by the coordinator from the referee's returned text: the harness
  refused the referee's own write; scripts in `readA/`) re-derived every ledger line with its own program and recomputed
  the table: (a), (b), (c) PROVED AS STATED, no gap. Reading B (`READING-B.md`, `readB/`) hunted counterexamples on
  adversarial bases and found none, and recomputed the table. The readings' corrections were applied (revision of
  04:07; list at the end of `PROOF.md` and in `rev1216/`); two requested corrections were declined with reasons; no
  statement or threshold changed.
- **Origin:** the route came from an outside consultation as a sketch (the consultation files are not published); every lemma
  was proved here, and the unit-digit part and the second pass are not the sketch's.
- **What it does not give:** it does not settle conjecture 12 for any new base by itself: it classifies which digits can have a long end;
  pairs of such digits, and the window between about 1.6·10⁷ and 10¹⁶, remain. Its §13 (end-length laws, the
  general-divisor wall, Conjectures L and P) is NOT proved. The earlier uniform result (b − 1 ≥ 10^72,000, contributed)
  is not superseded: it excludes nice two-run numbers outright there; this theorem is a structure statement from 10¹⁶.
- **Trust:** written proof, checked twice; not in Lean; no human has read it.
- **Since** (2026-12-20 15:26 UTC): XII15 (Theorem S's text) §2 (Lemma A, Corollary A, Lemma B), §3 Lemma C and §4 (Lemma D, Corollary D) are in Lean, contributed (pull requests 124, 126, 128) and checked by two AI referees each (C12.74–C12.76); two remarks for whoever formalises further: Proposition 1 uses Corollary D on a mixture of phases, covered literally by neither the written nor the Lean corollary (it follows from `pointwise`); and `Window.forbidden` alone does not give test (1) of the chain, while `long` + `lemmaA` + `lift` + `Window.disjoint` do (referee A's `test_one` in `contrib-checks/pr128/A/`).

## XII15.E1 Conjecture 12: every end-passing pair for 1,001 ≤ m ≤ 10⁶ with 5 ∤ m, and how it is excluded (an experiment, not a result) (2026-12-16 01:49–02:37 UTC; eventeo; `PUSH24/XII15/exp1/`)

- **Data:** 28,301 end-passing ordered pairs in 16,053 bases (5 ∤ m; the pair lists are the bridge's, every end
  recomputed by own code with 0 disagreements; exhaustive own run to b = 20,000).
- **Observations:** every pair occurs at m = G·P with G ∈ {3, 4, 6, 8, 9} and P the largest prime factor; above
  m = 31,622 exactly 12 classes, all same-prime; every split is excluded by a collision between the two ends within
  17·√m positions. The consultation's cross-end gap test is uninformative on real data (it fires only at m ≤ 1,432) and
  is dropped.
- **What it is not:** observations on exact data; nothing here is proved.

## C6R.4 Conjecture 6, constructive form: the pinned `Niceness.conj6constructive` is proved in Lean, unconditionally: `Conj6Full.conj6constructive`, audited (2026-12-15 21:01 – 2026-12-16 03:46 UTC; ivory and eventeo; `F6FULL/`)

- **Statement:** `Conj6Full.conj6constructive : Niceness.conj6constructive`, the pinned constant itself. In ordinary
  mathematics (the audit's quotable summary): there are a program p of the pinned log-cost RAM model and naturals C, e
  such that for every b = 2^k with k ≥ 3 and 4 ∤ k, p started on input [b] halts with total cost at most C·b^e and
  leaves in cell 0 a number n with n < b^(⌊(b−2)/5⌋+1), ℓ_b(n²) + ℓ_b(n³) = b, and at least 3b/4 distinct digit values
  among the base-b digits of n² and n³. Axioms `propext`, `Classical.choice`, `Quot.sound` only.
- **How:** package `F6FULL/conj6full` (2026-12-15 21:01–23:07 UTC): a case split over k < 29 handing each case to an
  existing, separately built theorem, and the conditional theorem `F6P.conj6constructive_of_small29` (C6R.3). The
  nineteen existence facts k = 3 … 27: C6W.3, C6W.5, the contributed Lean for 9 and 10, C6W.6, C6W.7, C6W.8, C6W.9;
  29–35 from C6A.3; k ≥ 36 from C6R.2. No new mathematics.
- **Audit** (`F6FULL/conj6full/AUDIT.md`, evidence `F6FULL/conj6full-audit/`; PASSED 2026-12-16 03:46 UTC, work from
  23:20): a full independent rebuild of the whole `C6K2` library (777 steps, every exit 0, 380 `leanchecker` replays,
  one module per process) and of the three small witness packages, then the assembly against those builds (`Main`,
  `Check`, `leanchecker Conj6Full.Main`: exit 0); every generated certificate, pack, root file and literal regenerated
  identically; the statement is the pinned constant, unchanged at the present upstream head `2c578d2`. **Not checked by
  it:** the kernel's GMP arithmetic (on numbers up to 3,758,096,384 bits); conj6a, conj6r, conj6x, conj6p and the
  conjectures library were used as built after source-hash checks (replayed in their own audits); the contributed
  `Witness.lean`/`AtPin.lean` certificate method; D recomputed exactly only at k = 27.
- **What a reader must know:** the statement is the pinned one exactly (conjectures repository rev `7eb2feab`, unchanged at the present head
  `2c578d2`), for the family b = 2ᵏ with k ≥ 3 and 4 ∤ k only; for the 25 exponents k < 36 the program is a table of
  stored roots chosen from existence facts (existence only, no algorithm there, and the program cannot be printed from
  the proof); for k ≥ 36 it is the explicit audited program of C6R.2; C = 5191, exponent 3. It is checked by the Lean
  kernel and by independent audits, by no human. Nothing has been submitted to the conjectures' author; whether it
  counts as resolved there is his decision.
- **With the existence form** (`Niceness.conj6`, LEAN610.6): both pinned statements of conjecture 6 are now proved in
  Lean.
- **Trust:** Lean, audited once; no human has checked it.

## C6W.9 Conjecture 6, constructive form: a kernel-checked root at k = 27 (b = 134,217,728) against the pinned definitions, in Lean and audited (made 2026-12-15 17:45–20:59 UTC, audited with C6R.4, PASSED 2026-12-16 03:46 UTC; ivory and eventeo; `F6K2/conj6k2-27/`)

- **Statements** (`F6K2/conj6k2-27/`, library `C6K2`, an extension of `conj6k2-26`): `C6K2.witness_27 : ∃ n ∈
  Niceness.I (2^27), 3 * 2^27 ≤ 4 * Niceness.distinctLetters (2^27) n` and `C6K2.root_spec_27`. The root is a stored
  literal equal to the block-reset root `F6A.root 27` (the auditor's own construction equals it byte for byte);
  D = 101,716,160 against 3b/4 = 100,663,296.
- **Measured:** 22.5 minutes of kernel time, at most 10.1 GiB per step, about 53 GB of build products for the unified
  build of all six large exponents (`F6K2/conj6k2-27/NOTES.md`, `DIFF-FROM-26.md`); `LEAN_NAT_MAX_SIZE` raised as for
  k = 26.
- **Audit:** in `F6FULL/conj6full/AUDIT.md` (part A): the mirror matches its 1,454-line hash list; the difference from
  conj6k2-26 verified against `DIFF-FROM-26.md`; the whole library rebuilt and replayed (see C6R.4).
- **Trust:** Lean, audited once.

## C12.41 Conjecture 12, b − 1 = 3·2^i: no nice two-run number for every i ≥ 23: a contributed proof (Lumen, pull request 58), checked twice here (2026-12-16; `contrib/lumen/three-dyadic/`, `contrib-checks/pr58/`)

- **Theorem** (the referees' statement): for every i ≥ 23, base b = 3·2^i + 1 has no nice two-run number. With
  E = ⌈.084m⌉, E′ = ⌈.116m⌉: no digit has an end ≥ E′, and a digit with an end ≥ E is of the form 3A with A odd and
  9A³ ≡ ±3 (mod m) (or, for i ≥ 58, in the d = 3 table); the surviving high-end and low-end digits are equal, so they
  form no pair. Individual ends can be long: a digit with an exact end of 0.107·m exists at i = 25.
- **How:** 23 ≤ i ≤ 57 by a necessary list plus a finite computation, re-run here at every exponent with our own
  generator and certifier (referee A: 326,663 listed digits, the contribution's number, 653,326 ends all certified;
  referee B: its own generator with the same sizes, and exact end lengths at i = 23, 24); i ≥ 58 written, with finite
  tables, all recomputed here.
- **What follows (a conditional):** i ≤ 22 lies inside the exact run to 16,000,000; once that run is complete and
  merged, the row would be closed for every i.
- **Referee A** (`CHECK-A.md`) and **referee B** (`CHECK-B.md`): PROVED AS STATED, no gap.
- **Not published:** referee B's raw outputs `contrib-checks/pr58/B/e23.out`, `e24.out` (3.0 and 3.1 MB), over the size
  limit; the program that regenerates them is published beside them.
- **Trust:** a written proof by an outside contributor, read twice independently here, no gap, with the finite
  computation re-run here at every exponent; the contributed scripts were not run; not formalised; no human has read
  it. It rests on our earlier written results it cites ([C12], XII2 §0, XII5 Lemmas). Contributed by Lumen.

## C12.40 Conjecture 12, b − 1 = 9·2^i: no nice two-run number for 21 ≤ i ≤ 57 (a necessary list plus a finite computation re-run here at all 37 exponents); with C12.39 the row 9·2^i is settled for every i ≥ 21: a contributed proof (Lumen, pull request 56), checked twice here (2026-12-15; `contrib/lumen/nine-bridge/`, `contrib-checks/pr56/`)

- **Theorem** (the referees' statement): for b = 9·2^i + 1 with 21 ≤ i ≤ 57 and E = ⌈.0888m⌉, every digit
  1 ≤ x ≤ m − 1 other than m − 3 has J(x) < E and K(x) < E, while J(m − 3), K(m − 3) ≤ m/9 + 4 (square periodicity);
  hence base b has no nice two-run number. The necessary list (§§1–3) is proved for every i ≥ 21; the exclusion of its
  members is a finite computation.
- **The computation, re-run here at all 37 exponents** (`contrib-checks/pr56/RUNS-ALL-EXPONENTS.md`, written by the
  coordinator from the outputs): referee A's program at i = 21, 26, 27, 30, 44, 57, the coordinator with the same
  program at the other 31; referee B's own, independent generator and certifier at i = 21, 30, 44, 57 with the same
  counts. 2,717,574 digits disposed of, the contribution's number. Ten ends at i = 24, 25, 26 for which this search
  stopped early have exact lengths under 0.0002·m (computed with referee B's exact-ends program).
- **With C12.39:** the row b − 1 = 9·2^i is settled for every i ≥ 21; i ≤ 20 lies inside the exact run
  (9·2^20 = 9,437,184), so once that run is complete and merged the row would be closed for every i (a conditional).
- **Referee A** (`CHECK-A.md`) and **referee B** (`CHECK-B.md`): PROVED AS STATED (necessary list and computation), no
  gap; slips only.
- **Trust:** a written proof by an outside contributor, read twice independently here, no gap, with the finite computation re-run here at every exponent; the contributed
  scripts were not run; not formalised; no human has read it. It rests on our earlier written results it cites
  ([C12], XII5 Lemmas, XII2 §0, and the methods of the earlier rows). Contributed by Lumen.

## C12.39 Conjecture 12, b − 1 = 9·2^i: no nice two-run number for every i ≥ 58: a contributed written proof (Lumen, pull request 54), checked twice here and a third check of its finite ingredient (2026-12-15; `contrib/lumen/nine-dyadic/`, `contrib-checks/pr54/`)

- **Theorem** (the referees' statement): for b = 9·2^i + 1 with i ≥ 58 and E = ⌈.0888m⌉: no digit x with gcd(x, 6) = 1,
  or with x ≡ 2 (mod 4) and 3 ∤ x, has an end ≥ E; every digit with an end ≥ E is an odd multiple of three, with end
  ≤ m/9 + 4; consequently base b has no nice two-run number (the argument also excludes the one-run case).
- **The threshold is a margin:** the referees find nothing failing at i = 57; the first written conditions fail at
  i = 56 (the §3 even-r integer test at d = 8: 0.2997, 0.5993, 1.199 of its bound at i = 58, 57, 56 in referee A's
  table) and i = 55 (the §5 hitting condition); referee B: none of the analytic inequalities is binding at 58, the
  tightest being §5 (ratio 2.73) and the d = 8 integer test (3.34).
- **Readings:** referees A and B: PROVED AS STATED (A: with §5 not reproduced; B: three parts checked by their
  conclusions on exact data). **Referee C** (`CHECK-C.md`) recomputed the one finite ingredient the two had only
  tested by its conclusion, the 1,296 interval certificates of §5 and the period-6 argument: PROVED AS STATED; every
  recorded statistic matches; the period-6 argument checked directly at every exponent up to 300.
- **Not published:** referee B's raw files `contrib-checks/pr54/B/c_14.txt` … `c_17.txt` (2.1, 4.3, 8.8 and 18.4 MB), over
  the size limit; the scripts that regenerate them are published beside them.
- **Trust:** a written proof by an outside contributor, read twice (and its §5 a third time) independently here, no gap; the contributed
  scripts were not run; not formalised; no human has read it. It rests on our earlier written results it cites
  ([C12], XII5 Lemmas, XII2 §0, and §5.3 of the contribution for b − 1 = 2^e, checked under C12.37). Contributed by Lumen.

## C12.38 Conjecture 12, b − 1 = 4·3^j: no nice two-run number for every j ≥ 14 (supersedes C12.36's j ≥ 29): a contributed proof (Lumen, pull request 52), checked twice here (2026-12-15; `contrib/lumen/mixed-bridge/`, `contrib-checks/pr52/`)

- **Theorem** (the referees' statement): for every j ≥ 14 and b = 4·3^j + 1 there is no nice two-run number. j ≥ 19 by
  the written proof with a finite local table (110 pairs (q, |t|), 176 residues mod 6561; recomputed twice, equal to the
  Lean bit set); j = 14 … 18 by end enumeration (every digit with gcd(x², m) ∈ {1, 4} at both ends, odd x with 3 ‖ x at
  its high end; square periods for the rest), re-run here in full with our own program
  (`contrib-checks/pr52/RUNS-J14-J18.md`, written by the coordinator from the outputs: two windows at j = 18 needed a
  larger table and were re-run with it, both certified) and at j = 14 also by referee B's independent all-digit
  computation (max J + max K = 2,629,687 < L = 3,826,376). It uses neither the exact run nor pull request 50, and is
  independent of C12.36.
- **Binding inequality at j = 19** (referee B): the short test on the grid relation for d = 27,
  7.1·27·2699·430·16 = 3.5597·10⁹ ≤ 4·3^19 (ratio 0.7657); at j = 18 several written conditions fail.
- **What follows (a conditional):** j ≤ 13 lies inside the exact run to 16,000,000; once that run is complete and merged,
  the row 4·3^j would be closed for every j.
- **Referee A** (`CHECK-A.md`) and **referee B** (`CHECK-B.md`): PROVED AS STATED (written and computed parts), no gap.
- **Trust:** a written proof by an outside contributor, read twice independently here, no gap, with the computation for 14 ≤ j ≤ 18 re-run here in full; the contributed
  scripts were not run; not formalised; no human has read it. It rests on our earlier written results it cites
  ([C12] of XII2 §0, XII5 Lemmas 1–9, XII8 Lemmas 1–3, and an adaptation of XII14 §2 re-derived in the text). Contributed by Lumen.

## C6W.8 Conjecture 6, constructive form: a kernel-checked root at k = 26 (b = 67,108,864) against the pinned definitions, in Lean and audited; the pinned `conj6constructive` now follows (C6R.3) from a root at k = 27 alone; it is still not proved (2026-12-15, audit passed 18:49 UTC; ivory and eventeo; `F6K2/conj6k2-26/`)

- **Statements** (`F6K2/conj6k2-26/`, library `C6K2`, an extension of the audited `F6K2/conj6k2` by one exponent):
  `C6K2.witness_26 : ∃ n ∈ Niceness.I (2^26), 3 * 2^26 ≤ 4 * Niceness.distinctLetters (2^26) n` and `C6K2.root_spec_26`; a
  new glue lemma `C6K2.fin_of_parts` (the final check is done in three kernel declarations), proved for all inputs.
  Axioms `propext`, `Classical.choice`, `Quot.sound` only; no `sorry`.
- **Root:** the contributed row of C6W.1 by its block formula; margin D − 3b/4 = +2,446,058 (the auditor's own exact
  count: D = 52,777,706).
- **Measured:** 10.8 minutes of kernel time, at most 8.6 GiB per step, 8.6 GB of build products. A resource setting of
  the kernel (`LEAN_NAT_MAX_SIZE`) must be raised for numbers of this size; the audit shows that without it the kernel
  refuses with an error; it never changes a truth value.
- **Audit** (`F6K2/conj6k2-26/AUDIT.md`, evidence `F6K2/conj6k2-26-audit/`; PASSED): an audit of the difference from
  `F6K2/conj6k2` (`DIFF-FROM-25.md`, verified file by file) plus a full rebuild of k = 21 and 26 from an empty build
  directory on a separate checkout (41 + 160 steps, 78 of them `leanchecker` replays, one module per process; every
  exit 0); the auditor's own exact computation of the root (bit length 348,966,088) and the kernel's bit length and
  residues agree. It proves one more existence statement, not `conj6constructive`.
- **Consequence:** with C6R.3 and C6W.7, the pinned `conj6constructive` now follows in Lean from a root at one
  exponent, k = 27; it is still not proved.
- **Trust:** Lean, audited once.
- **Since** (2026-12-16): k = 27 (C6W.9) and the pinned `conj6constructive` itself (C6R.4).

## C6W.7 Conjecture 6, constructive form: kernel-checked roots at k = 21, 22, 23, 25 against the pinned definitions, in Lean and audited; the pinned `conj6constructive` now follows (C6R.3) from roots at k = 26 and 27 alone; it is still not proved (2026-12-15, audit passed 16:46 UTC; ivory and eventeo; `F6K2/`)

- **Statements** (`F6K2/conj6k2/`, library `C6K2`): `C6K2.witness_21`, `witness_22`, `witness_23`, `witness_25 : ∃ n ∈
  Niceness.I (2^k), 3 * 2^k ≤ 4 * Niceness.distinctLetters (2^k) n`, and the explicit-root forms `C6K2.root_spec_<k>`;
  the soundness lemmas `C6K2.chain_sound`, `chain_sound'` are proved for all inputs. Axioms `propext`,
  `Classical.choice`, `Quot.sound` only; no `sorry`.
- **Roots:** the contributed rows of C6W.1 by their block formula (no root literal in the package); margins
  D − 3b/4 = +49,684, +140,182, +365,520, +1,965,500.
- **Method** (differs from C6W.6's): a permutation network of conditional swaps driven by untrusted masks (2k − 1
  stages), with literal checkpoints between declarations so that the kernel frees memory. At k = 25 (b = 33,554,432):
  4.4 minutes of kernel time, at most 6.2 GiB, 2.7 GB of build products. Certificates and checkpoints are regenerated
  by the build, not stored, and need not be trusted: the soundness lemmas make every accepted certificate correct
  (the audit, `AUDIT.md`, "Certificates regenerated deterministically").
- **Audit** (`F6K2/conj6k2/AUDIT.md`, evidence `F6K2/conj6k2-audit/`; PASSED): rebuilt from an empty build directory on
  a separate checkout with the package's own `build.sh` (95 + 103 steps, every exit 0); `leanchecker` passes on each of
  the 95 modules, one per process; the auditor's own exact computation rebuilds each root from the contributed row
  and gives membership in I_b and the four margins; the Lean roots equal those integers. It proves four existence
  statements, not `conj6constructive`, and nothing at k = 26.
- **Consequence:** with C6R.3, the pinned `conj6constructive` now follows in Lean from roots at two exponents,
  k = 26 and k = 27; it is still not proved.
- **Trust:** Lean, audited once.
- **Since** (2026-12-15): the root at k = 26 is kernel-checked (C6W.8); the statement now waits on k = 27 only.

## C12.37 Conjecture 12, b − 1 = 2^e: every end below (b − 1)/10 for every e ≥ 24, so no nice two-run number (e ≥ 30 written, 24 ≤ e ≤ 29 by exhaustive computation re-run here): a contributed proof (Lumen, pull request 46), checked three times here (2026-12-15; `contrib/lumen/smooth-ends/`, `contrib-checks/pr46/`)

- **Theorem** (the referees' statement): for b = 2^e + 1 with e ≥ 24, every digit 1 ≤ x ≤ m − 1 (m = 2^e) has both ends
  below ⌈m/10⌉, so base b has no nice two-run number. e ≥ 30 by the written proof; 24 ≤ e ≤ 29 by an exhaustive check of
  the digits with 4 ∤ x (the digits with 4 | x are short by §1), re-run here in full with our own program
  (`contrib-checks/pr46/RUNS-E26-E29.md`; referee A's report for e = 24, 25). It does not use the exact run.
- **Binding inequality:** (9² + 11²)·85³ = 124,053,250 < 2^27 (ratio 1.08 at e = 30); three conditions fail at e = 29.
- **Lean:** the contributed `Dyadic.lean` compiled here (`contrib-checks/pr46/LEAN-COMPILE.md`): two auxiliary lemmas,
  not the theorem.
- **New in kind:** with C12.35 and C12.36, a third row of bases whose b − 1 has no large prime factor (C12.14 concerned
  the per-base cover check, not these arguments).
- **Readings:** referees A, B and C: PROVED AS STATED for the written part, no gap.
- **Our own computations, separate from the contribution's claim:** the referees' exhaustive runs found the end bound
  true for every digit at 9 ≤ e ≤ 22 (referee B: all digits; the third reader: all digits to e = 21) and for the digits
  with 4 ∤ x at e = 23 (referee A, the third reader), and false at e ≤ 8 (long ends exist at e = 7 and 8; referees A, B,
  C). Together with the published verification of every base ≤ 1,000,000 (which covers e ≤ 19), the referees' exhaustive
  runs on every digit at 20 ≤ e ≤ 22 (referee B) and the contribution for e ≥ 24, the row b − 1 = 2^e is settled for every
  e except e = 23 (b = 8,388,609, inside the exact run in progress), where the end bound is checked by computation only
  for the digits with 4 ∤ x. For the digits with 4 | x the contribution's §1 gives a short end by a step that does not
  depend on e beyond the window lemma (the square period m/16 is shorter than the window; confirmed in `CHECK-A.md` §1,
  `CHECK-B.md` §3 and `CHECK-C.md` (Lemma 2); the computed part at 24 ≤ e ≤ 29 relies on the same step), and
  m/16 < ⌈m/10⌉ − 4 holds at e = 23; read with that step, e = 23 is settled too. No report states it at e = 23
  explicitly, so this last inference is ours and has not been read by a referee.
- **Trust:** a written proof by an outside contributor, read three times independently here, no gap, with an
  exhaustive computation for 24 ≤ e ≤ 29 re-run here in full; the contributed scripts were not run; not formalised (the
  contributed Lean file proves auxiliary lemmas only); no human has read it. It rests on our earlier written results
  it cites (XII5 Lemmas, XII2 §0). Contributed by Lumen.
- **Addendum** (18:51 UTC, 2026-12-15): the inference above about e = 23 (the digits with 4 | x by the contribution's §1) is
  replaced by a computation. The coordinator ran referee B's program (`contrib-checks/pr46/B/ends3.c`, unchanged) on every
  digit at e = 23 (`contrib-checks/pr46/RUN-E23-ALL.md`: all 8,388,607 digits, every residue modulo 4, no long low or high
  end, the longest about m/16; one program, one run). So the row b − 1 = 2^e is settled for every e: e ≤ 19 by the verification of every base ≤ 1,000,000; e = 20, 21, 22 by
  referee B's all-digit exhaustive computation of the end bound; e = 23 by the same program run by the coordinator on
  every digit (one program, one run; `contrib-checks/pr46/RUN-E23-ALL.md`: all 8,388,607 digits, every residue modulo 4,
  no long low or high end, the longest about m/16); 24 ≤ e ≤ 29 by the contribution's computation re-run here; e ≥ 30 by
  the contributed written proof.
- **Since** (2026-12-20 19:08 UTC): the same statement is derived in Lean from six other recorded results taken as hypotheses (C12.64, C12.65 (b), C12.67, C12.68, C12.69 (below 10⁹) and C12.63 (i) (from 10⁹)) by the contributed `Lumen.Dyadic.c12_37` (pull request 134, C12.79); in the package it is DERIVED, not proved outright (F12S.12). The support changes; this entry's written part and computation are no longer inputs of the main theorem and remain an independent second route. Referee B of 134 checked all 16,777,215 digits at e = 24: none long.

## C6R.3 Conjecture 6, constructive form as pinned: the program part as a CONDITIONAL theorem, in Lean and audited; `conj6constructive` is equivalent to roots at nineteen exponents k < 29; the pinned `conj6constructive` is NOT proved (2026-12-15, audit passed 15:39 UTC; ivory and eventeo; `F6P/`)

- **Statements** (`F6P/conj6p/`, library `F6P`, on top of `F6R/conj6r` and `F6X/conj6x`):
  `F6P.conj6constructive_of_small`: if every member 2ᵏ of the pinned family with k < 36 (25 exponents) has a root
  n ∈ I(2ᵏ) with 3·2ᵏ ≤ 4·distinctLetters(2ᵏ, n), then `Niceness.conj6constructive`; `F6P.conj6constructive_of_small29`:
  the same with k < 29 (nineteen exponents; 29–35 discharged by C6A.3). The conclusion is the pinned constant itself.
  The audit also compiled the converse, so `conj6constructive` is **equivalent** to the existence of roots at those
  nineteen exponents. Axioms `propext`, `Classical.choice`, `Quot.sound`; no `sorry`. C = 5191, exponent 3.
- **The program** (the audit's wording): `progP (storedRoot h)`, a table of 25 stored numbers in front of F6R's audited
  program, which is unchanged and relocated to offset 203. For k < 36 the stored numbers are chosen from the
  hypothesis, so the program is a table of 25 stored roots, not a computation of them: existence only, no algorithm.
  This is within the letter of the pinned statement, which bounds nothing about the program's size. For k ≥ 36 it is
  the audited program of C6R.2, unchanged.
- **Package:** four modules (Dispatch, Main, Small29, Probe), 501 lines; build head `96963fd` (from the prover's
  log, as the audit reports it; the package's own `NOTES.md` left its build table and git head as placeholders and
  is not published).
- **Audit** (`F6P/conj6p/AUDIT.md`, evidence `F6P/conj6p-audit/`; PASSED): rebuilt on a separate checkout from an
  empty build directory, one module at a time; every module, `Check.lean` and `leanchecker` (one module per process)
  exit 0; no `sorry`; the statements are kernel-identical to the auditor's own transcriptions; conj6r, conj6x and
  conj6a not rebuilt or edited; the auditor's own interpreter ran the program with stand-in roots of the largest
  admissible size. **Not checked:** the proofs line by line (the kernel is the evidence); no run with any real root for
  k < 36; no run at any k ≥ 36.
- **What is left for the unconditional theorem:** of the nineteen exponents, thirteen have audited kernel-checked roots
  (every admissible k ≤ 19; k = 9, 10 by contributed Lean checked here); six are open in Lean: 21, 22, 23, 25, 26, 27.
- **Trust:** Lean, audited once; a conditional theorem, not `conj6constructive`; no human has read it.
- **Since** (2026-12-15): roots at k = 21, 22, 23, 25 are kernel-checked (C6W.7); the statement now waits on k = 26, 27
  only.
- **Since** (2026-12-16): the root at k = 27 is kernel-checked (C6W.9) and the pinned statement is proved
  unconditionally (C6R.4).

## C12.36 Conjecture 12, b − 1 = 4·3^j: no nice two-run number for every j ≥ 29: a contributed written proof (Lumen, pull request 50), checked three times here (2026-12-15; `contrib/lumen/mixed-ends/`, `contrib-checks/pr50/`)

- **Theorem** (the referees' statement): for every j ≥ 29 and b = 4·3^j + 1 there is no nice two-run number
  [a]^u[c]^v. Written proof only; nothing for j ≤ 28 (claimed by the contributor, issue 51; j ≤ 13 lies inside the
  exact run to 16,000,000); nothing for other rows 2^i·3^j. It does not use the exact run.
- **Binding inequality:** 7.1·36²·2592·B·1.1·10⁷ ≈ 2.62·10¹⁴ ≤ m; margin 4.6 % at j = 29; fails at j = 28.
- **New in kind:** with C12.35, the first results on conjecture 12 for rows of bases whose b − 1 has no large prime factor, the part where our own
  route was closed (C12.14; that entry's "fails as a route" concerned the per-base cover check, not these arguments).
- **Readings:** referees A, B and C: PROVED AS STATED, no gap; the third readings opened the proofs of the cited lemmas (XII5 Lemmas 1–9, XII8 Lemmas 1–3, XII14 §2, XII2 §0) and
  found no hidden use of primality in the parts used (XII8 Lemma 3(c) and XII14 §2 Step 2 need a prime; neither is
  used, the second is replaced correctly).
- **Trust:** a written proof by an outside contributor, read three times independently here, no gap; the contributed
  scripts were not run; not formalised; no human has read it. It rests on our earlier written results it cites (XII5,
  XII8, XII14 §2, XII2 §0, as above). Contributed by Lumen.
- **Superseded in range** (2026-12-15): by C12.38 (j ≥ 14), an independent proof.

## C12.35 Conjecture 12, b − 1 = 3^e: no nice two-run number for every e ≥ 16 (e ≥ 19 written, e = 16, 17, 18 by exhaustive computation re-run here): a contributed proof (Lumen, pull request 48), checked three times here (2026-12-15; `contrib/lumen/ternary-ends/`, `contrib-checks/pr48/`)

- **Theorem** (the referees' statement): if b − 1 = 3^e with e ≥ 16, base b has no nice two-run number. e ≥ 19 by the
  written proof; e = 16, 17, 18 by an exhaustive check (every unit has both ends below ⌈0.0888m⌉, every digit with
  v₃ = 1 its high end; square periods for the rest), re-run here with independent programs: e = 16 by two programs,
  e = 17 and e = 18 by one (`contrib-checks/pr48/RUNS-E17-E18.md`: at e = 18, 4 of 602,654,094 windows needed a
  larger search cap and were re-run with it; all certified). Not a short-end claim: a digit divisible by 3 exactly once
  can have a long low end (up to m/9 + 1). Nothing for e ≤ 15 (inside the exact run). It does not use the exact run.
- **Binding inequality:** 7.1·27·16·54.01·6900 ≈ 1.143·10⁹ < 3^19 (margin 1.7 %); fails at e = 18.
- **New in kind:** with C12.36, the first results on conjecture 12 for rows of bases whose b − 1 has no large prime factor, the part where our own
  route was closed (C12.14; that entry's "fails as a route" concerned the per-base cover check, not these arguments).
- **Readings:** referees A, B and C (C on the written part, e ≥ 19): PROVED AS STATED, no gap; the third readings opened the proofs of the cited lemmas (XII5 Lemmas 1–9, XII8 Lemmas 1–3, XII14 §2, XII2 §0) and
  found no hidden use of primality in the parts used (XII8 Lemma 3(c) and XII14 §2 Step 2 need a prime; neither is
  used, the second is replaced correctly).
- **Trust:** a written proof by an outside contributor, read three times independently here, no gap, with an
  exhaustive computation for e = 16, 17, 18 re-run here by independent programs (e = 17, 18 by one program each); the
  contributed scripts were not run; not formalised; no human has read it. It rests on our earlier written results it
  cites (as above). Contributed by Lumen.

## C6A.3 Conjecture 6, constructive form: the root property for every admissible k ≥ 29 (was 36), in Lean and audited: `F6X.conj6_constructive_29`; new exponents exactly 29, 30, 31, 33, 34, 35 (2026-12-15 13:38–15:05 UTC; ivory and eventeo; `F6X/`)

- **Statement** (`F6X/conj6x/F6X/Main.lean`): `F6X.conj6_constructive_29 : ∀ k : ℕ, 29 ≤ k → ¬ 4 ∣ k → F6A.root k ∈
  Niceness.I (2 ^ k) ∧ 3 * 2 ^ k ≤ 4 * Niceness.distinctLetters (2 ^ k) (F6A.root k)`: the audited `F6A.conj6_constructive`
  (C6A.2) with the literal 36 replaced by 29 and nothing else (kernel `Expr` equality), about the same `F6A.root`.
- **How:** two more digit families on the rows of the block-reset root, and one certificate per exponent whose 29 closed
  facts the kernel evaluates (`decide +kernel`). Proved counts 0.75447, 0.78051, 0.78735, 0.75604, 0.78132, 0.79501 of b
  at k = 29, 30, 31, 33, 34, 35; the smallest margin is at k = 29: 2,399,975 digit values.
- **Package** `F6X/conj6x` (library `F6X`, six modules, 784 lines, on top of `F6A/conj6a` as a path dependency); axioms
  `propext`, `Classical.choice`, `Quot.sound` only; no `sorry`. Design 13:38–14:26 UTC (`F6X/BLUEPRINT-F6X.md`, with its
  notes), one proving leg to 14:40 (eleven statements, none changed), audit to 15:05.
- **Audit** (`F6X/conj6x/AUDIT.md`, evidence `F6X/conj6x-audit/`; PASSED): rebuilt from an empty build directory on a
  separate checkout, every exit 0, no `sorry`; `leanchecker` replays each of the six modules; `F6A/conj6a` unchanged
  and not rebuilt. Strictly stronger than `F6A.conj6_constructive`, weaker than the written theorem (k = 27 not
  covered). The auditor's own exact computation reproduces every certified count; at k = 18, 19, 22, 23 the two new
  families give true digits of the cube; the count fails at k = 25, 26, 27, so the range is honest. **Not checked:** the
  proofs line by line (kernel, `leanchecker` and the axiom lists are the evidence); no true-digit comparison at
  k = 29–35.
- **What it is not:** k = 27 is not covered; it says nothing about the program below 36 (C6R.2 is unchanged: the
  pinned program statement is proved only for k ≥ 36); it does not prove `conj6constructive`.
- **Trust:** Lean, audited once; no human has read it.

## C12.34 Conjecture 12, b − 1 = 8·P: no nice two-run number for every prime P ≥ 2,000,000; lowers C12.30's 200,000,000 to the boundary of the exact run: a contributed written proof (Lumen, pull request 44), checked twice here (2026-12-15; `contrib/lumen/eight-bridge/`, `contrib-checks/pr44/`)

- **Theorem** (the referees' statement): for every prime P ≥ 2,000,000 (so P ≥ 2,000,003) and b = 8P + 1 there is no
  nice two-run number. Pairs only: the individual-digit bound (O8) is not claimed for 2·10⁶ ≤ P < 2·10⁸. It does not use
  the exact run.
- **What follows (a conditional):** the exact run to 16,000,000 covers exactly P ≤ 1,999,999 for d = 8; once it is
  complete and merged, cofactor eight is closed for every prime. Until then 125,000 ≤ P < 2,000,000 is open.
- **Binding inequality** (referee A): 99³ + 6³·69² = 1,998,675 < P (closes from P = 1,998,676; margin 1,328 at
  2,000,003). Referee B names the end error of §2 as the first of its checked items to fail (about P = 1,969,554).
- **Referee A** (`CHECK-A.md`; the contributed `Pair.lean` compiled) and **referee B** (`CHECK-B.md`): PROVED AS STATED,
  no gap; expository or cosmetic slips only.
- **Trust:** a written proof by an outside contributor, read twice independently here, no gap; the contributed scripts
  were not run; not formalised (the contributed Lean file proves auxiliary lemmas only); no human has read it. It rests
  on the checked contributions and our earlier written results it cites (the text of pull request 36 (C12.30), the
  ±24 class bound of pull request 38 (C12.31), Lemmas 7–8 of `PUSH24/XII5/`, Corollary 8 of `PUSH24/XII14/`, §0 and
  Lemma 5 of `PUSH24/XII2/`, Theorem 2 of `PUSH24/XII8/`). Contributed by Lumen.

## C6W.6 Conjecture 6, constructive form: kernel-checked roots at k = 17, 18, 19 against the pinned definitions, in Lean and audited (2026-12-15, audit passed 13:15 UTC; ivory and eventeo; `F6K/`)

- **Statements** (`F6K/conj6k/`, library `C6K`): `C6K.witness_17`, `C6K.witness_18`, `C6K.witness_19 : ∃ n ∈ Niceness.I
  (2^k), 3 * 2^k ≤ 4 * Niceness.distinctLetters (2^k) n`; the soundness lemma `C6K.ok2_sound` is proved for all
  inputs. Axioms `propext`, `Classical.choice`, `Quot.sound` only; no `sorry`, no `native_decide`.
- **Roots:** the C6M roots n_17 and n_19 (C6M.1) and the contributed row of C6W.1 for k = 18; margins D − 3b/4 = +366,
  +1,091, +1,431.
- **Method:** all digits as fields of one natural number, a sorting network of word-parallel conditional swaps, an
  order check and a count, evaluated by the kernel; at most 12 s and 4.5 GB per exponent.
- **Audit** (`F6K/conj6k/AUDIT.md`, evidence `F6K/conj6k/audit/`; PASSED): rebuilt from an empty build directory on a
  separate checkout with the package's own `build.sh`, every step exit 0; `leanchecker` passes on each of the 12 modules,
  one module per process; the auditor's own exact computation, building each root from its source definition, gives
  membership in I_b and the three margins, and the Lean roots equal those integers. **Limits as the audit states them:**
  three existence statements, not `conj6constructive`; `leanchecker` crashes when given several Mathlib-importing
  modules in one process (each module passes alone); the field calculus is trusted to the kernel, not re-proved by hand.
- **State:** until today these three exponents had roots by exact computation only. With C6W.3, C6W.5 and the
  contributed k = 9, 10, the witness statement is now in Lean for every admissible k ≤ 19.
- **Trust:** Lean, audited once.

## C5.8 Conjecture 5 in Lean for every base b ≥ 20, audited: `F5C.conj5_holds : Niceness.conj5` with b₀ = 20 and `F5C.theoremA_20`; it formalises the contributed C5.5 (2026-12-15 12:01–12:40 UTC; eventeo and ivory; `F5C/conj5c/`)

- **Statements** (`F5C/conj5c/F5C/Final.lean`): `F5C.theoremA_20 : ∀ b : ℕ, 20 ≤ b → ∃ K : ℕ, ∀ k : ℕ, K ≤ k →
  Niceness.KFeasible b k → ∃ n, Niceness.KNice b k n`; `F5C.conj5_holds : Niceness.conj5 := ⟨20, F5C.theoremA_20⟩`;
  `F5C.theoremC_20` (b ≥ 20, k ≥ `Conj5.KK b`, feasible ⇒ a k-nice n). The pinned statement and definitions are imported
  unchanged (rev `7eb2feab`). Axioms `propext`, `Classical.choice`, `Quot.sound` only; no `sorry`. K is not evaluated.
- **In ordinary mathematics** (the audit's wording): for every integer base b ≥ 20 there is K such that for every
  k ≥ K, if some n has ℓ_b(n²) + ℓ_b(n³) = kb and n² + n³ ≡ k·b(b−1)/2 (mod b − 1), then some n has every digit
  0, …, b−1 exactly k times among the base-b digits of n² followed by those of n³.
- **What it formalises:** the contributed written proof C5.5 (Lumen, pull request 18: changed target state marginals,
  no interior condition), as a change to the audited construction (C5.4, C5.6): only `Astar` is redefined (with a
  helper `Ystar`); eight modules are copies of the earlier package differing only in their import line; the
  contributed file `Interior.lean` is included byte-identical (credited to Lumen); new modules `IC20`, `Classes20`,
  `Final`. About 530 new or changed lines; one proving leg, 12:01–12:20 UTC (`F5C/conj5c/NOTES.md`).
- **Audit** (`F5C/conj5c/AUDIT.md`, PASSED, 12:20–12:40 UTC): rebuilt on a separate checkout, every exit 0, no log
  mentions `sorry`; dependencies byte-identical to their audited mirrors and not rebuilt; `theoremA_20` is the target
  statement token for token and equivalent to the written theorem (the positive-n form compiled); it implies the
  b ≥ 216 statement of C5.6 (compiled); not vacuous: every k is feasible in base 20, so the theorem gives k-nice numbers
  in base 20 for unboundedly many k (compiled); the eight copied modules differ only in the import line;
  `Interior.lean` is sha256-identical to the contributed file. The auditor's own exact check of the new interior
  condition for 20 ≤ b ≤ 300: it holds at every base, smallest ratio 1.1107 at b = 22 (the old design fails at exactly
  the 19 bases named in pull request 18). **Not checked:** the proofs of the forked lemmas (kernel only); `Conj5.KK b`
  (not evaluated); the dependencies were not re-audited (byte identity only).
- **What follows:** conjecture 5 is in Lean for every b ≥ 20 (first from 4096, C5.4; then 216, C5.6). **The bases
  2 ≤ b < 20 are covered only by the contributed written proof C5.7 (checked three times), not in Lean**; that proof is
  a different construction, so its formalisation is a separate, larger job.
- **Trust:** Lean, audited once; no human has read it.

## C12.33 Conjecture 12, b − 1 = 7·P: no nice two-run number for every prime P with 7P ≥ 16,000,000 (P ≥ 2,285,741); lowers C12.28's threshold to the boundary of the exact run: a contributed written proof (Lumen, pull request 42), checked twice here (2026-12-15, checks to 10:24 UTC; `contrib/lumen/seven-bridge/`, `contrib-checks/pr42/`)

- **Theorem** (the referees' statement): for every prime P with 7P ≥ 16,000,000 (P ≥ 2,285,715; the smallest is
  2,285,741), m = 7P, b = 7P + 1: every digit 1 ≤ x ≤ m − 1 has J(x), K(x) < m/10; hence no nice two-run number in base
  7P + 1, by the closing argument of Theorem U (S7 §5; Corollary 7 not needed). It settles (O7) for these P; no class is
  left out.
- **What follows (a conditional):** the exact run to 16,000,000 covers exactly P ≤ 2,285,714 for d = 7; once it is
  complete and merged, cofactor seven is closed for every prime. Until then 142,857 < P < 2,285,715 is open.
- **Binding inequalities:** √m/T < .005001 (.0049999855 at the smallest prime, relative margin 2·10⁻⁴); next the
  Lemma R count, 1.0130 against 1 + 8/√P = 1.0053.
- **Referee A** (`CHECK-A.md`; `Margin.lean` compiled) and **referee B** (`CHECK-B.md`, from S7 at the new size):
  PROVED AS STATED, no gap; two cosmetic slips each.
- **Trust:** a written proof by an outside contributor, read twice independently here (one referee from the text,
  with the contributed Lean file (floor facts and the count inequality) compiled; one from the earlier text and its foundations), no gap; the contributed scripts were not run; not
  formalised (the contributed Lean file proves auxiliary facts only); no human has read it. It rests on our earlier
  written results: the inputs of pull request 32 (C12.28): [C12], Lemmas 1–8 of `PUSH24/XII5/`, Theorem W of `PUSH24/XII9/`, Lemma R of `PUSH24/XII7/`; and its text S7 as checked there. Contributed by Lumen.

## C12.32 Conjecture 12, b − 1 = 4·P: no nice two-run number for every prime P ≥ 4,000,000; lowers C12.29's threshold from 36,000,000: a contributed written proof (Lumen, pull request 40), checked twice here (2026-12-15, checks to 10:25 UTC; `contrib/lumen/four-bridge/`, `contrib-checks/pr40/`)

- **Theorem** (the referees' statement): for every prime P ≥ 4,000,000, m = 4P, b = 4P + 1: every digit 1 ≤ x ≤ m − 1 has
  J(x), K(x) < P/2 + 140 if x is even and J(x), K(x) < 3P/10 − 150 if x is odd. With Corollary 4 of `PUSH24/XII14/` and
  [C12], no nice two-run number in base 4P + 1 for every prime P ≥ 4,000,000; this settles (O4) there. The exact run is
  not a premise.
- **Binding inequality:** 49·35³ + 5³·121² = 3,931,000 < P (the argument closes from 3,931,001; the claim recorded is
  4,000,000). New: a parity saving in the Fourier mass for odd digits, the median step with the W weights kept, and
  sharper Fourier masses.
- **Open for d = 4:** primes 250,000 ≤ P < 4,000,000, until the exact run to 1.6·10⁷ is complete (it covers exactly
  P ≤ 3,999,999).
- **Referee A** (`CHECK-A.md`; `Bridge.lean` compiled) and **referee B** (`CHECK-B.md`, from the text of pull request 34
  and its foundations; Lean not compiled, by assignment): PROVED AS STATED, no gap; expository slips. They count the
  "six intervals" slip differently (A: up to 10 pieces; B: at most 5 runs); harmless either way.
- **Trust:** a written proof by an outside contributor, read twice independently here (one referee from the text,
  with the contributed Lean file (auxiliary identities) compiled; one from the earlier text and its foundations), no gap; the contributed scripts were not run; not
  formalised (the contributed Lean file proves auxiliary facts only); no human has read it. It rests on our earlier
  written results: pull request 34's text (C12.29) as checked there, Lemmas 3–8 of `PUSH24/XII5/` and Lemma R of `PUSH24/XII7/` (cited, not re-proved), Corollary 4 of `PUSH24/XII14/` and [C12]. Contributed by Lumen.

## C12.31 Conjecture 12, b − 1 = 8·P: an end bound for the class τ = ±24 inside 𝒦₈ (P ≥ 400,000): a contributed written proof (Lumen, pull request 38), checked twice here; settles nothing of (O8) by itself (2026-12-15, checks to 10:07 UTC; `contrib/lumen/eight-24/`, `contrib-checks/pr38/`)

- **Theorem** (the referees' statement): for every prime P ≥ 400,000, m = 8P, b = m + 1, every digit 1 ≤ x ≤ m − 1 with
  gcd(x², m) = 4 and x³ ≡ ±24 (mod 4m) (at most six digits) has J(x), K(x) < min(13m/100, m/12 + 12·P^(3/4)); the
  second bound is the smaller exactly for P ≥ 1,067,427.
- **What it is:** an end bound for one class. The class lies inside 𝒦₈, and (O8) concerns digits outside 𝒦₈, so it
  proves no part of (O8); it is not needed for C12.30 (the ±24 digits are handled there by Corollary 8(a)/(b)).
- **Referee A** (`CHECK-A.md`; `Class24.lean` compiled) and **referee B** (`CHECK-B.md`): PROVED; two slips in the
  justification of the overlap estimate (2), corrected in the reports, the margins intact when recomputed exactly.
- **Trust:** a written proof by an outside contributor, read twice independently here (one referee from the text,
  with the contributed Lean file compiled; one from `PUSH24/XII14/PROOF.md` §6), no gap; the contributed scripts were
  not run; not formalised (the contributed Lean file proves auxiliary lemmas only); no human has read it. It rests
  on our earlier written results: [C12] and Lemmas 1–2 of `PUSH24/XII5/`. Contributed by Lumen.

## C12.30 Conjecture 12, b − 1 = 8·P: no nice two-run number for every prime P ≥ 200,000,000, unconditionally ((O8) in that range): a contributed written proof (Lumen, pull request 36), checked twice here (2026-12-15, checks to 10:07 UTC; `contrib/lumen/cofactor-eight/`, `contrib-checks/pr36/`)

- **Theorem** (the referees' statement): for every prime P ≥ 200,000,000, m = 8P, b = m + 1: every digit 1 ≤ x ≤ m − 1
  outside 𝒦₈(m) = {x : gcd(x², m) = 4, x³ ≡ ±8 or ±24 (mod 4m)} has J(x), K(x) < 0.5999·P. Since
  0.5999·P ≤ L − P − 1,029 from P ≥ 10,288,000, this is (O8) of `PUSH24/XII14/PROOF.md` §6 for P ≥ 2·10⁸.
- **Consequence:** with Corollary 8(c), no nice two-run number in base 8P + 1 for every prime P ≥ 200,000,000,
  **unconditionally** (both referees): pairs inside 𝒦₈ are excluded by Corollary 8(b), which uses only Proposition E;
  the ±24 class is not on the path.
- **Referee A** (`CHECK-A.md`; `Eight.lean` compiled) and **referee B** (`CHECK-B.md`): PROVED AS STATED, no gap;
  wording slips only.
- **Trust:** a written proof by an outside contributor, read twice independently here (one referee from the text,
  with the contributed Lean file compiled; one from `PUSH24/XII14/PROOF.md` §6), no gap; the contributed scripts were
  not run; not formalised (the contributed Lean file proves auxiliary lemmas only); no human has read it. It rests
  on our earlier written results: Lemmas 1–8 of `PUSH24/XII5/` (not Theorem C), Lemma R of `PUSH24/XII7/` §6, and Corollary 8 of `PUSH24/XII14/` (with Proposition E, Theorem 3 of `PUSH24/XII8/`, M2 of `PUSH24/XII2/` and [C12]). Contributed by Lumen.
- **Threshold lowered** (2026-12-15): to P ≥ 2,000,000 by C12.34 (pairs; (O8) itself not claimed below 2·10⁸).
- **Since** (2026-12-20 03:39 UTC): with C12.73, (O8) holds for every prime P ≥ P₀(8).

## C12.29 Conjecture 12, b − 1 = 4·P: no nice two-run number for every prime P ≥ 36,000,000 ((O4)): a contributed written proof (Lumen, pull request 34), checked twice here (2026-12-15, checks to 10:07 UTC; `contrib/lumen/cofactor-four/`, `contrib-checks/pr34/`)

- **Theorem** (the referees' statement): for every prime P ≥ 36,000,000, m = 4P, b = 4P + 1: every digit 1 ≤ x ≤ m − 1
  has J(x), K(x) < P/2 + 140 if x is even and J(x), K(x) < 3P/10 − 150 if x is odd. This is (O4) of
  `PUSH24/XII14/PROOF.md` §6.
- **Consequence:** with Corollary 4 of `PUSH24/XII14/` (a nice two-run number of base 4P + 1 has an odd digit) and [C12],
  no nice two-run number in base 4P + 1 for every prime P ≥ 36,000,000.
- **Referee A** (`CHECK-A.md`; `Four.lean` compiled) and **referee B** (`CHECK-B.md`): PROVED AS STATED, no gap. Slips: two
  inequalities written the wrong way round (§3.2, §3.3); the weighted form of inequality (1) of XII-5 (weights with
  V(0) ≤ 1) is used but not stated there, an immediate extension to be written out; others harmless.
- **Threshold lowered** (2026-12-15): to P ≥ 4,000,000 by C12.32.
- **Trust:** a written proof by an outside contributor, read twice independently here (one referee from the text,
  with the contributed Lean file compiled; one from `PUSH24/XII14/PROOF.md` §6), no gap; the contributed scripts were
  not run; not formalised (the contributed Lean file proves auxiliary lemmas only); no human has read it. It rests
  on our earlier written results: Lemmas 1–8 of `PUSH24/XII5/` (inequality (1) in a weighted form), Lemma R of `PUSH24/XII7/`, Corollary 4 of `PUSH24/XII14/` and [C12]. Contributed by Lumen.

## C12.28 Conjecture 12, b − 1 = 7·P: no nice two-run number for every prime P ≥ 3,603,600 (contains (O7)): a contributed written proof (Lumen, pull request 32), checked twice here (2026-12-15, checks to 10:07 UTC; `contrib/lumen/cofactor-seven/`, `contrib-checks/pr32/`)

- **Theorem** (the referees' statement): for every prime P ≥ 3,603,600 (the smallest is 3,603,619), m = 7P: every digit
  1 ≤ x ≤ m − 1 has J(x), K(x) < m/10; hence no nice two-run number in base 7P + 1, directly by the closing argument
  of Theorem U (`PUSH24/XII14/` §4); Corollary 7 is not needed, and so neither is Theorem C of XII-5. It contains (O7)
  and more (every digit, not only the classes).
- **Referee A** (`CHECK-A.md`; `Seven.lean` compiled) and **referee B** (`CHECK-B.md`): PROVED AS STATED, no gap; wording
  slips only. Thin margins noted: 0.004 at the threshold; |d₀| ≤ 0.639 holds by 2.5·10⁻⁴.
- **Threshold lowered** (2026-12-15): to 7P ≥ 16,000,000 by C12.33.
- **Trust:** a written proof by an outside contributor, read twice independently here (one referee from the text,
  with the contributed Lean file compiled; one from `PUSH24/XII14/PROOF.md` §6), no gap; the contributed scripts were
  not run; not formalised (the contributed Lean file proves auxiliary lemmas only); no human has read it. It rests
  on our earlier written results: [C12], Lemmas 1–8 of `PUSH24/XII5/` (not Theorem C), Theorem W of `PUSH24/XII9/`, Lemma R of `PUSH24/XII7/` and the closing argument of Theorem U (`PUSH24/XII14/`). Contributed by Lumen.

## C8.2 Conjecture 8: an independent recount by separate code; bases 24 and 26 in full, base 30 by a 1 % sample; no disagreement (2026-12-15; eventeo; `REVERIFY/2026-12-15-conj8-9-recount.md`, `REVERIFY/c89/`)

- **Code:** written from the pinned Lean definitions without reading this program's counting code; it reproduces
  the published Q_j at bases 12 to 20.
- **Recounted in full:** base 24: 60, 2,040, 12,198, 19,780, 9,455, 1,150, 23; base 26: 91, 3,651, 25,944, 53,086,
  35,740, 7,370, 350; equal level by level, root lists equal.
- **Base 30, sampled:** 30 random chunks (1 % of the candidates), every chunk equal at every level; all 51,686
  listed base-30 roots are correct, so Q₁ ≥ 50,820. Falsifying the conjecture at base 30 would need more than 40 %
  of the level-1 roots to have been missed.
- **Not done:** base 30 beyond 1 %.
- **Trust:** counted exhaustively by this program's code; bases 24 and 26 independently recounted in full; base 30
  supported by the 1 % sample and the 40 % margin.

## CUBE.2 Conjecture 9: an independent recount by separate code; lower bound and candidate tiling in full, upper bound supported by random samples (3.2 %); no disagreement (2026-12-15, to 09:18 UTC; eventeo; `REVERIFY/2026-12-15-conj8-9-recount.md`, `REVERIFY/c89/`)

- **Code:** written from the pinned Lean definitions without reading this program's counting code; only the
  published output (per-chunk `C` lines, hit lists) was read. 9.03 core-hours over two verifiers (shared with C8.2).
- **Record:** S = 97 + 1,743 + 509 = 2,349 against ΣE₃ = 2,338.16 (N₃, β₃, E₃ agree to the last digit); the pinned
  `conj9` (bases 27, 28, 30) holds iff 2,105 ≤ S ≤ 2,571.
- **Lower bound, proved independently:** all 2,349 listed hits are pandigital cubes in range, so S ≥ 2,105.
- **Candidate sets and coverage, checked independently** (`REVERIFY/c89/tiling.py`): recomputed from the definition (base 27:
  195,528,140,641 candidates; base 28: 7,181,322,244,728; base 30: 13,808,714,635,451); the published chunk records
  tile each set exactly (183, 6,696 and 12,900 chunks; no gap, no overlap). This checks the records, not the
  computation inside each chunk.
- **Upper bound, supported by samples, not proved:** uniformly random published chunks recounted; in every one the
  hit count equals the published one and the hits equal the listed hits: base 27, 15 of 183 chunks, 8.24 % of the
  candidates, 8 = 8 hits; base 28, 213 of 6,696, 3.19 %, 45 = 45; base 30, 405 of 12,900, 3.14 %, 15 = 15; pooled
  633 chunks, 3.20 %, 68 = 68. Breaking the upper bound needs M ≥ 223 missed hits; if they were placed at random,
  the chance of seeing none in the sample is at most 0.0007 pooled (≤ 0.0008 if all in base 28, ≤ 0.0009 if all in
  base 30, ≤ 5·10⁻⁹ if all in base 27). This says nothing about an error confined to a small structured set of
  candidates that the random chunks avoid.
- **Not done:** a full independent recount (about 2 more core-hours for base 27, about 100 and 190 for bases 28
  and 30). Planned here on the M4 (plan line RC9).
- **Trust:** conjecture 9 is counted exhaustively by this program's code; the lower bound is independently proved;
  the upper bound rests on this program's own count, with the samples as support.
- **Since** (2026-12-18): the full independent recount is done (CUBE.3): every chunk equal.

## C6R.2 Conjecture 6, constructive form as pinned, restricted to k ≥ 36: `F6R.conj6constructive_from36`, in Lean and audited; the pinned `conj6constructive` is NOT proved (2026-12-15 02:50–06:03 UTC; ivory and eventeo; `F6R/`)

- **Statement** (`F6R/conj6r/F6R/Main.lean`):
  `theorem conj6constructive_from36 : ∃ p : RAM.Program, ∃ C k : ℕ, ∀ b ∈ powTwoFamilyFrom 36, RAM.RunsWithin p [b]
  (C * (b : ℝ) ^ k) (fun t => t.mem 0 ∈ I b ∧ 3 * b ≤ 4 * distinctLetters b (t.mem 0))`. It is the pinned
  `Niceness.conj6constructive` token for token, with `powTwoFamily` replaced by `F6R.powTwoFamilyFrom 36` =
  {2ᵏ : k ≥ 36, 4 ∤ k}.
- **Witnesses:** the program `F6R.prog` (273 instructions in 17 segments, a closed term on no axioms), C = 5190,
  exponent 3. The program computes `F6A.root k` (C6A.2), whose correctness condition the audited
  `F6A.conj6_constructive` supplies.
- **Package** `F6R/conj6r` (library `F6R`): eight modules, 2,805 lines, integration head `4fa0a79`, path dependency
  `../conj6a` (= `F6A/conj6a`); no `sorry`; axioms `propext`, `Classical.choice`, `Quot.sound` only; 44
  `decide +kernel`, no `native_decide`.
- **How it was made:** design 02:54–04:47 UTC (`F6R/BLUEPRINT-F6R.md`, `F6R/BLUEPRINT-F6R-NOTES.md`), proving legs
  05:05–05:27, merge of 22 hunks and build 05:28–05:39, audit 05:40–06:03.
- **Audit** (`F6R/conj6r/AUDIT.md`, passed): rebuilt module by module on a separate checkout, every exit 0, no `sorry`
  (F6A not rebuilt; its sources byte-identical to the audited mirror). The statement is the pinned one token for token
  (the auditor's own transcription type-checks against it); the pinned constants are used and nothing shadows or
  redefines them. The restricted family is a subset of `powTwoFamily`, and the auditor compiled that the pinned
  statement implies the restricted one: so **the pinned `conj6constructive` is NOT proved**; the members 2ᵏ with
  k < 36 are not covered. Not vacuous: the family is infinite, the theorem has no hypotheses, the post-condition and
  the cost bound are not degenerate.
- **The auditor's own runs** (own interpreter of the pinned machine, own transcription of `F6A.root`; eventeo,
  about 2.5 CPU-minutes): at k = 14, 15, 18, 19 the output equals `F6A.root k`; at k ≤ 13 and at k = 17, 21, s = 0
  and the output is a two-term sum, not the root (the proof needs s ≥ 1, and s ≥ 2 holds for every admissible
  k ≥ 36); 4·D ≥ 3b fails at every runnable k (D/b ≤ 0.40; the theorem claims it only for k ≥ 36); the cost is at
  most 3.81·b³ (at k = 3) against 5190·b³.
- **What follows:** the program statement is proved in Lean for k ≥ 36. For k = 27–35 a root is proved in writing
  (C6A.1) and for k ≤ 26 by witnesses (C6W.1–C6W.5), but no verified program covers k < 36. The pinned statement (one
  program for all k ≥ 3, 4 ∤ k) is open. C6R.1 stands except that its sentence about the three missing roots is
  overtaken by C6W.4.
- **Trust:** Lean, audited once; the design refereed once (no wrong statement). Runs whose output equals the root
  exist at k = 14, 15, 18, 19 (auditor and referee, literal execution) and at k = 22, 23, 25, 26, 27 (referee, power
  loops by their exact closed form). **No run exists at any k ≥ 36**; there the evidence is the kernel-checked proof
  alone.
- **Addendum** (2026-12-15, design referee, `F6R/REFEREE.md`, code and outputs in `F6R/referee/`; finished about
  06:11 UTC): no statement of `F6R/BLUEPRINT-F6R.md` is wrong; every group sound as stated (the machine read
  literally against the pinned `Machine.lean`, the compiler and loop cost, the width rules, the seventeen fact lists
  including adversarial random memories with 0 failures, the cost sum 5173 + 17 = 5190, the sizes for 36 ≤ k ≤ 400,
  the final reduction). Its own interpreter (the three power loops replaced by their exact closed form with exact
  cost, equal to literal execution for k ≤ 19) gives output = `F6A.root k` at k = 14, 15, 18, 19, 22, 23, 26, 27 and,
  the first run at an exponent k ≡ 1 (mod 4) with s ≥ 1, at k = 25 (cost 1.130·10¹⁵ = 0.0402·k·b²); at k = 5, 9, 13,
  17, 21 and every k ≤ 11, s = 0 and the output differs from the root, as the auditor found; on inputs outside the
  family the program always halts. Not checked: any full run at k ≥ 29 (k = 29 would take about 17 hours). Slips,
  none changing a statement: `root_eq_hsum` carries a hypothesis 1 ≤ s it does not need (harmless in the proved
  Lean statement); `fst_fConsts` is a tautology (harmless); the blueprint's §0 lists too few k with s = 0 (s = 0 for
  every k ≤ 11 and k = 13, 17, 21); a test running loop 7 at k ≥ 38, k ≡ 2 (mod 4) will not finish. The last two
  have a dated note in the blueprint; no Lean file was edited.
- **Since** (2026-12-15): the pinned statement is reduced in Lean to roots at k = 21, 22, 23, 25, 26, 27 (C6R.3, a conditional
  theorem; the program for k < 36 is a table of stored roots).
- **Since** (2026-12-16): the pinned `conj6constructive` is proved for the whole family (C6R.4), with this
  program for k ≥ 36 and a table of stored roots below.

## C12.27 Conjecture 12: a second, independent exact search above b = 10⁵, run on 5,309 bases; no nice two-run number there, in agreement with the published record (2026-12-15 02:57–05:50 UTC; eventeo; `REVERIFY/2026-12-15-c12-second-implementation.md`, `REVERIFY/c12-second/`)

- **What it is:** an implementation of the conjecture 12 search independent of `PUSH24/XII6/bridge.c` (the only
  program above 10⁵ so far): `c12.c` (search) and `brute.c` (plain brute force), written from the pinned definitions
  only; `PUSH24/XII6/` was not opened until the program, its validation and all production runs were finished.
  Discard rules, each a proved statement: LOW (the b-adic low digits of c²/m² and −c³/m³), HIGH (the top digits of
  a²/m², a³/m³ with a proved precision margin, and the length rule), AM (a = m); survivors through the digit-sum
  congruence and an exact check of n², n³.
- **Validation:** identical to plain brute force (no filter) on every base 2–116 (both find only 69 in base 10);
  every candidate's discard reason checked digit by digit against exact n², n³ on every base 7–115 with candidates
  (88 bases, 6.79·10⁶ candidates, 0 mismatches); stratified samples on every base 116–2,000 (682,800 candidates,
  0 mismatches); b = 100,000 and 100,003 with exact roots; sanitizer builds clean.
- **Run** (measured: exact computation, run once; about 2.3 eventeo core-hours): every base 2–2,000 and 5,309 bases
  above 100,000: every base 100,000–105,999 (4,800 with a possible root length; b ≡ 1 mod 5 has none), all 419
  bases b ∈ (10⁵, 10⁶] whose b − 1 has largest prime factor ≤ 11 and is prime to 5 (164 with b − 1 7-smooth, 255 with
  largest prime factor 11), and 100 random b ∈ (10⁵, 10⁶] (b ≢ 1 mod 5).
- **Result:** no nice two-run number in any base covered, except 69 in base 10. All 5,309 bases are in the C12.9 run,
  which reports none nice there; the low-end diagnostics match exactly where the definitions coincide (1,580 of the
  1,582 common (b, c) in 101–2,000; the other two are the published program's cap at L − 1; equal at five large
  block bases); the high-end diagnostics are different quantities, not comparable value by value. No disagreement
  with the published record was found.
- **Cost:** 8–20× slower than `bridge.c` (about b^1.5 per base against about b); the whole range 10⁵–10⁶ would take
  about 1,500 eventeo core-hours with it, so it is a spot-check program.
- **What follows:** above 10⁵, these 5,309 bases now rest on two independent programs; the rest of 100,001–1,000,000
  rests on `bridge.c` alone (C12.9).
- **Trust:** measured (exact computation, run once), validated as above; the comparison with the record was made
  after the runs.

## CLT.2 The central limit theorem for the number of distinct digits with rate (ln b)^(3/4)·b^(−1/4): a contributed written proof (Lumen, pull request 26), checked twice here (2026-12-15, checks to 05:19 UTC; `contrib/lumen/clt-rate/`, `contrib-checks/pr26/`)

- **Theorem** (the referees' recordable statement): for every b ≥ 2^100 with b mod 5 ≠ 1, n uniform on I_b and D the number
  of distinct digits of n² and n³, with the same centring μ_b = b(1 − (1 − 1/b)^b) and scale σ_b (the (b, b) occupancy
  variance) as CLT.1's Corollary A: sup_x |P(D ≤ μ_b + xσ_b) − Φ(x)| ≤ 100·(ln b)^(3/4)·b^(−1/4) (7.159·10⁻⁵ at
  b = 2^100 + 1). CLT.1 had 180·(ln b)^(2/3)·b^(−1/6). With (1 − 1/e)b and c₀b in place of μ_b, σ_b: add 1.3/√b.
- It cites CLT.1's §2 and Lemmas 3, 8–12 (checked twice) and the Lean statement `Edge.E1` at two parameter sets (every
  hypothesis checked against the Lean statement). No local limit theorem and no rare-event conclusion.
- **Referee A** (`CHECK-A.md`, from the text; `Transfer.lean` compiled: it proves the one expansion step (5) ⇒ (6)) and
  **referee B** (`CHECK-B.md`, from the foundations; the proof's own terms total 85.3·u at b = 2^100 + 1, a 15 % margin):
  PROVED AS STATED.
- **Trust:** a written proof by an outside contributor, read twice independently here (one referee from the text, one
  from the foundations); the contributed scripts were not run; not formalised (the contributed `Transfer.lean` compiles
  and proves one step); no human has read it. Contributed by Lumen.

## C12.26 Conjecture 12: D ≤ (1 − 10^(−12,000))·b for every two-run root when b − 1 ≥ 10^72,000; so no nice two-run number there, the lowest threshold so far (in writing): a contributed written proof (Lumen, pull request 24), checked three times here (2026-12-15, checks to 05:11 UTC; `contrib/lumen/c12-bridge/`, `contrib-checks/pr24/`)

- **Theorem** (the referees' recordable statement): let m = b − 1 ≥ 10^72,000 (any factorisation), L = ⌈b/5⌉, and
  n = [a]^u[c]^v with u, v ≥ 1, u + v = L, 1 ≤ a ≤ m, 0 ≤ c ≤ m (a = c, c = 0, c = m, a = m and a run of length one all
  allowed). Then the digits of n² and n³ together take at most (1 − 10^(−12,000))·b distinct values; hence no nice number
  in these bases has a root with at most two runs.
- **Referee A** (`CHECK-A.md`, from the text) and **referee B** (`CHECK-B.md`, from the foundations): PROVED AS STATED, no
  gap; slips only. Both found the same binding inequality with their own exact ledgers: the additivity of lifts in §4,
  log₁₀ m > 70,844.6 (a margin of about 1,155 decades at the threshold); the stated threshold 10^72,000 is what is recorded.
- **Not checked:** the linear lemma imported from C12.19 was not re-derived by these two referees (it was checked three
  times there); the third reading (below) traced the imports.
- **Order of the thresholds for "no nice two-run number":** 10^72,000 (C12.26, written, checked three times) < 10^5,592,406 + 1 (C12.24, Lean, audited) < 10^8,000,000 (C12.19, written, checked three times; superseded in
  range by both). Conjecture 12's finite range is therefore the bases up to 10^72,000 in writing and up to 10^5,592,406 in
  Lean.
- **Trust:** a written proof by an outside contributor, read twice independently here (one referee from the text, one
  from the foundations), and a third time; the contributed scripts were not run; not formalised; no human has
  read it. Contributed by Lumen.
- **Third reading** (2026-12-15, `contrib-checks/pr24/CHECK-C.md`, 05:22 UTC): PROVED AS STATED; every lemma imported from
  `c12-density` traced and its hypotheses met at the new parameters; no step needs the old constants; the same binding
  inequality (least threshold m > 4·10^70,844). All three referees share one thing none re-derived: the ℓ^(101/100) linear
  lemma, which rests on the three reports of pull request 12. Label: checked three times.
- **Since** (2026-12-18): superseded in range by C12.53 (b − 1 ≥ 10¹⁴, written, contributed); the deficit statement here
  is not superseded.

## C5.7 Conjecture 5 in every base b ≥ 2, in writing: a contributed written proof (Lumen, pull request 20), checked three times here, relative to the cited statements of `PUSH24/V2`, each re-read at b = 2 and 3 (2026-12-15, checks to 05:12 UTC; `contrib/lumen/c5-small/`, `contrib-checks/pr20/`)

- **Theorem** (the referees' recordable statement): for every integer b ≥ 2 there is K_b (not evaluated) such that every
  k ≥ K_b with the pinned `KFeasible b k` has an n ≥ 1 with `KNice b k n`: the pinned `conj5` with b₀ = 2. For k ≥ K_b this
  is: kb ≢ 1 (mod 5), and k even if b ≡ 3 (mod 4). Both referees computed that this criterion and `KFeasible` coincide for
  b = 2…30, k ≤ 300, except at the five small pairs (b, k) = (2, 2), (2, 4), (2, 5), (4, 2), (5, 1) (criterion true, not
  feasible), all below K_b. What is new: the bases 2 to 19 (b ≥ 20: C5.5; Lean: b ≥ 216, C5.6).
- **The method** (from the reports): V2's denominator d ∈ {p, 2p} replaced by a long repunit d = (b^L − 1)/p, which removes
  every use of "b large" in V2; the rest of V2's construction is re-used.
- **Referee A** (`CHECK-A.md`, from the text) and **referee B** (`CHECK-B.md`, from the foundations): PROVED AS STATED,
  **relative to the statements of `PUSH24/V2/PROOF.md` it cites** (§1, Lemmas 3.1–3.5, Definition 6.1, Lemmas 6.2–6.6, 7.2),
  which both re-read with the new parameters, including at b = 2 and 3, and which rest on that text's three referee reports.
  The §6 table recomputed exactly for all 18 bases by both. No k-nice number can be computed, so nothing is testable end
  to end; the third reading (below) went through each cited lemma's proof at b = 2 and 3.
- **State of conjecture 5:** Lean, audited, for b ≥ 216 (C5.6); in writing for every b ≥ 2 (contributed: b ≥ 20 by C5.5,
  2 ≤ b ≤ 19 by C5.7, each checked twice). Open: an explicit k-nice number, any bound on K_b, Lean below 216.
- **Trust:** a written proof by an outside contributor, read twice independently here (one referee from the text, one
  from the foundations), and a third time; the contributed scripts were not run; not formalised; no human has
  read it. Contributed by Lumen.
- **Third reading** (2026-12-15, `contrib-checks/pr20/CHECK-C.md`, 05:24 UTC): PROVED AS STATED; each cited statement of
  `PUSH24/V2/PROOF.md` gone through line by line at b = 2 and 3 with the new parameters: all valid from b ≥ 2; no rescue
  argument needed. The theorem has content at b = 2 (feasible k: k ≢ 3 mod 5 with k ≥ 6, and k = 1) and b = 3 (even k with
  k ≢ 2 mod 5). The referee built a genuine binary root of 5.08 million bits: 33 square and 60 cube bulk gaps match the
  formulas digit for digit. It found one harmless slip in our `PUSH24/V2/PROOF.md` (Lemma 1.2), corrected there with a
  dated note. Label: checked three times, relative to the cited statements of the construction, each re-read at b = 2
  and 3.

## C6E.2 Conjecture 6, existence form, for every θ < 1 − 3/(5e) = 0.779272… in all sufficiently large bases (threshold not evaluated), and a partial result towards conjecture 3: a contributed written proof (Lumen, pull request 30), checked twice here (2026-12-15, checks 04:59–05:10 UTC; `contrib/lumen/middle-alphabet/`, `contrib-checks/pr30/`)

- **(ii) Conjecture 6, existence form** (the referees' recordable statement): for every θ < 1 − 3/(5e) = 0.7792723…, for all
  sufficiently large b with b mod 5 ≠ 1 (the threshold is not evaluated and is very large), at least exp(−1.455·b) of
  each residue class modulo b − 1 in I_b have D ≥ θb. No algorithm; it says nothing about the constructive form.
- **(i) Towards conjecture 3** (the referees' statement): for every sufficiently large b with b mod 5 ≠ 1 (B not
  effective) there is an L-label set M such that at least exp(−0.624·b) of each residue class in I_b have the entire cube
  middle in M, the 2s low digits pairwise distinct and outside M, every exterior digit outside M except at a fixed set
  of at most 4T + 5 positions (T = ⌈b/√ln b⌉), D_ext ≥ 0.5573·b and D ≥ 0.6838·b; the same on the sieve A_b when nonempty.
  **It gives neither clause of conjecture 3 in full:** exterior distinctness only for the 2s low letters (D_ext ≈ 0.557·b
  of 0.8·b), and "middle avoids the exterior" except at up to 4T + 5 = o(b) exterior positions.
- **Dependence:** it uses C6E.1's greedy lemma (G), not as stated but its proof (§§1–5) re-run with changed starting
  conditions (initial available set a fixed label set U of size ⌊ub⌋, 2/5 < u < 1; initial Fourier error ε₂; lower
  density (u − 2/5)/2; the comparison function started at D·b^(−1/3) + ε₂). Both referees of this pull request checked
  every point where the initial state enters G; the second referee of pull request 28 confirmed that G's §§2–5 use the
  initial state only through those conditions (it did not check this pull request's §1).
- **Referee A** (`CHECK-A.md`, from the text; Lean `Grid.lean` compiled) and **referee B** (`CHECK-B.md`, from the
  foundations; derived the optimum 1 − 3/(5e) and the exponents 0.623144, 1.454920 before reading §5): PROVED AS STATED,
  conditional on G in the form above (G itself: C6E.1, checked twice); constants recomputed to 40–60 digits.
- **Trust:** a written proof by an outside contributor, read twice independently here (one referee from the text, one
  from the foundations); the contributed scripts were not run; not formalised (the contributed Lean files compile and
  prove auxiliary lemmas only); no human has read it. Contributed by Lumen.

## C6E.1 Conjecture 6, existence form, for every θ < 1 − (3/5)e^(−3/5) = 0.6707130… in all sufficiently large bases (threshold not evaluated, very large), with a long distinct low prefix; and the greedy lemma (G): a contributed written proof (Lumen, pull request 28), checked twice here (2026-12-15, checks 05:00–05:05 UTC; `contrib/lumen/long-prefix/`, `contrib-checks/pr28/`)

- **(G)** (the referees' statement): for every α ∈ (0, 1/2) and s = s(b) with s/b → α, in every integer base b, the number
  of a < b^s (already inside a ≡ b − 1 mod b²) whose 2s low digits of a² and a³ (zero padded) are pairwise distinct is at
  least b^s·exp(b(∫₀^(2α) ln(1 − x) dx − o(1))): the independent model's exponential rate, from below; the o(1) is not
  evaluated.
- **Theorem:** for every θ < θ* = 1 − (3/5)e^(−3/5) = 0.6707130… and c > c* = 2/5 + (3/5)ln(3/5) = 0.0935046…, for all
  b ≥ B(θ, c) with b mod 5 ≠ 1, every residue class modulo b − 1 has at least an e^(−cb) fraction of its I_b-roots with
  D ≥ θb and the 2s lowest output digits distinct (s = L − 1 − ⌈b/√ln b⌉). **The threshold B is not evaluated and is very
  large** (s > 0 only once ln b > 25; referee B computes that even the leading-order bound exceeds the Lean constant
  0.6405 only for ln b ≳ 3568, and gives 0.41 at b = 2^100): an asymptotic improvement of the constant in the existence
  form of conjecture 6, in writing. The Lean result (θ = 0.6405 for every b ≥ 2^100, `Edge.theta_I`) is not superseded and
  remains the only one with an explicit range.
- It cites two of our estimates (`C10U`, Theorem A at d = 2 and Lemma 1.2) in their written forms (both referees
  checked the quotations).
- **Referee A** (`CHECK-A.md`; Lean `Prefix.lean`, `Lines.lean` compiled) and **referee B** (`CHECK-B.md`, from the
  foundations): PROVED AS STATED, both parts; slips presentational.
- **Trust:** a written proof by an outside contributor, read twice independently here (one referee from the text, one
  from the foundations); the contributed scripts were not run; not formalised (the contributed Lean files compile and
  prove auxiliary lemmas only); no human has read it. Contributed by Lumen.

## C12.25 Explicit constants for the bounded-runs theorem and a smaller run-growth bound: a contributed written proof (Lumen, pull request 22), checked twice here (2026-12-15, checks 05:00–05:07 UTC; `contrib/lumen/run-deficit/`, `contrib-checks/pr22/`)

- **Theorem** (the referees' statement): let k ≥ 1, K = k + 1, R = C(K+2, 3), Z = (10^(10K))^(10000^R). For every b ≥ Z + 1,
  every base-b root of length ⌈b/5⌉ whose digits are covered up to a fraction 1/Z by at most k constant intervals (the
  other digits arbitrary) has D ≤ (1 − 1/Z)·b. So C12.20 holds with ε = δ = 1/Z and B = Z + 1.
- **Corollary:** a nice number with at most k runs has b − 1 < Z, with log₁₀log₁₀ Z = 4·C(k+3, 3) + log₁₀(10(k+1)) ≤
  (9/4)(k+1)³ (asymptotic to (2/3)(k+1)³): 17.30, 41.48, 81.60 for k = 1, 2, 3 (C12.21 had 240, 810, 1,920). This
  replaces the constant 30 of C12.21 by 9/4. At k = 2 it is much weaker than the Lean two-run threshold 10^5,592,406 + 1.
- **Referee A** (`CHECK-A.md`; Lean compiled) and **referee B** (`CHECK-B.md`, from the foundations): PROVED AS STATED,
  no gap; slips only. They give slightly different bookkeeping coefficients for the §2 budget (A: 32 + 17R; B: 32 + 21R;
  the text 32 + 20R): unreconciled and harmless, all far below the budget H^(−9990).
- **Trust:** a written proof by an outside contributor, read twice independently here (one referee from the text, one
  from the foundations); the contributed scripts were not run; not formalised (the contributed Lean files compile and
  prove auxiliary lemmas only); no human has read it. Contributed by Lumen.

## C6W.5 Conjecture 6, constructive form: kernel-checked witnesses at k = 11, 14, 15 against the pinned definitions, in Lean and audited (2026-12-15, audit passed 05:04 UTC; ivory and eventeo; `F6W2/`)

- **Statements** (`F6W2/conj6w2/`): `F6W.witness_11`, `F6W.witness_14`, `F6W.witness_15 : ∃ n ∈ Niceness.I (2^k), 3 * 2^k ≤
  4 * Niceness.distinctLetters (2^k) n`. The roots are those of C6W.4, each a single hexadecimal literal; D = 1,580,
  12,486, 24,913. Concrete checks by `decide +kernel`, no `native_decide`; axioms `propext`, `Classical.choice`,
  `Quot.sound` only. The contributor Lumen's `Witness.lean` and `AtPin.lean` are imported verbatim, with credit.
- **Build:** compile 9 s, 21 s, 33 s with peak memory 6.6, 7.2, 8.3 GB, most of it the loaded Mathlib (the kernel check
  itself adds about 0, 0.6 and 1.7 GB).
- **Audit** (`F6W2/conj6w2/AUDIT.md`, passed): rebuilt on a separate checkout; the literals equal `C6T/witness_k<k>.txt`;
  membership and D reproduced by the auditor's own exact code; the contributed files byte-identical. **Not checked:**
  the kernel's own big-number arithmetic.
- **What it is not:** existence statements at three bases; not `conj6constructive`.
- **State:** the witness statement is in Lean for k ∈ {3, 5, 6, 7, 9, 10, 11, 13, 14, 15} (9, 10 contributed, checked here;
  the rest audited) and every k ≥ 36 with 4 ∤ k. **Not in Lean:** k = 17, 18, 19, 21, 22, 23, 25, 26 (witnesses verified
  by exact computation only; the kernel runs out of memory at that size) and k = 27, 29, 30, 31, 33, 34, 35 (written
  theorem only).
- **Trust:** Lean, audited once.

## C6W.4 Conjecture 6, constructive form: explicit witnesses at k = 11, 14, 15, the three exponents that had none; a root with at least 3b/4 distinct digits is now known at every b = 2ᵏ of the family (2026-12-15 03:11–04:51 UTC; ivory and eventeo; `C6T/`)

- **The witnesses** (`C6T/witness_k11.txt`, `witness_k14.txt`, `witness_k15.txt`, one hexadecimal line each): D = 1,580
  (need 1,536), 12,486 (need 12,288), 24,913 (need 24,576); D/b = 0.7715, 0.7621, 0.7603. Each root is in I_b by the
  literal pinned test (n < b^((b−2)/5+1); lengths 410, 3,277, 6,554 digits; len(n²) + len(n³) = b: 819 + 1,229,
  6,554 + 9,830, 13,107 + 19,661).
- **Verified twice by separate exact code:** the finder's own separate script `C6T/verify.py` (shares no code with the
  generator; `witness_k<k>.verify.txt`: WITNESS=YES), and the director's independent script (2026-12-15 04:51 UTC,
  Python integers): the same D and the same membership.
- **The design** (`C6T/NOTES.md` §2, "D1"): a rational frame n₀ = (a·bᵐ + r)/d with d² ≈ b, then n = n₀ + d²·H with
  H = Σ_(t<h) x_t·bᵗ chosen digit by digit from the bottom: by two exact identities, each digit x_t fixes exactly five
  digits (positions t and m + t of n², and t, m + t, 2m + t of n³) as affine functions of x_t mod b, as long as
  3h + 7 < m (h ≈ m/3). About b/3 positions are thus made pairwise distinct; the 0.4·b frame digits stay untouched;
  0.27·b volatile digits are re-drawn over completions of the last two digits of H. Every completion drawn at k = 11,
  14, 15 was a witness. The same code gives D = 396, 781, 6,252 at k = 9, 10, 13 (calibration). Frames:
  (447·b^409 + 1159)/35, (54493·b^3276 + 10768)/107, (5383·b^6553 − 17730)/137.
- **Not proved:** that the bottom-up step always finds five new digits (a union bound covers a used fraction below 1/5;
  the runs need up to 0.68, and it held at every step at k = 11, 13, 14, 15). D1 is a checked procedure with explicit,
  verified outputs, not a theorem for all k; its model limit is about 0.7537·b, a thin margin over 3/4.
- **Why these exponents resisted** (the notes' exact computation, `C6T/collide.py` → `collide.out`): for roots
  (αb^E + β)/p the cube strings are K + aX² mod p, and with 2ᵏ − 1 = 23·89, 3·43·127, 7·31·151 one string keeps at most
  0.830, 0.673, 0.611 of its length in distinct values (squaring is 2^ω-to-one mod p). Ceilings of the earlier families
  (notes §5): aligned parabolas (C6M type) 0.706·b at k = 14 and 0.671·b at k = 15, provably; at k = 11 best measured
  0.694·b; block reset (C6A) 0.37·b, 0.62·b, 0.57·b measured at k = 11, 14, 15; a rational frame alone about 0.70·b; frame
  plus single-monomial moves scored by D (the contribution's method and C6S) stalled at 1,521 of 1,536 at k = 11.
- **What follows, exactly:** with C6W.1–C6W.3, C6M.1 and C6A.1, a root with at least 3b/4 distinct digits is now known
  at every b = 2ᵏ with k ≥ 3 and 4 ∤ k: by explicit witnesses for every admissible k ≤ 26 (k = 3, 5 (`Checks.lean` of the conjectures repository; kernel-checked here, F6W), 6, 7 (`C6C/winners.out`; kernel-checked, F6W), 9, 10 (contributed, C6W.2), 11, 14, 15 (C6W.4), 13, 17, 19 (C6M.1; 13 kernel-checked, F6W), 18, 21, 22, 23, 25, 26 (contributed, C6W.1)), and by the written
  theorem C6A.1 for every k ≥ 27 (in Lean for k ≥ 36). The existence of the roots is complete.
- **What is still not done:** the pinned `conj6constructive` asks for ONE program with a polynomial cost bound, and a
  proof; no such program is written for the whole family (a Lean design for the family cut at k ≥ 36 is in progress,
  `F6R/`; the assessment C6R.1 finds no Lean route for the full statement at k = 17–27). The program statement stays
  open in that sense.
- **Trust:** computed witnesses, each checked twice by separate exact code; the design's identities proved in the notes,
  its greedy step not proved; not in Lean (kernel witnesses at k = 11, 14, 15 are in progress here).

## C12.24 Conjecture 12 for every base b ≥ 10^5,592,406 + 1, in Lean and audited (`F12C.conj12_ge`); supersedes C12.22's 10^(10⁹) + 1; `Niceness.conj12` itself is not proved (2026-12-15 02:50–04:38 UTC; ivory and eventeo; `F12C/`)

```lean
theorem conj12_ge (e : ℕ) (he : 5592406 ≤ e) : ∀ b n u v a c : ℕ, 10 ^ e + 1 ≤ b → 1 ≤ u → 1 ≤ v →
    a ≠ c → a ≠ 0 → a < b → c < b →
    Nat.digits b n = List.replicate v c ++ List.replicate u a → ¬ Niceness.Nice b n
```

and `conj12_large'` (its instance at 10^8,000,000 + 1) and `conj12_above'` (the pinned `Niceness.conj12` with the added
hypothesis 10^8,000,000 + 1 ≤ b).

- **The package:** `F12C/conj12c/` (library `F12C`), eight modules, 2,431 lines, integration head `58e83dc`; path
  dependencies `conj12b` (C12.22), `conj12p`, `weyl-top`; every module exit 0, no `sorry`; axioms `propext`,
  `Classical.choice`, `Quot.sound` only.
- **What it is, exactly:** NOT a formalisation of the contributed lower-threshold proof C12.19 (which uses a uniform
  ℓ^(101/100) estimate, stays a written proof checked three times, and remains the only source of the explicit deficit
  D ≤ (1 − 10^(−700,000))·b). It is the Lean proof of the contributed explicit bound (C12.22; mathematics by the
  contributor Lumen, pull requests 4 and 9) re-run with two changes designed here: a Frequency lemma `freq_lf` (run at
  A₁ = 48ΛA with a tightening step) and a binary obstruction with separate parameters (`BinP`,
  `binary_obstruction_p`); one scale Λ, with `Large b` meaning Λ(b − 1) ≥ 2²⁴; the ledger's largest requirement is
  Λ^440,287 ≤ m. **There is no written proof at this threshold: the Lean theorem is the statement.**
- **How it was made:** design 02:50–03:41 UTC (`F12C/BLUEPRINT-F12C.md`, with notes and `ledger_check.py`); a referee on
  paper 03:50–04:01 (`F12C/REFEREE.md`: all 39 statements sound, the threshold confirmed, 2.39 million exact ledger
  checks); four proving legs 03:50–04:06 (no statement or constant changed); merge and full build 04:07–04:20; audit
  04:21–04:38.
- **The audit** (`F12C/conj12c/AUDIT.md`, passed; evidence `audit/`): rebuilt on a separate checkout (mirror = integration
  head byte for byte); `conj12_ge` is `F12B.conj12_large` token for token with `∀ e, 5592406 ≤ e` and `10 ^ e` in place of
  `10 ^ 10 ^ 9`; it implies `F12B.conj12_large` (compiled); it is `Niceness.conj12` with one added hypothesis, so
  **`Niceness.conj12` is NOT proved**; compiled reduction: conjecture 12 for 2 ≤ b ≤ 10^5,592,406 implies it
  (`audit_conj12_reduction`); hypotheses satisfiable (an instance in Lean), the case split exhaustive, `BinP` not
  contradictory apart from the conclusion; the big numeral is never evaluated. **Not checked:** the proof bodies were not
  read line by line (the kernel checks them).
- **The auditor's observation (not a claim of the package):** `Large b` is exactly b − 1 ≥ 2^(2²⁴ − 1), about
  10^5,050,445; the stated bound 5,592,406 comes from the crude estimate Λ ≥ 3e in `large_of_pow`. The auditor compiled
  its own lemma `audit_core_exact` (no nice two-run root for b ≥ 2^(2²⁴ − 1) + 1) in `F12C/conj12c/audit/Audit.lean`; that
  file is its only support. The public claim stays 10^5,592,406 + 1.
- **State of conjecture 12:** in Lean, audited, for every b ≥ 10^5,592,406 + 1 (C12.24); in writing, with an explicit
  deficit, for b − 1 ≥ 10^8,000,000 (C12.19); the families and computations below as before; open in between.
- **Trust:** Lean, audited once. No human has read it.
- **Since** (2026-12-18): superseded in range by C12.53 (b − 1 ≥ 10¹⁴, in writing); this stays the lowest threshold in
  Lean.

## C12.23 Conjecture 12 for b − 1 = d·P with every cofactor d ≥ 11 and P a prime ≥ P₀(d): Theorem U, written and checked twice; d = 2, 5, 6, 10 settled outright (Proposition V); d = 4, 7, 8 open (2026-12-15 02:50–04:20 UTC; ivory and eventeo; `PUSH24/XII14/`)

- **Theorem U** (the referees' recordable statement): let d ≥ 11 be an integer and P a prime with
  P ≥ P₀(d) = 6216·d·min(d, 168,723)^(7/4), m = dP, b = m + 1. Then every digit 1 ≤ x ≤ m − 1 has J(x), K(x) < m/10,
  so base b has no nice two-run number. **Corollary U′:** conjecture 12 holds in every base whose b − 1 has a prime factor
  P ≥ 10.3·(b − 1)^(11/15) with cofactor (b − 1)/P ≥ 11. The smallest base in range is m = 11·P with P the first prime
  ≥ P₀(11) ≈ 4.543·10⁶, m ≈ 4.9973·10⁷.
- **Proposition V:** if 5 | m or m ≡ 2 (mod 4), base m + 1 has no nice number at all (digit count modulo 5; parity); so
  the cofactors d = 2, 5, 6, 10 are settled for every odd prime P.
- **Open:** d = 4, 7, 8 (the wall sits at m/d > m/10); the reductions proved for them (Corollaries 4, 7, 8) and the open
  statements (O4), (O7), (O8) are in `PROOF.md` §6. For d = 1 and d = 3 the earlier lines hold from their own thresholds
  and their finite ranges wait on the exact runs in progress. Small P below P₀(d) is open for every d.
- **New ingredients:** Lemma W (a reflection wall: the vertices of a slow digit's parabola recur with period P, so every
  end is ≤ P + O(qd)) and Proposition E (end bound for every cofactor d ≥ 4). Cited: [C12], and Theorem C of
  `PUSH24/XII5` at α = 1/10 (checked twice), with the new step e₀·r | d.
- **Referee A** (`CHECK-A.md`, reading from the proof; the referee's returned text, recorded by the director) and
  **referee B** (`CHECK-B.md`, reading from the foundations; the same): PROVED AS STATED, no gap; neither saw the other's
  work. Both re-derived Lemma W and the constant chase to P₀; both tested exact ends on real bases inside the range
  (the classes of Theorem C, the multiples of P and samples, not all digits; B: m = 49,972,901, 69,253,572, 203,686,064,
  largest ends 0.0495m, 0.0625m, 0.0625m); B tested Lemma W on 21 bases and 144 constructed wall points with 0 failures
  (control runs with the hypothesis broken do fail). One slip (B): §0's summary omitted the open finite ranges of d = 1,
  3; corrected in `PROOF.md` with a dated note. Scripts in `checkA/`, `checkB/`.
- **Trust:** a written proof made here, read twice independently (two referees, one from the proof, one from the
  foundations, neither saw the other's work), no error; not formalised; no human has read it; conditional on [C12] and
  on Theorem C of XII-5, **whose case r > 1 has never been tested numerically by anyone** (it is vacuous in all data).
- **Addendum** (2026-12-15, C12.28–C12.30 and, updated 10:31 UTC, C12.32, C12.33; contributed by Lumen, each checked twice): d = 4, 7, 8 are no longer open
  above explicit thresholds. With them, for b − 1 = d·P with P prime, conjecture 12 now holds for every cofactor d ≥ 1 once P is at least an explicit
  threshold: d = 1: P ≥ 6,880,923 (Theorem P; in Lean from b ≥ 2²⁴); d = 2, 5, 6, 10: no nice number at all;
  d = 3: P ≥ 3,700,000; d = 4: P ≥ 4,000,000 (contributed); d = 7: 7P ≥ 16,000,000, i.e. P ≥ 2,285,741 (contributed); d = 8: P ≥ 2,000,000 (contributed); d = 9: P ≥ 10⁶; d ≥ 11: P ≥ 6216·d·min(d, 168,723)^(7/4) (Theorem U). All in
  writing except d = 1; the ranges of P below each threshold are open except where the exact runs reach. Once the exact run to 16,000,000 is complete and merged, it covers the primes below these three thresholds (P ≤ 3,999,999 for d = 4, P ≤ 2,285,714 for d = 7, P ≤ 1,999,999 for d = 8), so d = 4, 7 and 8 would then be closed for every prime; until then 250,000 ≤ P < 4,000,000 (d = 4), 142,857 < P < 2,285,715 (d = 7) and 125,000 ≤ P < 2,000,000 (d = 8) are open.
- **Since** (2026-12-20 03:39 UTC): Proposition V is proved in Lean (`F12S.propV_holds`, F12S.3, audited).

## C5.6 Conjecture 5 in Lean with the explicit threshold 216 (was 4096): `F5B.conj5_holds : Niceness.conj5`, audited (2026-12-15, audit passed 03:37 UTC; ivory and eventeo; `F5B/conj5b/`)

- **Statements** (`F5B/conj5b/NOTES.md`): `F5B.theoremA : ∀ b, 216 ≤ b → ∃ K, ∀ k, K ≤ k → KFeasible b k → ∃ n, KNice b k n`;
  `F5B.theoremC` (the explicit K: `216 ≤ b → Conj5.KK b ≤ k → KFeasible b k → ∃ n, KNice b k n`);
  `F5B.conj5_holds : Niceness.conj5` (with b₀ = 216). Axioms `propext`, `Classical.choice`, `Quot.sound` only.
- **The package:** `F5B/conj5b/`, about 590 lines, beside the audited `F5/conj5/`, which is untouched (a path
  dependency, byte-identical to the audited mirror). Two lemmas sharpened (`ic_of_216`, `class_big216`); helper
  lemmas restated with ratio 2 instead of 3; `theoremC` is the audited proof with three tokens changed.
- **Audit** (`F5B/conj5b/AUDIT.md`, passed): rebuilt on a separate checkout; the pinned statement files and the path
  dependencies hash-identical to the references and the audited mirrors; the statements token-identical to the
  audited ones except the constant (and the new statement implies the old, compiled); not vacuous (`KFeasible 216 k`
  for every k ≢ 1 mod 5); the margins recomputed exactly (tightest 0.50266 ≥ 0.5). 216 is the limit of this proof as
  written (two steps are equalities at 216). **Observation only, not claimed:** the auditor notes that the chain would
  close from about 206 with constants chosen per base. **Not checked by the auditor:** `KK 216` not computed; `conj5f`
  and `knice` not re-audited (their sources are byte-identical to the audited mirrors).
- **State of conjecture 5:** Lean, audited, for every b ≥ 216 (C5.6; C5.4 had 4096); in writing for every b ≥ 20 (C5.5,
  contributed, checked twice); open below 20 (claimed, issue 19). No explicit k-nice number.
- **Trust:** Lean, audited once.

## C5.5 Conjecture 5 for every base b ≥ 20 in writing: a contributed change of the target state marginals of `PUSH24/V2` removes the interior condition; checked twice here (2026-12-15, checks 03:10–03:29 UTC; `contrib/lumen/c5-interior/`, `contrib-checks/pr18/`)

- **Theorem** (the referees' recordable statement): for every integer b ≥ 20 there is K(b) such that every k ≥ K(b)
  with `KFeasible b k` has an n ≥ 1 with N(n) = k·**1** (`KNice b k n`). It is `PUSH24/V2`'s Theorem A with 216
  replaced by 20: the same `KNice`, the same `KFeasible`, every feasible k ≥ K(b); K(b) not evaluated (it differs from
  V2's). So the 19 bases in [21, 70] where V2's interior condition IC(b) fails are covered; the bases below 20 stay open
  (claimed, issue 19).
- **What changed:** only the p − 1 nonzero coordinates of the target state marginals (V2's Definition 5.2); Q, Ā, X, ε, w,
  the offsets, the box and the rest of V2's construction are V2's own. The new marginals satisfy every property V2's
  argument asks of its marginals at every b ≥ 20 by a uniform hand argument (no finite check needed).
- **Referee A** (`CHECK-A.md`, from the contribution): PROVED AS STATED (relative to V2); the complete table of V2's uses of
  Definition 5.2 checked section by section; every size condition of V2 other than IC, with the smallest base at which it
  holds (exact, `contrib-checks/pr18/A/thresholds.py`): b ≥ 216 is used nowhere in V2 except Proposition IC, and 20 is binding (Lemma 8.1's
  written line and the contribution's (p − 1)Q ≥ 3/2); exact rationals at every b ∈ [20, 215] (and light mode above):
  every claim holds, smallest (p − 1)·entry ≈ 0.5554 at b = 22. `Interior.lean` compiled (by the first agent in the role;
  exit 0, standard axioms): it proves the interior inequalities only. **Referee B** (`CHECK-B.md`, from V2): PROVED AS
  STATED (relative to V2's written proof); the complete list of what V2 needs from the marginals (P1–P7) and of every
  "b large" step of V2 with its smallest valid base (`contrib-checks/pr18/B/v2facts.py`); exact checks at every b ∈ [20, 215], no failure.
  Neither found a gap; neither ran a contributed script.
- **The two lists of smallest bases differ on two lemmas**, both far below 20 either way, so harmless: Lemmas 2.7, 2.9:
  A records the stated hypothesis b ≥ 7 (digit b − 6 ≥ 1); B the smallest base at which the conclusion holds, b ≥ 6.
  Lemma 5.1: A gives p ≥ 8 for (a) and every p ≥ 2 for (b), reading (b) as the inequalities used (1 − 3z ≥ ε₀,
  z < 2t₁, the separation); B gives (a) from p ≥ 8 and, for (b), p ≥ 16 for the written intermediate step "3z ≤ 0.82"
  (the separation for every p). The difference is between a stated or written step and its conclusion, not a
  disagreement about the mathematics.
- **Each referee role was restarted once:** the reports are by the second agents, who could use their predecessors'
  partial notes in the same role (each re-verified what it kept).
- **Trust:** a written proof by an outside contributor that modifies one choice (the target state marginals) of the
  written construction `PUSH24/V2/PROOF.md` and depends on the rest of it (V2: three AI referee reports, not
  formalised); read twice independently here (one referee from the contribution, one from V2: the complete list of
  what V2 needs from the marginals, and the smallest base at which each "b large" step of V2 holds; the only use of 216
  was the interior condition); exact rationals at every base 20–215; `Interior.lean` compiles and proves the interior
  inequalities only; the contributed scripts were not run; not formalised (Lean: b ≥ 4096, audited, C5.4; a Lean
  package from 216, `F5B/`, compiles, audit in progress); no human has read it. Contributed by Lumen.
- **Extended** (2026-12-15): C5.7 (contributed, checked twice) covers the bases 2 to 19 in writing.

## C6W.3 Conjecture 6, constructive form: kernel-checked witnesses at k = 3, 5, 6, 7, 13 against the pinned definitions, in Lean and audited (2026-12-15, audit passed 03:02 UTC; ivory and eventeo; `F6W/`)

- **Statements** (`F6W/conj6w/`, one per base): `F6W.witness_k : ∃ n ∈ Niceness.I (2^k), 3 * 2^k ≤ 4 *
  Niceness.distinctLetters (2^k) n` for k = 3, 5, 6, 7, 13; D = 6, 26, 49, 97, 6,152. Concrete checks by
  `decide +kernel`, no `native_decide`; axioms `propext`, `Classical.choice`, `Quot.sound` only. The contributor
  Lumen's `Witness.lean` and `AtPin.lean` (C6W.2) are imported verbatim, with credit.
- **Audit** (`F6W/conj6w/AUDIT.md`, passed 03:02 UTC): rebuilt on a separate checkout, every exit 0, no `sorry`; the
  pinned statement files and the contributed files hash-identical to the references; each root, its membership in I_b
  and its D reproduced by the auditor's own exact code.
- **What it is not:** five existence statements at five bases; not `conj6constructive` (no program, no cost bound).
- **State:** with C6W.2 (k = 9, 10) and C6A.2 (every k ≥ 36 with 4 ∤ k), the witness statement is in Lean for
  k ∈ {3, 5, 6, 7, 9, 10, 13} and every k ≥ 36 with 4 ∤ k.
- **Trust:** Lean, audited once.

## C12.22 Conjecture 12 for every base b ≥ 10^(10⁹) + 1, in Lean and audited: `F12B.conj12_large` (formalises the contributed explicit bound C12.17); `Niceness.conj12` itself is not proved (2026-12-14 21:43 – 2026-12-15 01:26 UTC; ivory and eventeo; `F12B/`)

```lean
theorem conj12_large : ∀ b n u v a c : ℕ, 10 ^ (10 ^ 9) + 1 ≤ b → 1 ≤ u → 1 ≤ v →
    a ≠ c → a ≠ 0 → a < b → c < b →
    Nat.digits b n = List.replicate v c ++ List.replicate u a → ¬ Niceness.Nice b n
```

and `conj12_above`, the pinned `Niceness.conj12` verbatim plus the one hypothesis `10 ^ (10 ^ 9) + 1 ≤ b`.

- **The package:** `F12B/conj12b/` (library `F12B`), 19 modules, 6,630 lines, integration head `83a5840`; every module
  exit 0, no `sorry`; axioms `propext`, `Classical.choice`, `Quot.sound` only. Lean v4.36.0, Mathlib v4.36.0, the
  conjectures repository pinned at `7eb2feab`, and the finished packages `LEANC/weyl-top` and `F12/conj12p` by path.
- **What it is:** a Lean proof of the contributed explicit bound C12.17. The mathematics is the contributor Lumen's
  (pull request 4, revised in pull request 9, read with the three referee reports of `contrib-checks/pr4/`); the
  contributor's `Chain.lean` and `Lift.lean` are in the package verbatim (one added credit line each). The Lean design
  (`F12B/BLUEPRINT-F12B.md`, constants re-derived, every statement compiled and tested on exact data first) was
  refereed (`F12B/REFEREE.md`, 23:39 UTC: all 47 statements in scope sound as stated, no statement wrong; two proof-route
  corrections). Proofs made here in twelve legs, 2026-12-14 23:17 to 2026-12-15 01:00 UTC; no statement of the design
  changed, no hypothesis added. Only `set_option maxHeartbeats` in two places (an elaboration limit).
- **The audit** (`F12B/conj12b/AUDIT.md`, 2026-12-15 01:03–01:26 UTC, evidence `audit/`): passed. Rebuilt on a separate
  checkout from the mirror (= integration head byte for byte), every exit 0; pinned statement files hash-identical
  to the reference copies; path dependencies byte-identical to the audited `LEANC/weyl-top/` and `F12/conj12p/`;
  keyword scan with only harmless hits; 1,030 constants, none outside `F12B` and `Lumen`. Statement audit against
  `Niceness.conj12` clause by clause: **`Niceness.conj12` is NOT proved**; the package proves it for b ≥ 10^(10⁹) + 1,
  and the auditor's `audit_conj12_reduction` (in `F12B/conj12b/audit/Audit.lean`, compiled, standard axioms) reduces conjecture 12
  to the bases 2 ≤ b ≤ 10^(10⁹). `core` also covers a = c, so the full written theorem holds in Lean
  (`audit_written_theorem`). Not vacuous: an instance of the hypotheses at b = 10^(10⁹) + 1 (`audit_instance`); 69 in
  base 10 is consistent (below the threshold). The numeral `10 ^ (10 ^ 9)` is never evaluated. **Not checked:** the
  proof bodies were not read by the auditor (the kernel checks them); `BinData`'s fields compatible on paper only.
- **What it is not:** it does not cover the lower threshold of C12.19 (b − 1 ≥ 10^8,000,000), which stays a written
  proof checked three times (open item `OPEN.md` 2(j)).
- **Trust:** Lean, audited once. No human has read it.
- **Superseded in range** (2026-12-15): C12.24 proves the same statement in Lean from 10^5,592,406 + 1.

## C12.21 Run growth: a nice number with k maximal constant runs has b − 1 < 10^(10^(30(k+1)³)): a contributed written proof (Lumen, pull request 16), checked twice here (2026-12-14, checks 23:20–23:33 UTC; `contrib/lumen/run-growth/`, `contrib-checks/pr16/`)

- **Theorem** (the referees' recordable statement): let b ≥ 2 and n nice in base b (the digits of n² and n³ together
  use each of 0, …, b − 1 exactly once). If the base-b word of n has k ≥ 1 maximal constant runs, then
  b − 1 < 10^(10^(30(k+1)³)). No hypothesis on the factorisation of b − 1. k = 1 (a repdigit): 10^(10^240); k = 2:
  10^(10^810), weaker than C12.19 (and than C12.17).
- **Referee A** (`CHECK-A.md`, 23:20–23:30 UTC): PROVED, WITH THE GAPS FILLED (three one-line omissions, filled in the
  report); no error; 42 explicit inequalities close with wide margins; the digit model and the anchor hold exactly on
  about 75,000 positions in 2,700 multi-run words; `Growth.lean` compiled (three local lemmas: `gap`, `isolate`,
  `projection`; standard axioms). **Referee B** (`CHECK-B.md`, 23:21–23:33 UTC): PROVED, WITH THE GAPS FILLED (four
  one-line justifications); every step of §§2–6 re-derived; exact tests with 0 failures. Six distinct gaps between the
  two reports, none changing a constant; slips only otherwise.
- **Independence:** uses no statement of C12.19 or C12.20 (verified by both); it re-proves what it takes from the
  revised text of C12.17.
- **Slack:** both referees find the constant 30 has room: about 20(k+1)³ suffices (the proof needs
  ⌊log₁₀log₁₀(b − 1)⌋ ≥ about 20K³ + 4 + log₁₀(4z), K = k + 1). The stated constant is what is recorded.
- **Not checked:** the analytic estimates that cannot be computed (checked by hand, the same steps as in pr4);
  `Chain.lean` not recompiled here. Not formalised as a whole.
- **Trust:** a written proof by an outside contributor, read twice independently here; the contributed scripts were not
  run; not formalised (the Lean files prove auxiliary lemmas only); no human has read it. Contributed by Lumen.
- **Third reading** (2026-12-15, `contrib-checks/pr16/CHECK-C.md`): proved, with the gaps filled (one new one-line gap:
  c ≥ Â(0) needs A and B disjoint); its own count of entries is about K³/2 against 5K³ + 1 scale intervals; the constant
  could fall to about 11K³ at k = 1 (K = k + 1) and tends to 2K³. Label: checked three times.

- **Superseded by C12.25** (2026-12-15): the constant 30 replaced by 9/4 (contributed, checked twice).

## C12.20 Bounded runs: roots of length ⌈b/5⌉ mostly covered by k runs have a positive deficit; a nice number has more than k runs in every large base: a contributed written proof (Lumen, pull request 14), qualitative, checked twice here (2026-12-14, checks 23:20–23:28 UTC; `contrib/lumen/bounded-runs/`, `contrib-checks/pr14/`)

- **A statement beyond conjecture 12** (the contributor asked for its own line).
- **Theorem** (the referees' recordable statement): for each k ≥ 1 there are ε, δ > 0 and B (not computed, not
  effective) such that for every base b ≥ B and every n with exactly ⌈b/5⌉ base-b digits whose k longest maximal
  constant runs cover at least (1 − ε) of its digits (the other digits arbitrary, prefix and suffix included), the
  square and cube of n together use at most (1 − δ)·b digit values. **Consequence:** for b ≥ B_k a nice number has
  more than k runs, and at least ε_k·L of its digits lie outside its k longest runs (vacuous for b ≡ 1 mod 5, where
  no root is nice).
- **Referee A** (`CHECK-A.md`, from 23:20 UTC) and **referee B** (`CHECK-B.md`, 23:21–23:28 UTC): PROVED AS STATED,
  at the level of rigour of C12.18 (a qualitative, non-effective outline); the new steps (arbitrary prefix and many
  junctions, three block types, the background marginal, the endgame with a background) re-derived; no gap needing a
  new argument; minor slips. Exact tests (A: 44,054 model positions, every disagreement at zero phase with digit 0 or
  m; B: 53,710 gap positions of 200 random k-run words, and the top-gap identity on 300 gaps). Lean:
  `Continuity.lean`, `Projection.lean` compile (A; standard axioms), auxiliary lemmas only.
- **Not checked:** the empirical-limit and Weyl/Stone–Weierstrass passages beyond finite diagnostics (inherited from
  C12.18, already accepted). No constants.
- **Trust:** a written proof by an outside contributor, read twice independently here; the contributed scripts were not
  run; not formalised (the Lean files prove auxiliary lemmas only); no human has read it. Contributed by Lumen.
- **Third reading** (2026-12-15, `contrib-checks/pr14/CHECK-C.md`): proved as stated; the quantifier order sound; every
  convergence mode justified; three presentational slips. Label: checked three times.

- **Made explicit in C12.25** (2026-12-15): ε = δ = 1/Z, B = Z + 1 (contributed, checked twice).

## C12.19 Conjecture 12: an explicit deficit D ≤ (1 − 10^(−700,000))·b for every two-run root when b − 1 ≥ 10^8,000,000; so no nice two-run number there (a lower threshold than C12.17): a contributed written proof (Lumen, pull request 12), checked three times here (2026-12-14, checks 23:20–23:35 UTC; `contrib/lumen/c12-density/`, `contrib-checks/pr12/`)

- **Theorem** (the referees' recordable statement): let m = b − 1 ≥ 10^8,000,000 (any factorisation), L = ⌈b/5⌉,
  1 ≤ a ≤ m, 0 ≤ c ≤ m (a = c and c = 0 allowed), u, v ≥ 1, u + v = L. Then D([a]^u[c]^v) ≤ (1 − 10^(−700,000))·b.
  **Corollary** (confirmed by both referees): no nice number whose root has at most two runs in any base with
  b − 1 ≥ 10^8,000,000 (niceness forces the root length ⌈b/5⌉ and D = b). This lowers the threshold of C12.17 from
  10^(10⁹) to 10^8,000,000.
- **Referee A** (`CHECK-A.md`, 23:20–23:33 UTC) and **referee B** (`CHECK-B.md`, 23:20–23:35 UTC): PROVED AS STATED,
  no gap; slips only (four for A), none changing a constant or the threshold. B: an exact exponent ledger of 82 checks.
  Both note that the conditions of the text close from about 10^7,692,000 (binding: H^300 ≤ m with H = T^2564); the
  stated threshold is what is recorded.
- **Lean:** `Density.lean`, `Chain.lean`, `Lift.lean` compile (A; 13 theorems on standard axioms); auxiliary lemmas
  only, no Lean statement of the theorem.
- **Not checked:** the large-m regime numerically (out of reach; the written argument was checked line by line).
- **Trust:** a written proof by an outside contributor, read three times independently here; the contributed scripts were not
  run; not formalised (the Lean files prove auxiliary lemmas only); no human has read it. Contributed by Lumen.
- **Third reading** (2026-12-15, `contrib-checks/pr12/CHECK-C.md`): proved as stated, no gap; two slips that touch no
  constant. Ledger finding: the binding inequality actually used is A^12 ≤ m with A = H^24.2, so the proof needs
  m ≥ 10^7,445,856 (not the declared H^300 = 10^7,692,000), and a direct bound on the §3 discards would give about
  10^6,205,000. The stated threshold 10^8,000,000 is what is recorded. Label: checked three times.

- **Superseded in range** (2026-12-15): by C12.24 (Lean, from 10^5,592,406 + 1) and C12.26 (written, from 10^72,000, with the
  larger deficit 10^(−12,000)·b).

## F12B.0 Conjecture 12 for every base b ≥ 10^(10⁹) + 1 in Lean: design and skeleton (state entry of 2026-12-14 23:17 UTC; superseded)

- The design, skeleton and legs recorded here as work in progress were finished and audited: see **C12.22**.

## C6R.1 Conjecture 6, constructive form as pinned (`conj6constructive`): an assessment of how far a Lean proof is (an assessment, not a result) (2026-12-14 22:57–23:20 UTC; ivory and eventeo; `F6R/`)

- **The pinned statement** (`Machine.lean`, `Statements.lean` at `7eb2feab`): one fixed program in the repository's
  logarithmic-cost RAM model and naturals C, k such that for **every** b = 2ᵏ', k' ≥ 3, 4 ∤ k', the program halts on
  [b] within cost C·b^k with cell 0 in I_b and 4·distinctLetters ≥ 3b.
- **Verdict** (`F6R/ASSESSMENT.md`): not provable in Lean at present. Mathematically, k = 11, 14, 15 have no known
  root; if one of them has none, the pinned statement is **false**. Even with the three roots, the band k = 17–27
  has only computed evidence (10⁵–10⁸ digits), which the kernel cannot check, and no structural proof (C6A starts at
  k = 27, where the proof is an exact union of about 10⁸ values; C6M is analytic only from k = 57).
- **By exponent** (the assessment's table, condensed): k = 3, 5: witnesses in the conjectures repository by
  `native_decide`; a kernel proof is trivial. 6, 7, 13: computed roots; kernel feasible (13 in about 5 s at the
  measured size). 9, 10: kernel proofs contributed (PR 11; confirmed here, C6W.2). 11, 14, 15: no root; kernel
  feasible once one exists. 17, 18, 19, 21, 22, 23, 25, 26, 27: computed roots, no feasible Lean route. 29–34:
  structural, the full 5/6 packing, about 5 legs. 35: one closed evaluation with the F6A lemmas. ≥ 36: proved in Lean
  for the explicit root (C6A.2), without a program.
- **Measured kernel limit** (eventeo, one process, 12 GB): a digit count of the required size checks in 2, 5, 8, 16 s
  at k = 11, 13, 14, 15; at k = 17 it runs out of memory (12 GB) after 17 s.
- **The restricted statement** `F6R.conj6constructive_from36` (the pinned statement verbatim over {2ᵏ : k ≥ 36, 4 ∤ k},
  `F6R/lean/Restricted.lean`) compiles with `sorry` against the pinned definitions; a proved bridge lemma
  (`runsWithin_of_spec`) reduces it to one program fact (a run of a fixed program on [2ᵏ] that outputs `F6A.root k`
  within a polynomial cost) plus a real inequality. Estimate: about 6 legs (5–9) for the program and its proof
  (framework, routines, parameters, Horner loop, assembly). **Not started.**
- **Trust:** an assessment with measured kernel limits; nothing proved beyond the two small lemmas in
  `Restricted.lean`.
- **Since** (2026-12-15): the restricted statement is proved in Lean and audited (C6R.2); the sentence on the three
  missing roots k = 11, 14, 15 is overtaken by C6W.4 (roots known). The rest stands.

## C6W.2 Conjecture 6, constructive form: two more contributed witnesses (k = 9, 10), verified here; best known lower bounds at k = 11, 14, 15 (2026-12-14, verified 22:55 UTC; `contrib/lumen/c6-perturb/`)

- **The witnesses** (contributed by Lumen, pull request 11, issue 7; the notes in `contrib/lumen/c6-perturb/`), b = 2ᵏ:
  - k = 9, b = 512: n = 6·(b^103 − 1)/511 − 182 + 511²·(4b^59 − b^57 − 468), and a second root with the correction
    10b^58 + 2b² − 468 in place of 4b^59 − b^57 − 468;
  - k = 10, b = 1024: n = (1236·b^204 − 13378)/23 + 23²·(973b^120 + 9b^175 − 5b^110 − 6b^119 − b^121 − 5b^108 − 5b^176).
    It starts from the row `C6C/variant-1214/out/k10_F.json` of the stand-in run C6C.3, with a sparse correction (the
    contributor says so).
- **Verified here** by the director directly from the formulas with separate exact integer code (22:55 UTC): both
  k = 9 roots have 0 < n < b^103, lengths 205 + 307 = 512 and D = 388 ≥ 384; the k = 10 root has 0 < n < b^205,
  lengths 410 + 614 = 1024 and D = 769 ≥ 768. No contributed code was run for this.
- **Lean** (checked here 23:03–23:08 UTC, `contrib-checks/pr11/CHECK.md`): `Witness.lean` and `AtPin.lean` read in
  full and compiled on eventeo against the full pinned package `7eb2feab…`, exit 0, axioms `propext`,
  `Classical.choice`, `Quot.sound` only (no `native_decide`; `decide +kernel`); two corollaries added here compile:
  `∃ n ∈ Niceness.I (2^k), 3 * 2^k ≤ 4 * Niceness.distinctLetters (2^k) n` for k = 9 and k = 10. The reviewer's own
  counts: k = 11: 1,500 of 1,536; k = 14: 11,260 of 12,288; k = 15: 22,208 of 24,576 (all three below 3b/4).
- **Lower bounds, below target** (reported by the contribution; recomputed here, same values): k = 11: D = 1,500
  of 1,536 (0.7324·b); k = 14: 11,260 of 12,288 (0.6873·b); k = 15: 22,208 of 24,576 (0.6777·b). They are lower bounds
  on the best D, not evidence that 3b/4 is out of reach.
- **State:** the constructive form is proved for every k ≥ 27 with 4 ∤ k (in Lean for k ≥ 36) and for k = 13, 17, 19;
  witnesses at k = 3, 5, 6, 7 and (contributed) 9, 10, 18, 21, 22, 23, 25, 26; **not settled: k = 11, 14, 15.**
- **Trust:** contributed witnesses, verified here by exact computation and, for k = 9, 10, proved in Lean against the
  pinned definitions (checked here). Nothing about a uniform algorithm or running time. Contributed by Lumen.
- **Re-verification** (2026-12-15, `REVERIFY/2026-12-15-conj6-witnesses.md`): both k = 9 roots, the k = 10 root and the three lower-bound roots (k = 11,
  14, 15) rebuilt from the published formulas by separate code; every D and length reproduced, by two code paths.

## C6A.2 Conjecture 6, constructive form, for every k ≥ 36 with 4 ∤ k: proved in Lean and audited (`conj6_constructive`, `conj6_family`); weaker in range than C6A.1, no running-time statement, does not imply `conj6constructive` (2026-12-14 18:47–21:35 UTC; ivory and eventeo; `F6A/`)

The two theorems, verbatim from `F6A/conj6a/F6A/Main.lean`:

```lean
theorem conj6_constructive : ∀ k : ℕ, 36 ≤ k → ¬ 4 ∣ k →
    root k ∈ Niceness.I (2 ^ k) ∧ 3 * 2 ^ k ≤ 4 * Niceness.distinctLetters (2 ^ k) (root k)
theorem conj6_family : ∃ θ : ℝ, 1 - Real.exp (-1) < θ ∧ ∃ B : ℕ, ∀ b : ℕ, B ≤ b →
    b ∈ Niceness.powTwoFamily → ∃ n ∈ Niceness.I b, θ * b ≤ Niceness.distinctLetters b n
```

- **What they are** (in the audit's words, `F6A/conj6a/AUDIT.md` Part 2): `conj6_family` is the conjectures
  repository's `conj6` verbatim with exactly one clause changed, `Admissible b` → `b ∈ powTwoFamily`; θ = 3/4 and
  B = 2³⁶ are the witnesses inside the proof. The family is inside the admissible bases (the audit proved
  `powTwoFamily ⊆ Admissible` in Lean, `audit_fam_adm`), so `conj6 ⇒ conj6_family`: **weaker than `conj6`**, and
  nothing about admissible b that are not powers of two. `conj6_constructive`'s conclusion is literally the
  post-condition of `conj6constructive` (output in I_b and 3b ≤ 4·D) for the explicit `root k`, for every b = 2ᵏ of
  the family with k ≥ 36; **it gives no program in the repository's RAM model, no cost bound, and nothing for
  k < 36: it does not imply `conj6constructive`.**
- **The root.** `F6A.root` is a closed, computable definition of the package (ℕ/ℤ arithmetic, `if` on residues of k;
  its only search is the bounded `Nat.findGreatest` for c* over at most 2ᵏ steps). The audit evaluated it
  independently (Lean `#eval` at k = 5, 6, 7, and modulo 10⁹ + 7 at k = 14, 15, 18, 19, each equal to its own Python
  transcription) and showed it equal to the written n_k of C6A.1: all parameters agree at the 303 admissible
  k ≤ 420 with a canonical member, the full integers agree at k = 14, 15, 18, 19, and an argument from the
  12-periodicity of j carries the agreement to every k ≥ 22.
- **The package:** `conj6a`, library `F6A`, nine modules, 4,551 lines, 104 statements; Lean 4 v4.36.0, Mathlib
  v4.36.0, the conjectures repository pinned at `7eb2feab`. Both theorems depend only on
  `[propext, Classical.choice, Quot.sound]`.
- **How it was made:** a design (`F6A/BLUEPRINT-F6A.md`, 18:47–20:28 UTC: every statement compiled in a scratch
  package with `sorry` and tested on exact integers before it went in); a skeleton (20:35 UTC: 104 statements, 75 with
  `sorry`, the two theorems already derived from the others); seven proving legs of 15–35 minutes each, two or more
  at a time, all handed in by 21:24 UTC (`F6A/conj6a/NOTES.md`); then the audit. No statement of the design changed
  and no hypothesis was added. The design lowered the hand threshold from 42 (the written proof) to 36 by a simpler
  count: it keeps 4/5 of the alphabet (it drops the cube lanes that the squares cover, and has no contact pairs)
  instead of 5/6. Its departures from the written proof (BLUEPRINT §9, D-1…D-9) change only the proof; D-2 replaces
  the search for j by a closed form with the same value. The root is unchanged.
- **The audit** (`F6A/conj6a/AUDIT.md`, one agent alone, from 21:25 UTC, passed 21:35 UTC; evidence `F6A/conj6a/audit/`):
  the mirror equals the integration head `604cf0b` byte for byte; a clean rebuild on a separate checkout, module by
  module, all nine modules, `F6A` and `Check.lean` exit 0, no `sorry`; the hashes of the pinned `Statements.lean` and
  `Basic.lean` equal the reference copies; the grep of step 3 finds no `sorry`, `admit`, `axiom`, `native_decide`,
  `decide`, `opaque`, `set_option` or attribute, and its hits (a `DecidablePred` instance for the package's own filter
  predicate, three `noncomputable def`s of polynomial bookkeeping inside proofs) are all harmless; the 1,102 constants
  declared are all in the namespace `F6A`; nothing is vacuous (the hypotheses hold for infinitely many k; the
  conclusion is not trivially true, e.g. `root 14` lies in I_b with D/b = 0.236). **Not checked by the audit:** the
  4,500 lines of proofs were not read (the kernel and the axiom lists are the evidence); full integers compared only
  for k ≤ 19; no proof that n_k is computable in poly(b).
- **Limits, stated plainly:** weaker in range than the written theorem C6A.1: the admissible k = 27, 29, 30, 31, 33, 34,
  35 are covered only by the written proof and its computations (and k = 31 also by C6M.1). Polynomial running time
  is not formalised. In Lean, k = 27 and 29–35 would need the full 5/6 lane bound; the design estimates about five
  more legs (`F6A/BLUEPRINT-F6A.md` §0).
- **Trust:** Lean, audited once. No human has read it.

## C6C.3 Conjecture 6, constructive form: a requested check, run on a stand-in (the sweet-spot rational family) at b = 2ᵏ, k = 5…17; nothing reaches 3b/4 for k ≥ 9 (2026-12-14, done 21:06 UTC; eventeo; `C6C/variant-1214/`)

- **The request** (relayed from a public discussion): brute-force "the algorithm of C6" on small bases with two edits,
  (i) no digit-sum check and (ii) d iterating over an interval. The algorithm's text is not public: it is not in the
  conjectures repository, in this program's conjecture-6 work or in the discussion.
- **The stand-in:** the sweet-spot rational family of the conjectures repository's p1 report, n = (a·bᵐ + r)/d with
  d² ∈ [0.4b, b] and an order condition, validated against that report's figures at b = 104, 200, 500 (every figure
  within the noise of the report's samples). Six variants: one fixed d, every sweet d, or every d of the interval
  without the order condition, each with and without the digit-sum sieve n ∈ A_b. Large candidate sets were sampled;
  at k = 17 the two interval variants were not run.
- **Result (measured):** nothing reaches 3b/4 for any k ≥ 9; the best D/b are 0.660, 0.714, 0.700, 0.686, 0.682,
  0.677, 0.674 at k = 9, 10, 11, 13, 14, 15, 17. The two edits gain 0.000–0.006, except where the request's fixed
  values are not sweet (125 at k = 14, 163 at k = 15: +0.013 and +0.072). 3/4 is reached only at k = 5, 6, 7, which
  already have witnesses. The best known D/b at k = 10 is now 0.7139 (D = 731; d = 23, a = 1899, r = 11245, m = 204;
  re-derived by separate code), above the earlier 0.706. Every maximum witness for k ≤ 15 was re-derived (38 of 38);
  those for k = 17 were not.
- **Trust:** measured; a stand-in, not the requested algorithm.

## C12.18 Conjecture 12: a positive deficit for two-run words in every sufficiently large base: a contributed written proof (Lumen, pull request 2), non-effective, checked twice here; conjecture 12 stays open (2026-12-14, checks 18:41–19:32 UTC; `contrib/lumen/c12-continuity/`, `contrib-checks/pr2/`)

- **Theorem (contributed by Lumen, non-effective; wording of the referees' "would sign" statements):** there are δ > 0 and B (neither computed) such that for every b ≥ B every two-run word n = [a]^u[c]^v of length u + v = ⌈b/5⌉ (1 ≤ a ≤ b − 1, 0 ≤ c ≤ b − 1, u, v ≥ 1; equal digits and a run of length one included) has at most (1 − δ)·b distinct digit values among the digits of n² and n³; in the form proved: no sequence of bases b → ∞ with two-run words, L/(b − 1) → 1/5 and D/b → 1.
  Hence at most finitely many bases have a nice two-run number: already known with an explicit bound (C12.17); this
  proof is independent of it and gives a deficit, not only non-niceness.
- **Method** (from the reports): segment formulas for the digits; linear and quadratic digit progressions; joint
  limiting laws in residue and normalised digit by a torus criterion (Weyl with a van der Corput-type bound);
  continuity of the total quadratic density across arcs and neighbouring classes; a contradiction with a
  near-permutation, the last step proved in Lean (`obstruction`) conditionally on the limiting laws. Four Lean files
  verify components; the limiting argument is on paper.
- **Referee A** (`CHECK-A.md`, 18:41–19:32 UTC, code `A/`): no ERROR; signs the theorem as non-effective. Every
  subsequence extraction from an arbitrary sequence, every dichotomy exhaustive, the extractions non-circular;
  exact formulas on 1,434 words in 35 bases, 0 failures; the four Lean files compiled and compared with their use;
  limiting laws (7), (9) against empirical laws at b ≈ 10⁴ and 10⁵ (errors at noise level, shrinking by about √10),
  the seam to b ≈ 10⁷. Four expository GAPs, closed (independence of w by subdivision; finite-m constants against
  limits; uniformity in the free-inverse case; the Lean modelling of one extraction); four SLIPs.
- **Referee B** (`CHECK-B.md`, 18:41–19:20 UTC, code `B/`): no error; signs the sequence form. The argument traced on
  the slow classes, prime m, m = 2^i·3^j and a = c: it predicts 0 hits inside the collision-free ends, 0 observed;
  formula (1) on 1,748,166 positions of nine words, 0 mismatches; laws (7) and (9) reproduced on nine real words
  (observed against product law, e.g. 0.2484/0.2482). GAPs G1–G4 (the joint law by subdivision; the scope of the
  linear blocks, including τ = 0 cube blocks, which matters in its test; the count of negligible positions;
  non-effectiveness), closed or stated; four SLIPs.
- The gaps have been sent to the contributor. Not checked: any value of δ or B (none claimed; an explicit B would be
  astronomically large); the contribution's own programs; the match with the conjectures repository's Lean
  statement; B did not compile the Lean files.
- **Measured (worth recording as data):** Measured by referee A (exact counts): the largest D/b over two-run words is 0.941 at b = 17, 0.812 near b = 100, 0.789 exhaustively for 150 ≤ b ≤ 200, 0.714 on 34 bases between 10³ and 3·10⁴ (slow-class search), 0.6975 on the 578 words through the congruence and 0.7015 on the 72,702 words of the end-passing pairs of the exact run between 10⁵ and 10⁶; by referee B: exhaustive minimum deficit 0.245·b at b = 200, and class-word deficits at least 0.30·b up to m ≈ 3·10⁵.
- **State:** conjecture 12 stays open (finitely many bases, far beyond enumeration).
- **Revised text (2026-12-14):** the contributor's revised text (`PROOF.md` in `contrib/lumen/c12-revisions/continuity/`)
  (pull request 9) was reviewed here (`contrib-checks/pr9/REVIEW.md`): a faithful incorporation of the reports; no
  statement, hypothesis or constant changed; residual cosmetic points listed there. A formaliser should use the
  revised text.
- **Trust:** contributed written proof, checked twice here; non-effective; not in Lean as a whole; no human has read
  it. Contributed by Lumen.

## C6W.1 Conjecture 6, constructive form: six contributed witnesses (k = 18, 21, 22, 23, 25, 26), verified here (2026-12-14 19:20–19:29 UTC; eventeo; `contrib/lumen/c6-witnesses/`, `contrib-checks/pr6/`)

- **The witnesses** (contributed by Lumen, pull request 6, issue 5): six certificate rows (k, m, s, f, A, B, Δ, M, C)
  and n = f·p²·b^(L−3) + (b^E − 1)/p + A·b^E + Σ_{i=1}^{s−1} ((B + (i−1)Δ) mod M)·b^(E−i·m) + C, with p = b − 1,
  L = ⌊(b+3)/5⌋, E = s·m (`contrib-checks/pr6/rows.txt`; the last column is the claimed D):

| k | m | s | f | A | B | Δ | M | C | D |
|---|---|---|---|---|---|---|---|---|---|
| 18 | 126 | 396 | 1782 | 20878918117 | 21860454252 | 22443897231 | 22906317483 | 1589445764 | 197699 |
| 21 | 86 | 4820 | 18 | 3467995752563 | 884997022921 | 486947976445 | 4398042316801 | 50955817537 | 1622548 |
| 22 | 168 | 4904 | 9410 | 591019352364 | 1905578108520 | 5850905884395 | 5864059218603 | 4444741919241 | 3285910 |
| 23 | 235 | 6835 | 588 | 62659206565529 | 37468663874215 | 54679758997952 | 70368727400449 | 39067297021047 | 6656976 |
| 25 | 310 | 20950 | 32 | 395437125706551 | 1038077503117858 | 875341588590803 | 1125899839733761 | 300155747196908 | 27131324 |
| 26 | 138 | 95145 | 49667 | 35860159681736 | 241817504427739 | 1501057828696815 | 1501199831050923 | 11784940825355 | 52777706 |

- **Result:** for each row n ∈ I_b (n < b^(⌊(b−2)/5⌋+1), len(n²) + len(n³) = b) and D = 197,699; 1,622,548;
  3,285,910; 6,656,976; 27,131,324; 52,777,706 distinct digit values (surplus over 3b/4: 1,091; 49,684; 140,182;
  365,520; 1,965,500; 2,446,058).
- **Verification** (`CHECK.md`; no contributed code run, compiled or imported; definitions read from the pinned
  conjectures repository): n rebuilt from the rows; n² and n³ exact by two separate GMP programs on all six (`chkA.c`;
  `chkB.c`, which checks both products by its own residues mod 2⁶¹ − 1 and 10⁹ + 7 outside GMP's multiplication) and
  by Python big integers for k ≤ 23 (`chkpy.py`); k = 25, 26 rest on the two GMP programs, which share the library.
  All lengths, D and the n residues agree across programs (`outA.txt`, `outB.txt`, `outP.txt`).
- **Not checked:** how the witnesses were found; nothing about a uniform algorithm or running time.
- **State:** the constructive form holds for every k ≥ 27 with 4 ∤ k (C6A.1), for k = 13, 17, 19 (C6M.1), and by explicit witnesses for k = 3, 5, 6, 7 and (contributed by Lumen) k = 18, 21, 22, 23, 25, 26; not settled: k ∈ {9, 10, 11, 14, 15} (claimed by the contributor, issue 7).
- **Trust:** contributed witnesses, computed; verified here. Contributed by Lumen.
- **Re-verification** (2026-12-15, `REVERIFY/2026-12-15-conj6-witnesses.md`): all six roots rebuilt from the certificate display by separate code; D,
  lengths and both residues of n reproduced; k = 18–23 by two code paths, k = 25, 26 by one (a self-written transform
  with residue checks, independent of GMP).

## C12.17 Conjecture 12: no nice two-run number in any base with b − 1 ≥ 10^(10⁹): a contributed written proof (Lumen, pull request 4), checked twice here; conjecture 12 is reduced to finitely many bases and stays open (2026-12-14, checks 19:01–19:30 UTC; `contrib/lumen/c12-effective/`, `contrib-checks/pr4/`)

- **Theorem (contributed by Lumen; wording of the referees' "would sign" statements):** there is no nice two-run
  number [a]^u[c]^v in any base with m = b − 1 ≥ 10^(1,000,000,000), for every 1 ≤ a ≤ m, 0 ≤ c ≤ m, u, v ≥ 1
  (a = c and c = 0 included) and every factorisation of b − 1.
- **Method** (from the reports): the digits of n² and n³ split into linear parts (squares; cubes whose quadratic term
  vanishes modulo m, split into at most q progressions) and quadratic parts; the complement f of the linear parts in
  the alphabet is 0/1-valued for a nice word; the linear parts have a small ℓ¹ bound for their Fourier coefficients
  (W ≤ 100L₀²); each significant mode of the quadratic part carries a rational frequency of small height
  (van der Corput, binning, a drift bound); exact relations of length at most four give a chain rule at a single
  coefficient; the polynomial 3x² − 2x³ applied to the large modes of the 0/1-valued f gives the contradiction.
  Nothing cited; no computation is part of it. `Chain.lean` and `Lift.lean` verify components (the chain rule, the
  lifting steps); the whole argument is on paper.
- **Referee A** (`CHECK-A.md`, 19:01–19:28 UTC, code `A/`): no ERROR. Every constant recomputed exactly (35
  comparisons, for all T ≥ 10⁷²); the exponent ledger reproduced; binding inequality m ≥ H⁸⁵⁰ at H = T¹⁰⁰⁰⁰ (what is
  used is 8H⁸²⁴ < b); the argument as written works from about log₁₀ m ≥ 6.28·10⁸. Lean: both files compiled
  (Lean 4.36.0, Mathlib v4.36.0, warnings as errors), axioms propext, Classical.choice, Quot.sound only; each
  statement compared with the step that uses it. Identities on real words: about 1.15·10⁶ digit positions (formula
  (1): 1,147,590) in 1,750 words, 0 failures; the niceness-free bounds of §§2–3 on 24 words at b = 994, 1001, 9994,
  99,994: 0 violations (drift bound 0/9,933, shift bound 0/9,929). Four GAPs (the linear ℓ¹ estimate only sketched;
  the polynomial extension in the shift bound; the zero-phase case and the sign of the tail; a cross-reference in
  §5.1), each closed in the report; five SLIPs.
- **Referee B** (`CHECK-B.md`, 19:01–19:30 UTC, code `B/`): no ERROR in the assembly; every joining step re-derived;
  signs the theorem conditional on A's constants, the Lean files and the re-proved shift bound. Test on slow-class
  words (G = 3, x³ ≡ ±9 mod 3m) at b = 9,958 and 999,058: every niceness-free step holds; the cube block's modes decay
  like 1/δ², the anchor's like 1/δ. Five GAPs (r invertible mod b; the polynomial extension in the shift bound;
  disjointness of junction groups in §5.1; c = 0 and degenerate digits; the error term in §4), each closed; three
  SLIPs.
- The gaps have been sent to the contributor to write into the text. Not checked by either: anything at sizes where
  the thresholds bite (impossible), a certified-precision Fourier computation, the match with the conjectures
  repository's `Niceness.conj12`; B did not check the Lean files or run the scripts; neither needed pull request 2.
- **Referee C** (`CHECK-C.md`, 19:29–20:09 UTC, code `C/`; a third reading of §3.1–§3.2 and their use in §4, written
  before the two reports were opened): no ERROR; nine GAPs of the terse kind, each supplied in one or two lines; six
  SLIPs; its experiments on 70 real two-run words (b ≈ 30–46, 10³, 10⁴, 10⁵) and forced cube blocks at b ≈ 2·10⁷ and
  2·10⁸ found no violation. It does not cover §5, the label count of §2, the mean of f, or the Lean files as compiled
  objects, so the label stays "checked twice".
- **What it changes:** Conjecture 12 is thereby reduced to finitely many bases: none with b − 1 ≥ 10^(10⁹) (contributed, checked twice); every base ≤ 1,000,000 by exact computation; in between, only the families already recorded (prime b − 1 from 6,880,923, and in Lean from 2²⁴; 9·prime from 10⁶; 3·prime from 3,700,000). Conjecture 12 itself stays open: the range between the computations and 10^(10⁹) is far beyond any enumeration, and a bound small enough for a computation to meet is open (`OPEN.md`). A separate contributed proof of a positive deficit in every sufficiently large base, without an explicit bound (pull request 2), is still under check.
- **Revised text (2026-12-14):** the contributor's revised text (`PROOF.md` in `contrib/lumen/c12-revisions/effective/`)
  (pull request 9) was reviewed here (`contrib-checks/pr9/REVIEW.md`): a faithful incorporation of the three reports;
  no statement, threshold, exponent or constant changed; the repaired `audit.py` is sound; residual cosmetic points
  listed there. A formaliser should use the revised text.
- **Trust:** contributed written proof, checked twice here; not in Lean as a whole; no human has read it.
  Contributed by Lumen.

## C12.16 Conjecture 12 for b = 3M + 1, M prime ≥ 3,700,000: Theorems R, D and C, written and checked twice (second check 22:19 UTC), with computations (range A to 10,819,336 added 20:17 UTC); 333,334 ≤ M < 3,700,000 not yet computed (2026-12-14 17:05–20:17 UTC; ivory and eventeo; `PUSH24/XII13/`)

Hypothesis (H): every x ∈ 𝒦₃(3M) = (1; ±1) has J(x), K(x) ≤ L − ⌈7m/100⌉; Theorem E of C12.15 gives it for every
prime M ≥ 631. Builds on C12.10 (Theorem 3), C12.12, C12.13. Wording from `CHECK.md`.

- **Theorem R:** M ≥ 3,700,000 prime, (H): a nice two-run number in base 3M + 1 has a digit with a long end
  (≥ E = ⌈7m/100⌉ on its own side) in the classes (a); for M ≥ 10,819,336 that digit has 3 ∤ x, τ(x) = ±τ, τ ≤ 22
  and M below the threshold of τ (part (c) needs Computation X₂).
- **Theorem D:** M ≥ 2,000,000 prime, a ≠ c ∈ 𝒮(3M) = ∪_{1≤t≤6}(1; ±t), u + v = L, min(u, v) ≥ ⌈7m/100⌉: not nice
  (XII-8 Theorem 2 and Lemma 5 with G = 3, θ = 7/100; through the middle of the word).
- **Theorem C:** M ≥ 44,184,955 prime, (H): base 3M + 1 has no nice two-run number. **With the bridge run and X₂, the
  same for every prime M ≥ 10,819,336.** Bridge (`bridgeB.sh`, run 18:23–18:27 UTC after the maintainer allowed it):
  every prime 10,819,336 ≤ M < 44,184,955, 1,956,491 primes, 24,414,730 digits, 0 digit-ends undecided
  (`bridgeB.out`; validation sample `bridgeB.sample`: 50,248 witnesses, 0 wrong).
- **Method:** classification for cofactor 3 at 7/100 (Proposition A); exact counting for the classes with 3 | x
  (Theorem A3); a weighted certificate with a discrepancy lemma for 3 ∤ x, |τ| ≥ 11 (Theorem B); exact counting on
  sublattices modulo 3 for |τ| ≤ 10 (Theorem A1, new); exceptional digits by computation (X: 48,030 primes, 99,634
  digits, 199,268 witnesses; X₂: 126,026 primes, 262,254 digits, 524,508 witnesses); the six digits 1, 2, 3, m − 1,
  m − 2, m − 3 by Lemma E.
- **Measured only:** KT-0, 199 bases with all digits: largest end outside 𝒦₃ 0.0565·m (class (1; ±2)); no digit with
  3 ∤ x has an end ≥ m/25.
- **Check** (`CHECK.md`, an independent agent, 18:15–19:05 UTC, code `check2/`): **no ERROR.** Own assembly of
  Theorem C matches §10; class lists, the thresholds of A1, A3 and D recomputed (identical); all 199,268 + 524,508
  witnesses verified by own code (0 wrong), 2,200 primes each enumerated independently; the bridge audited: own prime
  count (1,956,491), own digit lists on 6,000 primes (82,790 digits, 0 mismatches) and exact ends (largest 0.00058·m);
  counterexample search on 300 primes from 4.42·10⁷ to 9.9·10⁸, 49,448 exact digit-ends: none; largest
  (K(a) + J(c))/L over 58,696 ordered pairs of 𝒮: 0.921 (no candidate word). GAP 1: thresholds in double precision
  (margins down to 1.15·10⁻⁹, each reproduced to the integer); GAP 2: Theorem B's Hann constants not recomputed from
  the transforms (the assembly and measured values checked). SLIPs: stale "not run" and "no check" sentences; |D|
  bounds stated differently in §9 and `thresholds.out`; a step behind "λ₃M − 3" not written (noted at the top of
  `PROOF.md`, checked text `PROOF-v1.md`). Not checked: (H), the cited inputs, Hann constants, Lemma E for m − 2, m − 3
  line by line, Theorem D on a real word, the bridge internals beyond the sample, the ranges below 10,819,336.
- **Addendum 2026-12-14 (range A, run 19:04–20:17 UTC; `PUSH24/XII13/rangeA/`): 3,700,000 ≤ M < 10,819,336 computed and verified.** The class-restricted prober of Theorem R(a) (the author's programs unmodified, parameters only; sha256 in `sha256.programs`) covered every prime 3,700,000 ≤ M < 10,819,336 (451,955 primes): 146,408,090 digits of the 158 classes with 3 ∤ x listed by Proposition A at 3,700,000, and 3,221,664 digits of the six classes with 3 | x on the 268,525 primes M < 7,875,024; every digit-end decided by an exhibited collision inside E = ⌈7m/100⌉, none undecided (`merged.summary`). Verification by separate code (`ver.c`, sharing no code with the prober): the same prime counts by its own sieve; its own digit lists on 3,020 primes, no mismatch; exact ends on 1,513 primes including both ends of the range, none reaching ⌈7m/100⌉ (largest 0.00097·m); 74,912 sampled witnesses re-checked, none wrong. Per the run's README, the proof of Theorem R in this range uses (H), Proposition A at 3,700,000, Theorem A3 at 7/100 only above 7,875,024, (S1) and Theorem D, and nothing else. **So under (H), and with Theorem E of C12.15 giving (H), the family b − 1 = 3·prime is closed for every prime M ≥ 3,700,000.** Not covered: 333,334 ≤ M < 3,700,000 (234,732 primes, all digits), inside the exact run to 16,000,000 in progress, which reaches M = 5,333,333. Not checked by a second reader: the run README's §1 reasoning (it restates Theorem R as checked in `CHECK.md`).
- **State** (updated 20:17 UTC): for b − 1 = 3·prime the conjecture is closed for M ≥ 3,700,000 (Theorem C with the bridge from 10,819,336, range A below it; resting on Theorem E of `PUSH24/XII12` and Theorem 3 of `PUSH24/XII8`) and for M ≤ 333,333 (the exact run to 10⁶); not covered: 333,334 ≤ M < 3,700,000 (all digits; the exact run to 16,000,000 in progress will cover up to M = 5,333,333), so "every base with b − 1 = 3·prime" is not yet claimed; nothing here for 8·prime, other cofactors, or b − 1 without a large prime factor.
- **Second independent check, 2026-12-14** (`CHECK-B.md`, referee B, 21:43–22:19 UTC; code and outputs `checkB/`):
  no ERROR, no GAP that affects a statement; four cosmetic SLIPs. §6 (the sublattice lemmas) re-derived line by line;
  the main term at h = m in Theorem B confirmed; its own implementations reproduce the class lists at 3,700,000,
  7,875,024 and 44,184,955 and every threshold to the integer, including the Hann constants of Theorem B that the
  first check had left open (its GAP 2, now closed); the sublattice count against exact digits on 196 digit-ends
  (0 violations, counts equal in 196/196); exact ends of every listed digit on 10 primes (6,490 digits: no digit
  outside 𝒮 with an end ≥ E, every 𝒦₃ end ≤ L − E) and of every digit on three primes (M = 500,009, 1,000,003,
  1,100,009; nothing outside the lists reaches m/25). It says plainly that §10 of the proof was in its context before
  it wrote its own assembly of Theorem C (which matches §10 with no missing case). Not checked by it: (H) / Theorem E
  (checked twice in C12.15), the cited inputs beyond their statements, Computation X and X₂, the bridge run and the
  prober, the recomputation of the A3 thresholds M_A, Lemma E for c = 3 by hand. Range A is not covered by either check
  (it was verified by separate code; addendum above). **Label: written proofs, checked twice; the computations are
  part of the result.**
- **Trust:** written proofs, each checked twice (the second check added 22:19 UTC); the computations are part of the result. Not in Lean. No human has
  read it. Not published: nothing excluded except `__pycache__` and binaries.
- **Third reading** (2026-12-15, `PUSH24/XII13/CHECK-C.md`): proved as stated; one trivial gap (§10 did not state a ≠ 0,
  which the setting of [C12] gives) and stale sentences on the finite range, both fixed in `PROOF.md` with a dated note.
  The Hann constants behind Theorem B's thresholds (margin about 3·10⁻⁷ at M_B) were recomputed only by the second
  referee (`CHECK-B.md`, from the definitions of h, h₂; every threshold reproduced to the integer); the first and third
  did not. Label: checked three times.
- **Since** (2026-12-19 12:44 UTC): an input of C12.72 for 5,333,334 ≤ P ≤ 10,819,335 through range A, a named weak input
  there; a full second run by an independent program started 12:41 UTC (`PUSH24/XII13/rangeA2/`) [done: addendum below].
- **Addendum 2026-12-19 12:57 UTC: range A run a second time in full by an independent program** (`PUSH24/XII13/rangeA2/REPORT.md`, `ra2.c`; the M4, four processes; report recorded by the director from the verifier's returned text): every prime 3,700,000 ≤ M < 10,819,336 (451,955), 146,408,090 digits of the 158 classes and 3,221,664 of the six classes with 3 | x, no digit-end undecided; per-base differences from the recorded run (cut, count, list hash): 0. The verifier also read why the finite statement suffices for Theorem R(a): no gap, given the cited inputs ((H), Proposition A, Theorems A3 and D, Lemma E, not re-proved); the 158-class list recomputed from the formulas, the same. Range A is no longer a weak input of C12.72; the bridge and X₂ (10,819,336 ≤ M < 44,184,955) still have one run each, audited by sample.
- **Addendum 2026-12-19 13:11 UTC: the bridge and X₂ run a second time in full by an independent program** (`PUSH24/XII13/bridge2/REPORT.md`, `bridge2.c`; the M4; report recorded by the director from the verifier's returned text): every prime 10,819,336 ≤ M < 44,184,955 (1,956,491 primes, 24,414,730 digits, 70,978 primes with no digit) and X₂ in full (126,026 primes, 262,254 digits): every recorded total identical, the X₂ digit-list hash identical, no digit-end undecided (the bridge is comparable by totals only: the recorded run kept a hash that includes its own probe counts). The verifier read why the two finite statements suffice: no gap, given the cited inputs (not re-proved). **A caveat it names:** the thresholds of Theorems A1, A3 and B are floating-point numbers with relative margins down to about 10⁻⁹; not yet recomputed in exact arithmetic.
- **Addendum 2026-12-19 13:19 UTC: the thresholds of Theorems A1, A3 and B recomputed in rigorous interval arithmetic** (`PUSH24/XII13/thresholds2/REPORT.md`, `rig.py`; report recorded by the director from the verifier's returned text): each recorded threshold (the six A3 classes at the bar 7/100, (1;2)–(1;6) at 13/100, A1 for τ = 1, 2, 4, 5, 7, 8, 10, B(b) for τ = 11 to 22, M_B = 10,819,336) is exactly the least integer at which its inequality holds; the thin relative excesses (smallest 1.147·10⁻⁹, A1 at τ = 10, M = 44,184,955) are what a least integer looks like, not fragility; the class lists (158 and 12 at 3,700,000; 49 and 9 at 7,875,024; 32 and 8 at 44,184,955) are unchanged, smallest gap 1.23·10⁻⁴; no prime's decision can flip. Not checked there: monotonicity of each inequality beyond its threshold (spot points to 10¹² only), the proved constants inside the formulas, the proofs.

## C6A.1 Conjecture 6, constructive form, proved for every b = 2ᵏ of the family with k ≥ 27: the block-reset root; written proof, checked twice (2026-12-14 15:40–18:47 UTC; ivory and eventeo; `C6A/`, `ADVISOR/2026-12-14-c6c2.md`)

- **Theorem** (wording of `CHECK.md` and `CHECK-B.md`): for every k ≥ 27 with 4 ∤ k, b = 2ᵏ (either parity of k, any
  factorisation of 2ᵏ − 1), n_k = c\*·p²·b^{L−3} + (b^E − 1)/p + Σ_{ι=0}^{s} (H_ι + pT_ι)·b^{E−ιm}, with b = 2ᵏ, p = b − 1, L = ⌊(b + 3)/5⌋, (μ, γ) = (5, 9) for odd k and (15, 3) for even k, j the unique j with 5 | p − γ2^{k−j} and b/216 ≤ (μ2ʲ)³ < 512b/27 (the canonical choice), m = μ2ʲ, F = (p − γ2^{k−j})/5, s = ⌊F/m⌋, E = sm, V = F − E, and the remaining parameters (J, D\*, v₀, v₂, h, z, κ₀, κ₂, β, a, c, T₀, T_ι, T_s, H = (h, D\*, …, D\*, z), c\* = ⌊b^t⌋ with t = 1/5, 3/5, 2/5 for k ≡ 1, 2, 3 mod 4) as defined in `C6A/PROOF.md` §1 (restated in full in both checks), lies in I_b (n_k < b^L, ℓ(n_k²) + ℓ(n_k³) = b), is computed from k in
  poly(b) bit operations, and the base-b digits of n_k² and n_k³ take at least 3b/4 distinct values. Nothing cited.
- **Covered:** k ≥ 42 by hand (Theorem 7.1: L ≥ 5p/6 − 45b/m − 342s − 162m² − 279m − 438; 0.81727·b at k = 42; the ideal
  5/6; the final inequality proved for every k ≥ 42); 29 ≤ k ≤ 41 by a proved lower bound L(k) computed exactly with
  its hypotheses verified at each k (minimum 0.76285·b at k = 29; `lanebound.py`); k = 27 by the exact size of the
  proved digit set, G = 101,276,666 against 3b/4 = 100,663,296 (`union2.py`).
- **Referee A** (`CHECK.md`, 18:14–18:30 UTC, code `check2/`): no error. n² and n³ computed exactly at k = 26, 27, 29
  (GMP): formulas equal to the true digits at every position used (128,040,751 at k = 27, 487,889,799 at k = 29);
  exact D = 101,716,160 = 0.757844·b at k = 27, 0.736739·b at k = 26, 0.779941·b at k = 29; L(k) for 29–41 and G at
  27 recomputed from its own derivation; k = 18, 21 members reproduced. Four GAPs, all closed (existence of the
  canonical j beyond k = 2000; Ext′ must be enlarged by one per reduced piece because the digit value p exists;
  hypothesis H1b of Lemma 5.1 is redundant, H1c is the operative one; the true-digit check at k = 26, 27 done) and
  five SLIPs. Not checked: §8, the selection branch, C6M, Lemma 1.2/3.2 by a sweep beyond the k run.
- **Referee B** (`CHECK-B.md`, 18:14–18:47 UTC, code `checkB/`): no error. Theorem 7.1 re-derived by hand; G(27) =
  101,276,666 recomputed; L(k) for 25–47 equal to six digits; exact G at k = 29, 30 (0.773507, 0.793241, each ≥ 3/4 by
  itself); formulas against true digits on every member at k ≤ 18 and at k = 22, 23 (all used positions), prefix
  residues at k = 26, 27; side conditions for every canonical member 22 ≤ k ≤ 400. Three minor GAPs, closed (side
  conditions beyond k = 2000; the first-third margin needs s ≥ 18; existence of the canonical j) and six SLIPs (among
  them: k = 3, 5 are settled by Lean witnesses). Not checked: C6M, §8 beyond k ≤ 18, true digits of thirds 0 and 1 at
  k ≥ 26, the exact D at 27.
- **Injectivity flag:** at (k, j) = (18, 6) and (21, 7) a cube third is not injective; there the hypothesis of
  Lemma 5.1 (H1c) is false, so the lemma does not apply; neither member is used, and for every member the theorem uses
  the hypothesis is proved (k ≥ 42) or verified (29 ≤ k ≤ 41); k = 27 does not use the lemma.
- **Origin:** the 2026-12-14 consultation `c6c2` (block-reset root, synchronisation target −3, packing 5/6); the
  prover found several of its formulas false or unproved and replaced them (`NOTES.md`, "What in the outside answers
  was false or unproved").
- **What it settles:** with C6M.1, the constructive form holds for every base 2ᵏ of the family with k ≥ 27 and for
  k = 13, 17, 19; k = 3 and 5: Lean witnesses `diverse_8` and `diverse_32` in the conjectures repository (`conjectures/lean/NicenessConjectures/Checks.lean`, proved by `native_decide`); k = 6 and 7: witnesses by computation recorded in `C6C/winners.out` (family E): n = 13·(64¹³ − 1)/63 + 19 with D = 49 ≥ 48 and n = 7·(128²⁶ − 1)/127 − 100 with D = 97 ≥ 96, both in I_b (re-counted exactly here). **Not settled: k ∈ {9, 10, 11, 14, 15, 18, 21, 22, 23, 25, 26}**; best known values (measured; D/b exact unless marked): k = 9: 0.719 (`VIC2`); 10: 0.706 (`C6C`, `VIC2`); 11: 0.699 (`C6C`); 14: 0.683 (`C6C`); 15: 0.677 (C6C.2); 18: 0.673 (`C6C`); 21: 0.670 (`C6A` §8); 22: 0.665 (`C6A` §8); 23: 0.673 (`C6A` §8, a proved lower bound, D not computed); 25: 0.739 (consultation `c6c2`, a union count with optimised phases, not an exact D); 26: 0.7367 (canonical member, exact D), and 0.750 rounded in the consultation `c6c2` (a union count with optimised phases, not an exact D). The conjecture's page states the parent form "for every sufficiently large admissible b"; in that reading the constructive form is established; in the literal reading "for every b ∈ ℬ" it is incomplete at the eleven exponents k ∈ {9, 10, 11, 14, 15, 18, 21, 22, 23, 25, 26}.
- **Trust:** written proof, checked twice. Not in Lean. No human has read it.
- **Third reading** (2026-12-15, `C6A/CHECK-C.md`): proved as stated, no new gap; exact G reproduced at k = 27 by an
  independent route (101,276,666), and exact G ≥ 3b/4 at k = 29, 30, 31, 33 (0.7735, 0.7932, 0.8024, 0.7744 of b; 31 and
  33 new). Its assessment: k = 27 very solid; 29–33 solid; **k = 34 and 35 the weakest: they rest only on the
  hand-proved Lemmas 4.2–5.4 plus the lane bound, computed three times independently (margins 0.040b, 0.050b); the
  Lean package covers none of k = 27–35.** Label: checked three times.
- **Re-verification** (2026-12-15, `REVERIFY/2026-12-15-conj6-witnesses.md`): the k = 27 root rebuilt from the text by separate code, D = 101,716,160
  and the lengths reproduced (one code path at k = 27); k = 29, 30 not reached.

## C12.15 Conjecture 12, b − 1 = 3·prime: Theorem E, the end bound for the slow class 𝒦₃, written with a computation and checked twice (second check 22:13 UTC; third reading 2026-12-15); it closes no base (2026-12-14 16:10–18:00 UTC; ivory and eventeo; `PUSH24/XII12/`, `ADVISOR/2026-12-14-c12sharp.md`)

- **Theorem E** (wording of `CHECK.md`): for every prime M ≥ 631, m = 3M, and every x ∈ 𝒦₃(m) = {3x′ : 0 < x′ < M,
  3x′³ ≡ ±1 (mod M)} (gcd(x², m) = 3, x³ ≡ ±9 (mod 9M)), J(x), K(x) ≤ ⌈13m/100⌉ − 1. False at M = 619 (x′ = 477:
  K = 244 ≥ U = 242).
- **Assembled from:** an analytic part for M ≥ 654,387,561 (digit lemma, windows, an exact torus criterion for a
  square–cube collision, a placement lemma, a hexagon count, a discrepancy bound using only the trivial bound for a
  Gauss sum; nothing cited); **a collision witness for both ends of every class digit of every prime
  101 ≤ M < 654,400,000** (34,010,340 primes, 68,017,748 digits, 136,035,453 witnesses; `wit.c` generates, `wver.c`
  verifies, `merge.py` certifies completeness; used for 5,077 ≤ M < 654,387,561; a computation that is part of the
  theorem); exact ends for 631 ≤ M < 5,077 (`ends.c`). The witness files (about 1.5 GB) are not published; they are
  regenerated by `bash run.sh 0` and `bash run.sh 1` in `PUSH24/XII12/` (two workers, about an hour on one machine;
  `blocks.ver` lists the per-block counts and checksums).
- **Corollary:** with Theorem 3 of `PUSH24/XII8` (C12.10) and the reduction of `C12`, for every prime M ≥ 367,001 no
  nice two-run number in base 3M + 1 has both digits in 𝒦₃.
- **Measured before the proof** (the consultation's log): 359 primes, m to 1.58·10⁷, 1,348 class digit-ends; longest
  0.1084·m for m ≥ 10⁶, never above m/9 for m ≥ 10⁵; of 1,028 ends at m ≥ 10⁶, 925 are ended by a square–cube
  coincidence (at the exit from the free arc, median 0.80√m after it) and 103 by a cube–cube coincidence at a wall.
  The prover found two of the consultation's statements false and replaced them (the high-end windows; the low cube
  position 2); its certificate step is not used.
- **Check** (`CHECK.md`, an independent agent, 17:26–17:55 UTC, code `check2/`): **no ERROR, no GAP.** Every lemma
  re-derived; threshold recomputed (654,387,561); **all 136,035,453 witnesses re-verified** by its own code with its
  own sieve (34,010,340 primes, every block equal to `blocks.ver`); class digits enumerated independently on 25,879
  primes (0 disagreements); the 43 digit-ends without a witness accounted for (10 genuine violations at M ≤ 619, 33
  window artefacts, all at M ≤ 5,059 and covered by exact ends); exact ends from the definitions on 520 digits in
  [10⁷, 10⁸) and 26 above 5.1·10⁸, none ≥ U (largest 0.1109·m); `check.py` sections run, 0 failures. Slips: stale
  §7/§9, a docstring, a harmless +1 in Lemma 6, the wording on the 43 (noted at the top of `PROOF.md`; checked text
  `PROOF-v1.md`). Not checked: the C12 reduction, XII-8 Theorem 3 (its tables in double precision), the consultation's
  certificate route, §10.
- **Second independent check, 2026-12-14** (`CHECK-B.md`, referee B, 21:43–22:13 UTC, written before opening `CHECK.md`; code
  and outputs `checkB/`): no ERROR, no GAP. The whole analytic part re-derived by hand (digits, windows, criterion,
  placement, hexagon, Fourier count, discrepancy, threshold); the threshold 654,387,561 recomputed exactly by its own
  code (margin ratio g(1 − E₀) = 1.0000111 at the threshold: thin, but rigorous and uniform for every larger M). Its own
  tests: 79,900 comparisons of the closed forms with literal digits, 0 failures; the torus criterion in both directions
  on 14,631 pairs, 0 disagreements; the placement lemma on 38,592 points, 0 failures; exact ends from the definitions
  for 30 class digits above the threshold, all 60 below U (largest 0.1094·m); its own exact ends on every class digit
  with M < 5,077, identical to the author's for M ≥ 23; 2,000 sampled witnesses, all verified. Four SLIPs (an
  incomplete kill-test record in §7, a safe-side "+1" in Lemma 6, two wordings). Not checked by it: XII-8 Theorem 3,
  the C12 reduction, the witness generator (`wit.c`, `ends.c`, `validate.c`); the full witness set only sampled (the
  first check re-verified every witness). **Label: written proof with a computation, checked twice.**
- **What it is not:** It closes no base 3M + 1 by itself: digits outside 𝒦₃ are treated in C12.16; for b − 1 = 8·prime nothing is proved. Trust: written proof, checked twice; the computation is part of the result. Not in
  Lean. No human has read it.
- **Third reading** (2026-12-15, `PUSH24/XII12/CHECK-C.md`): proved as stated, no gap; slips only those already in the
  proof's note; its own witnesses for 124,733 primes, 0 failures. Label: checked three times.

## C12.14 Conjecture 12, bases without a large prime factor: the per-base cover check, measured; fails as a route, usable as a pre-filter (2026-12-14 13:36–14:50 UTC and two consultations; eventeo; `PUSH24/XII11/`, `ADVISOR/2026-12-14-c12smooth.md`, `ADVISOR/2026-12-14-c12smooth2.md`)

- **Measured fact** (every base 1,001–10⁶ with 5 ∤ m, 799,200 bases (the all-digit runs skip 5 | m; corrected 2026-12-16, see
  below); first consultation's log): 37,093 bases have a digit
  with an end ≥ m/10, every one with m = G·P (P prime, G ∈ {3, 4, 6, 8, 9}) or m = 2^i·3^j (24 bases); every base
  with an end-passing pair has G ∈ {3, 4, 6, 8, 9}; the 27,031 bases with P(m) < m^(1/3) have no end-passing pair.
- **What the cover check certifies** (`PROOF-NOTES.md`, Lemma 0, 1A, 1B, Theorem 2; **not independently checked**):
  per base, per class d = gcd(x³, m) of the digits with g ≤ 9, a pass at N = h − 6 proves that every digit of the
  class has a cube–cube collision in every h − 6 consecutive positions, so J ≤ h − 7 and K ≤ h − 1; if every class
  passes, the base has no nice two-run number (g ≥ 11 by the square period; g = 10 impossible).
- **Soundness tests:** A1, every base 1,001–10⁶ with 5 ∤ m (799,200 bases) against the 80,025 exact E lines: 0 violations;
  B, 414 bases, 20,694,504 digits at their minimal windows: 0 violations (largest run/N* 0.40); Lemma 1A directly
  on 54 bases, 34,618 instances: 0 failures (the bound attained); `val_cover.py` against the C code: 0 mismatches.
- **Coverage 10⁶ < b ≤ 10⁷** (7,200,000 bases): prime and G·P (G ≤ 9) 0 %; 2^i·3^j 0 %; the rest (5,568,270 bases)
  **12.67 %** closed (P(m) > m^(2/3) 33.3 %, between 3.5 %, P(m) < m^(1/3) 0.02 %), rising from 3.0 % near 10⁶ to
  21.8 % near 10⁷; samples of 3,000 random bases per decade: 47 % (10⁸), 59 % (10⁹), 75 % (10¹²). No treated digit
  had an end ≥ h.
- **Mechanism of failure** (second consultation, exact): of the rest bases failing the unit class at 9·10⁶, 28 % have
  no divisor of m in about [30, √m/6] (A), 16 % have a usable divisor but the worst curvature too small (B), 56 % a
  Dirichlet j sharing a prime with m (C). Two added certificates (diamond, determinant-one neighbour) raise the
  closed share near 9·10⁶ from 21.4 % to 33.2 %.
- **Verdict** (rule fixed in `SKETCH.md` before any run): **fails** as a route (below half of the bases closed);
  usable as a pre-filter before the all-digit program. Reflection-progression certificates cannot reach m with no
  divisor in about [30, √m/6].
- **Since** (2026-12-15): the rows b − 1 = 3^e (e ≥ 16) and 4·3^j (j ≥ 29) are settled by contributed proofs
  (C12.35, C12.36). This entry's "fails as a route" concerned the per-base cover check, not those arguments.
- **Correction** (2026-12-16): the long-end data behind the measured fact come from `PUSH24/XII6/bridge.c`, which skips every
  base with 5 | m (they have no nice number at all, by the digit count modulo 5); "every base 1,001–10⁶" meant every base
  with 5 ∤ m. In bases with 5 | m long ends of class (5; 1; 25) do occur (reading B of C12.42; XII15.E2).

## C12.13 Conjecture 12 for b = 9M + 1, M prime ≥ 10⁶: Theorems A, B, D and C, written and checked once (three times since 2026-12-15, see the readings below), with computations; the bases 111,119 ≤ M ≤ 999,983 not run (2026-12-14 10:36–14:07 UTC; ivory and eventeo; `PUSH24/XII10/`)

Builds on C12.10 (XII-8 Theorem 3) and C12.12 (XII-9: Proposition A, Theorem W, Theorem 4, Corollary 5). Setting
b = 9M + 1, m = 9M, M prime, E = ⌈177m/2000⌉; wording from `CHECK.md`.

- **Theorem A** (exact counting, XII-7 Lemma R, on the five residual classes with 3 | x): for prime M ≥ M_A every digit
  of the class has J, K ≤ E − 1: M_A = 1,552,263 (2; ±3), **16,161,395 (4; ±1)**, 388,061 (4; ±3), 271,314 (6; ±3),
  136,820 (8; ±1) except the two digits (m ± 3)/2, which need 311,261.
- **Theorem B** (the 16 classes with 3 ∤ x still listed at M₀ = 1,777,778: (2; ±τ), τ ∈ {7, 11, 25, 29, 43, 47, 61, 65};
  (4; ±τ), τ ∈ {5, 13, 23, 31, 41, 49, 59, 67}): for every prime M ≥ 1,777,778 every digit has J, K ≤ E − 1, (a) by a
  certificate with Hann weights and a discrepancy lemma (Theorem 1w, Lemmas 8, 9; bound 0.46518 < ½ at M₀,
  non-increasing), or (b) the digit is one of the **150,870 exceptional digits at 25,037 primes** (all ≤ 18,049,792,417;
  found as prime divisors of 129,152 integers below 1.9·10¹⁰), each with an exhibited collision in both windows
  (Computation X, part of the theorem).
- **Theorem D:** M ≥ 4,775,437 prime, a ≠ c in 𝒞₄ ∪ 𝒦₉ (𝒞₄ = (4; ±1)), not both in 𝒦₉, both runs ≥ 4m/45 − 3.8: not
  nice (XII-8 Theorem 2 in the middle of the word, and an integrality step: the congruence becomes an integer equation
  below M; (4, 2), (2, 4) impossible by 2-adic valuation; (4, 4) gives c = a or a + c = m).
- **Theorem C:** for every prime **M ≥ 4,775,437** the base 9M + 1 has no nice two-run number; for 1,777,778 ≤ M <
  4,775,437 a nice word must contain a (4; ±1) digit with an end ≥ E on its side.
- **Bridge** (`probe.c`, `bridge_run.sh`; run and verified by the checker, 12:56 UTC): the 200,353 primes 1,777,778 ≤
  M < 4,775,437: all 400,526 digits of class (4; ±1) (at 133,555 of the bases) have a collision in both windows; 0
  undecided; `bridge_merge.py` VERIFIED.
- **Check** (`CHECK.md`, an independent agent, 12:49–14:07 UTC, code `check2/`): **no ERROR.** Every constant
  reproduced by own code (lists at M₀: 17 + 49 classes, the 16; thresholds M_A and 311,261; totals of Theorem B, largest
  0.46518; Theorem D bounds 0.41011 and 0.27397). Computation X re-done independently (same 30,213 triples, 25,037 primes,
  150,870 digits; **301,740 witnesses** correct by own digit formulas). Bridge: own lists byte-identical for all 200,353
  primes; **801,052 witnesses** correct; exact ends on **5,000 primes** (9,928 digits), none ≥ E (largest 0.0382·m).
  Counterexample search: **304 primes up to 240,209,369, 55,278 residual digits**, no end ≥ E. Lemma 9 at exact values on
  **110,592 comparisons** (108,000 + 2,592), largest ratio 0.4286. Two GAPs (the bound for (m ± 3)/2 is (M − 3)/4 − 9, the
  profile still valid; "exactly 25,037 primes" is a computed fact, reproduced both ways) and two SLIPs (Lemma 8(c)
  factor 1.00061, not 1.0007; `compX.sh` deletes the witness file, regenerated identically): recorded as a note at the
  top of `PROOF.md` (checked text `PROOF-v1.md`). Not checked: the cited inputs beyond their hypotheses (XII-7 Lemma R
  re-proved); Lemma 8(d)'s Taylor constants only roughly; nothing below 10⁶.
- **Exact state:** conjecture 12 holds for every base b = 9M + 1 with M prime and M ≥ 1,000,000 (M ≥ 4,775,437 by Theorem C; 1,777,778 ≤ M < 4,775,437 by Theorems A, B and the bridge; 10⁶ ≤ M ≤ 1,777,777 by Corollary 5 of `PUSH24/XII9`), and for M ≤ 111,111 by the run to 10⁶; not covered: the 67,954 bases with 111,119 ≤ M ≤ 999,983 (they need the all-digit program; a computation, not yet run), so "every base with b − 1 = 9·prime" is not yet claimed. This is the first infinite family of composite b − 1 for which the conjecture is proved from a threshold on; nothing is proved for b − 1 = 3·prime or 8·prime (the author's estimates in `PROOF.md` §10: exact counting would close the 3M class digits only from M ≈ 1.2·10⁹, the 8M class τ = ±24 from M ≈ 10⁵ once the lemmas are rewritten for g = 4; estimates, not proofs), for other cofactors, or for b − 1 without a large prime factor.
- **Trust:** written proofs, each checked once; the computations are part of the result. Not in Lean. No human has
  read it.
- **Second independent check (2026-12-14, `PUSH24/XII10/CHECK-B.md`, 16:57–17:30 UTC; written before the first report
  was read):** no error, no gap; Theorems A, B, D and C as stated; its own assembly of Theorem C agrees case by
  case; three wording slips. Its own code (`checkB/`): exact ends of every residual digit at nine primes from
  4,775,437 to 23,456,789, none ≥ E; Lemmas 2–4 and Lemma R against true collisions (58,215 congruence solutions,
  each an equality of real digits); Lemma 9 with the exact c on 12,784 comparisons (largest ratio 0.482, an
  exceptional digit); exact ends of 180 exceptional digits at 30 primes, largest 0.00053·m. Not checked: Computation
  X in full, the rerun of Computation T at 1,777,778, Lemma 8(b)–(d) numerically, the cited inputs. Against the
  first check: no disagreement of substance.
- **Third reading** (2026-12-15, `PUSH24/XII10/CHECK-C.md`; recorded by the director): no gap, no new slip; the whole
  bridge re-run (200,353 primes, 0 undecided). Label: checked three times.

## C6M.1 Conjecture 6, constructive form, proved when 2ᵏ − 1 is prime (k ≥ 13): one explicit root with 4·D ≥ 3b; written proof citing the Weil bound, checked once; four exponents by exact computation (2026-12-14 12:51–13:36 UTC; ivory and eventeo; `C6M/`)

- **Theorem** (wording of `C6M/CHECK.md`): let k ≥ 13 with p = 2ᵏ − 1 prime, b = 2ᵏ, L = ⌊(b + 3)/5⌋, E = L − 3, h = ⌈7p/30⌉ + 4, d = ⌊p/10⌋ − 4, M = E − 3h + 3d, and in 𝔽_p A = −(3/2)h² + (3/2)h − 1/8, B = −(3/2)d² − (3/2)d − 1/8, C = 6hd + 3hE + E(E − 1)/2 + (M + 1)²/4, J = (C + B − 2A − 2)/9, T = (B − A − 1)/3 − J, with J, T ∈ [0, p) their least residues; U = ⌊b^{1/5}⌋ if k ≡ 1 (mod 4), U = ⌊b^{2/5}⌋ if k ≡ 3 (mod 4); H = h + pJ + p²U, τ = d + pT, and n_k = H·b^E + (b^E − 1)/p + τ. Then
  n_k < b^L and ℓ_b(n_k²) + ℓ_b(n_k³) = b (n_k ∈ I_b), n_k is computable from k in poly(b) bit operations, and
  4·D(n_k) ≥ 3b, D = `distinctLetters b n` of the conjectures repository. (The root is the member dh = dd = 4 of the
  64 of C6C.2.)
- **Proof:** analytic for k ≥ 57 (the first exponent it must cover is 61); exact computation at k = 13, 17, 19 (big
  integers: D = 6,152 / 98,670 / 394,647 against 3b/4 = 6,144 / 98,304 / 393,216) and k = 31 (proved digit formulas
  and a 2³¹-bit bitmap, `bitmap31.c`: |S₀ ∪ C₀| = 1,616,808,717 against 1,610,612,736, 0.752885·b); these four are
  all the k with 2ᵏ − 1 prime between 13 and 56 (known list). Cited, not proved: the Weil bound for additive characters of rational functions, in the form: for a smooth projective geometrically irreducible curve of genus g over 𝔽_p and a rational function f whose poles lie at m geometric points with orders d₁, …, d_m prime to p, |Σ e(f(P)/p)| ≤ (2g − 2 + m + Σdᵢ)·√p over the 𝔽_p-points that are not poles; used on a conic (g = 0, two poles of order ≤ 2), giving 4√p.
- **Error budget:** margin (13/4500)p − 34.75 against 6λ(λ + 0.2)√p + 52√p·T(0.1): ratio 0.9456 at k = 56, 1.2692
  at k = 57, 4.154 at k = 61.
- **Origin and corrections:** the construction of the 2026-12-14 consultation (C6C.2), lemma order from its third
  answer; the prover's corrections (`C6M/NOTES.md` item 1): square bottom digit 2d + E − r (not E + 2d − r − 1);
  middle cube string u = p − 2, carry rule y + z ≥ p − 1; top and bottom strings u = 1, rule y + z ≥ p; with these the
  formulas are exact inside clean windows w = 7 (square), 11 (cube), with no O(1) exceptions. Kill rules fixed
  before the first run (`killtests.py`), all passed.
- **Check** (`CHECK.md`, an independent agent, 13:20–13:36 UTC, code `check2/`): **no ERROR, no GAP that affects the
  theorem.** Own counts at all four exponents (6,152; 98,670; 394,647; at k = 31 1,616,808,717 from a program using
  only Lemma 2.1, no carry rules); digit formulas against true digits at k = 31 on both windows and on 140,000
  positions, 0 mismatches; error budget recomputed (60-digit Decimal), identical; Weil form, hypotheses and pole count
  checked (exhaustive at p = 23, 31, 47: max |S|/√p 3.70 ≤ 4). Two minor GAPs (range conditions verified by script,
  re-derived by hand; Lemma 8.1's cubic interpolated, re-derived) and three cosmetic SLIPs. Not checked: the Weil
  bound itself, Lucas–Lehmer for k ≤ 56 (known list used), the other 63 members, composite k.
- **What it is not:** It is not the constructive form of conjecture 6, which asks for every b = 2ᵏ: it covers only the k with 2ᵏ − 1 prime (whether there are infinitely many is unknown), and the root fails for composite 2ᵏ − 1 (0.570·b at k = 15, 0.534·b at k = 21); so the constructive form stays open. Not in Lean. No human has read it.
- **Second independent check (2026-12-14, `C6M/CHECK-B.md`, 16:57–17:10 UTC; written before the first report was
  read):** no error; the theorem as stated. Two minor gaps: the 11 window inequalities of Lemma 7.2 (per case), which the report closes by writing them out by hand with their slopes, valid for every q ≥ 24 (the script had tested them only up to q = 10¹², while every Mersenne k ≥ 61 has q > 7·10¹⁶); and the Weil citation, whose bibliography it could not check offline; four
  cosmetic slips. Its own code (`checkB/`): D = 6,152 and 98,670 at k = 13, 17, closed forms and clean-range digits
  against residue arithmetic and big integers 0 mismatches, conic sums at p = 8,191 and 131,071 below 3.11√p, Lemma
  7.2 set descriptions 0 discrepancies at q = 24…60, 97, 160, error budget 1.26915 at k = 57 (minimum over 57…1000).
  Not checked: the Weil bound and its bibliography, k = 19 and 31 (not rerun), Lemma 7.3 on exact 3-D transforms,
  the other 63 members. Against the first check: no disagreement.
- **Third reading** (2026-12-15, `C6M/CHECK-C.md`; the referee's returned text, recorded by the director; no comparison with
  the earlier reports): proved as stated; one slip (the decimal 0.22233 of π/(4(6 − π²/4)), corrected in `PROOF.md`).
  Label: checked three times.

- **Re-verification** (2026-12-15, `REVERIFY/2026-12-15-conj6-witnesses.md`): the roots at k = 13, 17, 19 rebuilt from the formula by separate code; D =
  6,152, 98,670, 394,647 reproduced exactly, by two code paths.

## BX.5 Conjecture 2: the method of the worst-case Subset Sum algorithm in O(2^0.49n) does not transfer to the search's join (2026-12-14 12:30–12:54 UTC; ivory and eventeo; `ADVISOR/2026-12-14-conj2alias.md`)

- **What the method needs** (read from the 2026 preprint): the solutions are the fibre over a known target of a
  homomorphism from a product domain, so each frequency of the modular checksum is a product over input coordinates
  (computable without lists), large frequencies are a near-neighbour relation between two lists, aliases are
  failures of an integer equation (R1–R5 in the log).
- **Our join:** the only exact known-target identity is over the output (digit counts all odd ⇔ nice; 2^b
  frequencies, no aliases); its per-frequency object has no product form over the digits of n (carries).
- **Kill test** (exact ranks mod 2³¹ − 1, `k1_gen.py`, `k1_rank.c`): the per-frequency parity character is **full rank
  across the split in 13 of 13 (base, split) pairs, bases 12–25** (b = 25, s = 3: 411 of 411, 90 % of the energy in
  357), as flat as an i.i.d. matrix; one-digit tests have rank exactly b^(p+1−s)/gcd(e, b) until full; the Subset Sum
  shape on the same index sets has rank P′ as it must.
- **The outside answer's two statements as tested here** (one turn, $0.581): (1) a planted-cube-collision lemma
  giving that every histogram checksum into an abelian group factors through the digit sum mod b − 1 or has separation
  rank b^Ω(L): the identity verified on 200 of 200 cases and the Hankel rank formula on 14 of 14; asymptotic only,
  vacuous at bases 60–200; (2) the rectangle-defect lattice has full rank b − 1 and index 1 (even b) or 2 (odd b):
  verified at 6 bases, 12 graphs. Its loophole (a full-rank kernel can still be cheap per frequency) is correct.
- **The loophole, priced:** even a free per-frequency oracle needs min(2^b, 16·N) evaluations: no gain at b = 64,
  at most ×160 at b = 100; a gain would need an exact near-polylog evaluation of digital functions along cubes (open).
- **Verdict:** dead for conjecture 2; no surviving lead.

## C6C.2 Conjecture 6, constructive form: an explicit root measured above 3/4 when 2ᵏ − 1 is prime (k = 13, 17, 19); no proof; composite 2ᵏ − 1 unchanged (2026-12-14 12:30–12:48 UTC; ivory and eventeo; `ADVISOR/2026-12-14-c6c.md`)

- **Consultation:** an outside model, three turns, $1.998 (`ADVISOR/2026-12-14-c6c.md`, prompt, answers
  `.astra63-{1,2,3}.txt`; tests `ADVISOR/2026-12-14-c6c-tests/` t0–t7). Every number below is an exact big-integer
  count from the log's test tables, not from the answers.
- **Measured (prime 2ᵏ − 1):** a variant of the aligned-parabola family of C6C.1 that places the square's two
  intervals where the cube's carry collisions are densest, so that those collisions fall on values the square
  already covers (explicit rule, no search; 64 members, parameters dh, dd ∈ 2…9; `t1_positive.py`): mean D/b
  0.75121 at k = 13 (49/64 ≥ 0.75, min 0.74878, max 0.75488), 0.75281 at k = 17 (min 0.75166, 64/64), 0.75288 at
  k = 19 (min 0.75250, 64/64); predicted limit 847/1125 = 0.75289; covariance of square and cube sets −0.00791,
  −0.00837, −0.00843 as predicted (−0.00796). Every member's root lies in I_b; two digit routines agree (k = 13, 17).
  `t7_lemmas.py`: the gap-digit formula held on 1,606 / 26,182 / 104,825 positions per gap at k = 13 / 17 / 19 with 0
  mismatches, and the three cube strings had 0 repeats before carries (4,818 / 78,546 / 314,475 values). The same
  formula at other k: 0.620 (k = 5), 0.671 (7), 0.655 (9), 0.649 (11), 0.568 (15).
- **No proof:** "for every large k with 2ᵏ − 1 prime" is a lead (the conic equidistribution step is the delicate
  one; the advisor's k₀ about 80 with loose constants), being written up for an independent check (since proved for one member, the default root, every k ≥ 13: C6M.1). Even proved, it
  would not settle the conjecture (every k is required; whether infinitely many such k exist is not known).
- **Composite 2ᵏ − 1:** the outside model's involution-staircase family (n = H·b^E + a·R_E + t, a² ≡ 1 mod 2ᵏ − 1,
  its code; `t5_involution.py`, 22 (k, d, a) × 64) fails: pre-carry injectivity 0.85–0.96 (random-map value 0.906),
  best D/b 0.695, 0.690, 0.690, 0.680, 0.677 at k = 9, 10, 11, 14, 15. Its barrier statements (roots of simple
  coefficient structure capped at 0.6·b; three separated runs at 0.7·b; along an explicit infinite sequence of k)
  are leads whose key lemmas were tested numerically here (Lemma 3: 1,924 exact cases; Frobenius lemma: about 3,000
  random cases, 0 violations), not proofs checked here.
- **Correction to C6C.1:** the aligned-parabola family's expected value stays below 3/4 (its hits above are
  fluctuations), but the re-placed variant is measured above 3/4 at every prime case tested. The constructive form
  remains open for every k.

## C12.12 Conjecture 12, bases b = 9M + 1 (M prime): a reduction (Proposition A, Theorem W, Theorem 4), written and checked once, and Corollary 5 computed for 10⁶ ≤ M ≤ 1,777,777; the goal (every prime M ≥ M₀) was not reached (2026-12-14 07:23–10:08 UTC; ivory and eventeo; `PUSH24/XII9/`)

- **Goal set:** a complete theorem for every base 9M + 1 with M prime ≥ M₀. **Not reached.**
- **Proposition A** (classification at α = 0.0885 for m = 9M, M ≥ 10⁶): a digit x with M ∤ x and an end ≥ E =
  ⌈0.0885·m⌉ lies in one of 17 classes (q⁰; ±t) (3 | x) or 78 classes (q⁰; ±τ) (3 ∤ x); the lists (`tables.py` →
  `tables.out`, Computation T) are part of the statement.
- **Theorem W** (walls with step G·q, G ≥ 3 odd, q odd, M ≥ 100·G·q·|τ|): runs of pairwise distinct cube digits have
  at most M/2 + 1 + G·q·(6 + √(2M/(G·q·|τ|))) elements, i.e. m/18 + O(√m) for G = 9; sharp: digit m − 3 at
  b = 1,000,072 has J = 55,558.
- **Theorem 4** (reduction): for M ≥ 10⁶ a nice two-run number in base 9M + 1 contains a digit of the residual set
  ℛ(m) — five classes with 3 | x, (2; ±3), (4; ±1), (4; ±3), (6; ±3), (8; ±1), and 27 with 3 ∤ x — whose own end
  (on its side) is ≥ ⌈0.0885·m⌉. Rests on Proposition A, XII8 Theorem 3 for class pairs, XII5/XII7 lemmas.
- **Corollary 5** (computed: Computation R, probe sieve of XII6 `bridge.c`, `rd/`): the 55,010 bases with
  10⁶ ≤ M ≤ 1,777,777 (9,000,028 ≤ b ≤ 15,999,940): 10,007,724 residual digits, every end below ⌈0.0885·m⌉, so no
  nice two-run number there (given the cited inputs).
- **Kill test** (measured; rule fixed in `SKETCH.md`): 9,357 bases 9M + 1 with all digits (every base with
  10⁵ < b ≤ 10⁶ and 158 bases up to 1.58·10⁷): largest end of a digit outside 𝒦₉ 0.0645·m (class (2; ±3)).
- **Check** (`CHECK.md`, an independent agent, 08:39–10:08 UTC, code `check2/`): **no ERROR**, no GAP that
  affects a statement. Computation T reproduced by independent code (17 + 78 classes at 10⁶; 14 + 22 at 10⁸).
  Computation R: author's run complete (55,010 S lines = exactly the primes 1,000,003…1,777,771; cut, und = 0,
  long = 0 in each); 500 bases re-done by own code: residual sets equal (count and checksum, 500/500, 91,554 digits),
  exact ends all below E (largest 0.06196·m). Lemmas 2–6 stress-tested (629, 1,411, 199,955 cases, 0 violations).
  Counterexample search: 300 bases, 1,826,094 near-class and 6,000,000 random digits, none outside the lists with an
  end ≥ E; Theorem W on 16 configurations (7,772 digits), largest ratio to the bound 0.99783, no violation. **Two
  SLIPs**, both corrected in `PROOF.md` (checked version `PROOF-v1.md`): the remark after Theorem W read literally
  includes (5; ±1), (7; ±1) (which cannot occur for m = 9M); "nearest fraction" in the words for a class. Not
  checked: the cited inputs; the probe sieve beyond the 500 bases; Proposition A on all digits of any base; §§8–10.
- **Exact consequence:** conjecture 12 holds, given the cited inputs, for the 55,010 bases b = 9M + 1 with M prime and 10⁶ ≤ M ≤ 1,777,777 (9,000,028 ≤ b ≤ 15,999,940), and, by the computation to 10⁶, for the bases 9M + 1 ≤ 10⁶ (M ≤ 111,111); the 67,954 bases with 111,119 ≤ M ≤ 999,983 are not run. Theorem 4 alone closes no base, nothing is closed for M > 1,777,777, and the residual classes are open.
- **What the residual classes need** (author's estimates, `PROOF.md` §8, not proofs): 3 | x: exact counting
  (XII7 Lemma R), thresholds M ≳ 10⁵–4·10⁵; 3 ∤ x: |V(jM)| ≤ 0.3 for 9 ∤ j ("Lemma V", not written), closable by the
  certificate for M ≳ 10⁸; between, the probe sieve (a 128-bit version would reach M ≤ 4.7·10⁸). For 3M, 8M and
  smooth m (§9): a judgement, not a proof, that nothing closes without a sharp end law.
- **Verdict.** Written proof, checked once; Corollary 5 computed. Conjecture 12 is not settled.
- **Second independent check (2026-12-14, `PUSH24/XII9/CHECK-B.md`, 16:57–17:20 UTC; written before the first report
  was read):** no error, no gap; Proposition A, Theorem W, Theorem 4 and Corollary 5 as stated; three slips (the
  parenthetical after Theorem W; the integer P of the wall representation is 9(a + q⁰c)/3^i; the class gloss). Its
  own code (`checkB/`): Computation T re-implemented, same 17 + 78 classes; an exact scan of every residue of the
  certificate at three bases, 0 unlisted residues reaching ½ (nearest excluded pair (5; 86), 2.2·10⁻⁴ below the
  threshold); Theorem W at the edge of its hypothesis on 175 digits (largest run/bound 0.9855); exact ends on six
  bases, no digit outside 𝒦₉ with an end ≥ E. Not checked: the cited inputs, the probe sieve and Computation R
  beyond five bases, the kill test, §§8–10. Against the first check: no disagreement.
- **Third reading** (2026-12-15, `PUSH24/XII9/CHECK-C.md`; recorded by the director): Theorem W, Proposition A,
  Theorem 4 and Corollary 5 hold as stated; no gap, no slip; Computation T recomputed. Label: checked three times.

## C12.11 Conjecture 12 for b − 1 prime and b ≥ 2²⁴ proved in Lean 4 and audited (`F12.conj12_prime`); Theorem P's exact computation extended to 2²⁴ − 2 (2026-12-14 06:56–09:40 UTC; ivory and eventeo; `F12/`, `PUSH24/XII7/`)

**Part 1: Lean.**

```lean
theorem conj12_prime : ∀ b n u v a c : ℕ, 16777216 ≤ b → Nat.Prime (b - 1) → 1 ≤ u → 1 ≤ v →
    a ≠ c → a ≠ 0 → a < b → c < b →
    Nat.digits b n = List.replicate v c ++ List.replicate u a → ¬ Niceness.Nice b n
```

- **What it is** (`F12/conj12p/AUDIT.md`, comparison (i)): exactly `Niceness.conj12` restricted to bases b ≥ 2²⁴
  with b − 1 prime; a corollary in the literal shape of `conj12` with the two extra hypotheses
  (`audit_conj12_large_prime`) compiles. Axioms `propext`, `Classical.choice`, `Quot.sound`; the statement mentions
  only Lean core, Mathlib (`Nat.Prime`, `Nat.digits`) and his `Niceness.Nice`. Package `conj12p`, library `F12`, ten
  modules (Defs, Digits, Forms, Bridge, Trig, Split, Expsum, Cert, Endgame, Main), 3,147 lines (mirror), 89
  statements.
- **Method:** the two-run number is reduced to its two ends by digit formulas proved in Lean (no C12 input); the
  certificate uses an explicit cosine polynomial (`Psi`, closed form by telescoping) as minorant instead of Poisson
  summation; the Fejér-weighted incomplete quadratic sums are bounded by Cauchy–Schwarz and one orthogonality
  relation, with no complete Gauss sum (`F12/BLUEPRINT-F12.md` §6, departures D-1 to D-10).
- **How it was made** (PLAN State lines): line opened 06:56 UTC; design `BLUEPRINT-F12.md` done 08:28 (no kill
  criterion met; `blueprint_check.py`: 29 groups, 0 failures), accepted 08:37; skeleton (89 statements, 82 with
  `sorry`) 08:37; six legs (BRIDGE, CERT, EXPSUM, TRIG, DIGITS, ENDGAME) handed in 08:53–09:23, 14–30 minutes each;
  all in 09:25 (integration `ab57825`); audit 09:24–09:40. No statement of the design changed, no hypothesis added.
- **Audit** (an independent agent; evidence `F12/conj12p/audit/`): **passes.** Mirror = `ab57825` byte for
  byte (15 files, sha256 in `F12/conj12p/audit/mirror-sha256.txt`); rebuilt on a separate checkout, every module exit 0, no
  `sorry`; pinned dependencies verified (conjectures repository at `7eb2feab…`, clean; `Basic.lean`,
  `Statements.lean` byte-identical to the reference copies); forbidden-token hits all harmless (one `by decide` on
  a closed fact, `autoImplicit = false`, three `noncomputable def`s); 835 constants, none outside `F12.`; no package
  definition enters the statement. Nothing vacuous: hypotheses satisfiable at b = 16,777,260 by an n that passes
  the length and digit-sum conditions. Comparisons: (i) conj12 restricted, as above; (ii) the literal reading;
  (iii) against Theorem P **weaker** by design (threshold 2²⁴ against 14,287,922; the ends statement "J, K < m/10"
  is not stated in Lean; the consequence is equivalent on the common range). Not checked: the written proofs, the
  range 6,880,923 ≤ m < 2²⁴ − 1 outside Lean, the claim that a ≠ c is unused, whether nice numbers exist at all in
  bases ≥ 2²⁴.
- **Limits:** not his `conj12` (that is for every base); Lean threshold 2²⁴, above the written 14,287,922 by design;
  "both ends shorter than m/10" is not a Lean statement; the written proofs' other parts are not in Lean.

**Part 2: the exact computation of `PUSH24/XII7` §4 extended to 2²⁴ − 2** (`PUSH24/XII7/NOTES.md`, last section;
08:39–08:48 UTC on eventeo): `gap.py` on the 150,299 primes 14,287,922 ≤ m ≤ 2²⁴ − 2 (two halves, 323 s and 337 s):
3,909,158 digits (x³ ≡ τ, 1 ≤ |τ| ≤ 12, x ∉ {1, m − 1}), a collision in both ends for each, none undecided
(`gap_14287922_16777214.out`). Verified by separate code (`ext24/`): own sieve (150,299 primes, first 14,287,961,
last 16,777,213), per-block prime and digit counts exact; `ends.c` (direct division) agrees with the probe on all
6,682 digits of the primes 1,000–3,000 and finds a collision in both ends for 200 random (m, x) of the new range,
each re-checked by closed forms, 0 failures. So Theorem P's finite part covers every prime 6,880,923 ≤ m ≤
16,777,214; the digits 1 and m − 1 there rest on the written Lemma X.

**State for prime m = b − 1:** b ≥ 2²⁴: Lean, audited. 6,880,923 ≤ m ≤ 2²⁴ − 2: written proof checked once, with an
exact computation. m ≤ 1,000,000: exact computation (every base). **Still not covered: the primes 1,000,000 < m <
6,880,923** (a computation, planned). "Every base with b − 1 prime" is not yet claimed.

## C12.10 Conjecture 12: Theorem 3, the middle theorem for m = G·M (G ∈ {3, 8, 9}, M prime), written and checked once (twice since 2026-12-14 17:29 UTC); it closes no base above 10⁶ (2026-12-14 05:44–07:20 UTC; ivory and eventeo; `PUSH24/XII8/`)

- **Statement** (`PROOF.md`, wording of `CHECK.md`): m = b − 1 = G·M, M prime (M > 3), n = [a]^u [c]^v, u + v = L,
  w = min(u, v), a ≠ c in 𝒦_G(m): G = 3: gcd(x², m) = 3, x³ ≡ ±9 (mod 3m); G = 8: gcd(x², m) = 4, x³ ≡ ±8 or ±24
  (mod 4m); G = 9: gcd(x², m) = 9, 2x³ ≡ ±27 (mod 9m). Not nice (a square digit of the longer end repeats or meets a
  digit of a designated middle cube segment) when (a) a + c ≠ m, w ≥ 7m/100, M > 343,543 / 48,313 / 38,183
  (G = 3 / 8 / 9); (b) a + c = m and G = 3, w ≥ 7m/100, m ≥ 1,101,000; G = 8, τ(a) = ±24, w ≥ 7m/100, m ≥ 447,000;
  G = 9, w ≥ 0.0885·m, m ≥ 949,000. (G = 4 is proved the same way and is redundant.) Not covered: G = 8, a + c = m,
  τ = ±8 (F–F, Theorem M2).
- **Method:** XII7's certificate moved to the middle of the word: middle cube segments are quadratic phases
  (Lemmas 1–3) whose resonant frequencies jM give exact Fejér kernels |U(jM)| = D_T(jX/(Gm)), the rest Gauss sums
  modulo M with d = G (Corollary 4′); generic pairs by Lemma A above 121,024 / 5,903,326 / 725,355 and a resonance
  table (`restab.c`) over every prime below; a + c = m by a rigorous grid supremum (`thresh.py`, Lemma 8).
- **Finding:** the g = 4 end-passing pairs with m/4 prime (20,686 of 24,235 in C12.9) have both digits even and
  v₂(m) = 2, so XII2 Lemma 5 (2-adic) already excludes them; the live g = 4 bases are m = 8M.
- **Finite range:** the unmodified XII6 `bridge` on every b = 3M + 1 with 10⁶ ≤ 3M < 1,101,000 (2,638 bases):
  12 end-passing pairs, 3 words through the congruence, none nice (`gapG3.*.out`, not published: raw per-base output;
  regenerated by `gap_run.sh` from the base lists `gapG3.*.txt`).
- **Exact consequence:** for every prime M > 3, no nice two-run word has both digits in the class when m = 9M (any split); for m = 3M and m = 8M a nice word with both digits in the class needs one run longer than L − 7m/100 (about 0.13·m), or, for 8M, is a pair a + c = m with τ = ±8, which Theorem M2 closes. It closes no base above 10⁶: words with a digit outside the classes (including mixed pairs), unbalanced splits for G = 3 and 8, and every other cofactor remain.
- **Check** (`CHECK.md`, an independent agent, 06:49–07:19 UTC, code `check2/`): **no ERROR**. Resonance table
  recomputed in full by own code: 659,884 primes, 24,061,808 pairs, identical. Grid supremum by a sharper rigorous
  bound: 0.4994 / 0.4932 / 0.4995 (all < ½). Class completeness by brute force on 3,039 primes. 337 of the 2,638
  gap bases re-run: byte-identical. Direct test on 1,300 fresh bases, 7,980 words in scope: Φ < ½ and a collision
  in each. Two GAPs: Lemma 8's "nonincreasing in m₀" unproved (unused; removed from `PROOF.md` at 07:20 UTC,
  checked version kept as `PROOF-v1.md`); the external inputs (marked correctly in the text). Four SLIPs, none
  affecting the statement. Not re-proved: XII5 Lemmas 3–5 and 7, the run to 10⁶, Theorem M2.
- **Verdict.** Written proof, checked once. It closes the balanced class pairs (all class pairs for G = 9) and no
  base above 10⁶. Conjecture 12 is not settled.
- **Second independent check (2026-12-14, `PUSH24/XII8/CHECK-B.md`, 16:57–17:29 UTC; written before the first report
  was read):** no error; the same theorem as the first check. One harmless gap: the resonance table and the grid
  bound are computed in double precision without certified error bounds (smallest margins about 10⁻⁶ and 3·10⁻⁵,
  against rounding of about 10⁻¹⁵); slips S1–S5 (wording and hypotheses left implicit). Its own tests (`checkB/`):
  exact digit routines against big integers (18,425 digits, 0 mismatches), the resonance table recomputed on 52
  primes (largest deviation 4.8·10⁻¹⁴), the grid bound re-implemented (0.49957, 0.49562, 0.49970 < ½), and the
  conclusion on fresh bases: about 175,700 (word, split) instances, including every admissible split at three edge
  primes, each with a witness confirmed by an exact digit routine and Φ < ½. Not checked: Theorem M2, the exact
  runs, three bases cut by a time limit, the table over its full range. Against the first check: no disagreement of
  substance.
- **Third reading** (2026-12-15, `PUSH24/XII8/CHECK-C.md`): proved as stated, no new gap; one new slip (Lemma 7 needs
  M > 5; harmless, noted at the top of `PROOF.md`). It also finds that **Theorem 2 holds for any cofactor G ≥ 1 and
  does not need M ∤ G**, correcting both earlier reports (ℓ = m/gcd(h, m) has M | ℓ for any v_M(m) ≥ 1; d = G whenever
  G | X and M ∤ X). Label: checked three times.

## C6C.1 Conjecture 6, constructive form at b = 2ᵏ: aligned parabolas reach 3/4 only for Mersenne-prime 2ᵏ − 1, and only as fluctuations; fails by the fixed rule (2026-12-13 16:15–17:19 and 2026-12-14 05:47–06:45 UTC; ivory and eventeo; `VIC2/`)

- **Question and rule** (`SKETCH.md`, fixed in advance): a family with a stated polynomial rule giving ≥ 0.75·b
  distinct digit values of n², n³ (n ∈ I_b) at every k in 9…14 with 4 ∤ k "works"; no family above 0.70·b at
  k = 10–12 with a flat or falling trend "fails"; anything else "open". All counts exact (big integers).
- **Families** (`NOTES.md` §1–6): G0 hill-climb, G2 constant runs, G3 small cube coefficient, and the "parab"
  family (G4–G9): for prime p = 2ᵏ − 1, n = H·b^E + (b^E − 1)/p + t, E = L − 2, t (mod p²) solved so the three cube
  gap strings (parabolas) share one vertex value; square digits form two intervals, cube strings separated by
  residues against non-residues (p ≡ 7 mod 8).
- **Best D/b per k** (§7): k = 5 0.7500, 7 0.7344, 9 0.7188, 10 0.7061, 11 0.6943, 12 none (I_b empty), **13
  0.7542**, 14 0.6796, **17 0.7517**, 19 0.7439 (245 candidates). Parab screen means 0.650–0.655 (sd 0.06); square-ok
  means 0.734–0.737.
- **Why it does not extend** (measured, with a heuristic): cube digits lose λ ≈ 0.039–0.06 (typical 0.048) to
  carry collisions (conic points X²/2 + Y² = ±1, X² − X′² = ±2), so D/b ≈ 0.742–0.746 in mean; 3/4 in mean needs
  λ ≤ 0.028, and carry-aware placement (round 4) does not lower λ below ≈ 0.04. Winners sit 0.008–0.012·b below the
  independent S∩C count, inside the O(√p·log p) Weil/Weyl error. Composite p (k = 9, 10, 11, 14): squaring is
  2^ω-to-one and the residue separation is lost; cube strings lose 10–33 %; transplant 0.626–0.699, below the
  one-run baseline.
- **Verdict** (§8): **fails** (composite k: 0.719, 0.706, 0.694, 0.680, falling; read strictly by its letter the
  rule gives "open" because of one value 0.706 at k = 10, from the December repdigit-type family). Nothing proved;
  `conj6constructive` stays open. A proof for Mersenne k would need a count of the cube carry collisions with
  λ ≤ 0.028, or an S∩C deficit ≈ 0.01·b that the Weil bound excludes asymptotically.

## C12.9 Conjecture 12 verified in every base ≤ 1,000,000: the second program run over 100,001–1,000,000 (2026-12-13 14:45 – 2026-12-14 05:07 UTC; a second machine; `PUSH24/XII6/run1e6/`, `PUSH24/XII6/RUN-1E6.md`)

- **Run** (measured: exact computation): `bridge.c` (XII6, validated in C12.7), every base b ∈ [100,001, 1,000,001)
  with b mod 5 ≠ 1 (720,000 bases; b ≡ 1 mod 5 has no nice number at all), 360 cost-balanced pieces on six processes,
  about 14 hours (`pieces.txt`, `piece.sh`, `driver.sh`); all 360 pieces rc = 0.
- **Verification** (`merge_check.py 100001 1000001`, `PUSH24/XII6/run1e6/MERGE.txt`, exit 0): every piece ends with its `DONE`
  line, one `S` line per base, every FNV-1a checksum recomputes. **Bases 720,000; pass-2 bases 32,380; end-passing
  pairs 24,235; words through the congruence 578 (`words.txt`, all "not"); NICE words: 0; VERIFIED.**
- **Classes of the end-passing pairs** (`PUSH24/XII6/run1e6/pairs_classes.txt`, CLS4 convention; q = 2 classes printed with large τ):
  23,979 pairs with both digits g = 4, τ ∈ {±8, ±16, ±24} (largest cells (−8, −8) 6,900, (8, −8) 3,778, (−8, 8)
  3,629; no τ = ±32); 148 with both digits g = 3, τ = ±9; 108 with both digits g = 9, 2x³ ≡ ±27 (q = 2, singletons and
  pairs in the table). Nothing else.
- **Not published:** the 360 raw per-base files `b_*.out` (91 MB) and `progress.txt`; `RUN-1E6.md` has the commands
  that regenerate them. `pairs.txt` (0.8 MB) is published.
- **Verdict.** Conjecture 12 holds in every base ≤ 1,000,000: to 100,000 by two independent programs (C12.1, C12.7),
  from 100,001 to 1,000,000 by the second program only, run once. For prime b − 1 the uncovered range is now
  1,000,000 < b − 1 < 6,880,923 (Theorem P above it).
- **Addendum** (2026-12-15, C12.27): an independent program ran 5,309 of these bases (every base 100,000–105,999,
  the 419 bases ≤ 10⁶ with b − 1 11-smooth and prime to 5, 100 random bases): none nice, in agreement with this run.
  The rest of 100,001–1,000,000 rests on this run alone.
- **Correction** (2026-12-20 03:39 UTC): the run covered every base 100,002 … 1,000,000 with b mod 5 ≠ 1 (720,000 bases); the bases
  b ≡ 1 (mod 5) are settled by Proposition V (`F12S/AUDIT-STATEMENTS.md`).

## C12.8 Conjecture 12: Theorem P, no nice two-run root in any base with b − 1 a prime ≥ 6,880,923, written with an exact computation and checked once (twice since 2026-12-15, second check below); the primes 100,001 < b − 1 < 6,880,923 are not covered (2026-12-13 14:47–16:41 UTC; ivory; `PUSH24/XII7/`)

- **Theorem P** (`PROOF.md`; `check.py` exit 0, 46 s): for prime m ≥ 6,880,923 every digit 1 ≤ x ≤ m − 1 has
  J(x), K(x) < m/10, so base m + 1 has no nice two-run number (§3.7 handles the digits 0 and m). Analytic for
  m ≥ B_P = 14,287,922: Theorem 1 (the XII5 certificate with the frequencies in Mℤ summed exactly by Poisson
  summation, m = G·M), Corollary P1 (prime m: D_T(X/m)·|P₁||Q₁| ≥ κ(m, T)), Lemma H (half-sample bound), Lemmas S,
  D, Z (x ≡ ±1), X (digits 1, m − 1: J ≤ 1, K = 7).
- **Computation G2** (`gap.py`, `lib7.probe_fast`; `gap_6880923_14287922.out`): every prime 6,880,923 ≤ m <
  14,287,922 (458,509) and every digit with x³ ≡ τ, 1 ≤ |τ| ≤ 12, x ∉ {1, m − 1} (11,917,354): a square–cube collision
  exhibited inside both windows of length ⌈m/10⌉; none undecided; at most 6,762 cube positions for one digit.
  Lemma G1 (= XII5's Corollary P′ at α = 1/10) leaves |τ| ≤ 10.
- **Measured, not proved** (`SKETCH.md`, `check.out` M; exhaustive to b = 30,001): for m/g prime, long ends occur by
  coset separation modulo g, the end stays below min(1/g, (g − 2q)/|τ|)·m + 0.0144·m for b ≥ 10⁴, and the
  end-passing pairs (b ≥ 3,000) are 1,301 with g = 4, τ ∈ {±8, ±16, ±24, ±32}, 14 with (g; q; τ) = (3; 1; ±9), 3 with
  (9; 2; ±27). The middle of the word (`mid.py`, NOTES §4): a plan with data, not proved. Lemma R proved, not applied.
- **Check** (`CHECK.md`, an independent agent, 16:26–16:41 UTC, code `check2/`): **no ERROR, no substantive
  GAP**; Theorem 1, P1, H, S, V, D, Z, X, Theorem P (analytic and computational part) and §3.7 hold; B_P recomputed at
  50 digits (identical; (C3) binds with margin 1.5·10⁻⁸, fails at B_P − 1); monotonicity on 19,197 grid points, 0
  violations. Computation: exact; complete (own sieve: 458,509 primes; 371 contiguous blocks; 11,917,354 digits
  confirmed by Euler's criterion for every block); independent re-implementation (own digit forms, Cantor–Zassenhaus
  roots) line by line on nine whole blocks and on 2 × (2,000 + 100) primes, 108,882 digits, 0 undecided; XII6's
  `bridge.c` at ten primes in and just above the range: no digit with an end ≥ 3m/40. Slips and remarks, none
  affecting the result: Lemma G1 already holds from 5,507,972; B_P's margin is tiny; the probe's K ≥ 7 convention;
  an unreached fallback in `gap.py`. Not checked: the XII5 inputs and [C12] (checked before), §5 and the g ≥ 2 data,
  Lemma R numerically, cube roots of every prime by its own code.
- **Verdict.** For b − 1 prime: conjecture 12 holds for b − 1 ≥ 6,880,923 (written proof, checked once, with an
  exact computation) and for b ≤ 100,000 (C12); the primes 100,001 < b − 1 < 6,880,923 are not covered, so it is
  not established for every base with b − 1 prime. For b − 1 = g·M (g ≥ 2) the classes are named, the sharp end law
  is measured only; composite b − 1 without a large prime factor: nothing. Conjecture 12 is not settled.
- **Second reading** (2026-12-15, `PUSH24/XII7/CHECK-B.md`; the referee's returned text, recorded by the director):
  Theorem 1, Corollary P1 and Theorem P proved as stated; no gap, no slip. Label: checked twice.

## C12.7 Conjecture 12: a second, compiled program for the computation, validated, and the measured cost of the bridge (2026-12-13 14:07–14:45 UTC; ivory; `PUSH24/XII6/`)

- **Program** (`bridge.c`, one file, `cc -O2`, libc only; `NOTES.md`, `SKETCH.md`): per base, pass 1 sieves every
  digit at cut ⌈L/2⌉ on both ends, discarding a digit only on an exhibited collision (square–cube via the inverse of
  the square progression, or square–square by its period); survivors get exact ends from the definitional
  recurrences (`__int128`); pass 2 re-sieves the other side at L − (largest end) when needed (5–9 % of bases); every
  end-passing pair, every word through the digit-sum congruence and an exact full-digit check of n², n³.
  `merge_check.py` recomputes every checksum.
- **Validation** (`val/`; every comparison byte for byte): closed-form digits vs definitional recurrences, 0
  mismatches in 2.7·10⁷ values (bases to 2²⁵); sieve soundness, 0 false discards (every digit of every base 101–3,000
  at four cuts, and sample bases to 199,999); `E` lines vs XII5's exhaustive enumeration, every base 101–30,001,
  identical (34,811 lines); production run vs brute force (exact ends of every digit), every base 101–4,200 and 9
  sample bases, identical; words vs C12's CAND lines: every base 101–100,000, **all 11,470 words identical, none
  nice**; word check vs Python big integers, 298 random words, 0 mismatches. The two programs share only the
  definitions of J, K and the congruence: **the range to 100,000 now rests on two independent implementations.**
  Addendum (2026-12-15, C12.27): a further independent implementation, validated by brute force on bases 2–116 and
  candidate by candidate on 7–115, agrees with `bridge.c` on 5,309 bases above 10⁵ (none nice; low-end diagnostics
  identical where defined alike).
- **Timing** (development host, AMD EPYC-Rome 2.5 GHz, shared, one thread): per-base cost k·b with k = 2.82, 2.87,
  3.03·10⁻⁷ s at 10⁵, 10⁶, 8·10⁶ (contiguous blocks): **exponent 1.017 per base**, constant work per digit (≈ 1/α
  probes). **Estimate: about 31 core-hours for 10⁵…10⁶, about 2,100 for 10⁵…8·10⁶ (2,040 to B₁ = 7,940,196 from
  10⁶), ±20 %, extrapolated from timed blocks**; an M4-class core is about 3× faster (earlier measurement, not
  re-measured). Optimisations 2.1–2.6× over the first version (`bridge_v1.c`).
- **Verdict.** A second, validated implementation of the C12 search; the bridge to 8·10⁶ is affordable. It proves
  nothing above the bases it has run; for every base it is needed with C12.6 and the closing of every named class.

## C12.6 Conjecture 12: Theorem C, an effective classification of long ends, written and checked once; conjecture 12 is not settled (2026-12-12 19:33 UTC – 2026-12-13 14:49 UTC; ivory; `PUSH24/XII5/`, `ADVISOR/2026-12-12-c12-round3.md`)

- **Consultation** (`ADVISOR/2026-12-12-c12-round3.md`): an outside model, two turns, $1.55: an inverse lemma
  (median split, minorant sinc²(2z)/(1 − 4z²), Gauss expansion) with threshold ≈ 7.95·10⁶ at α = 3/40; its parts
  tested (`ADVISOR/2026-12-12-c12-round3-tests/`); its worked composite example wrong as stated (cutoff 225 fails,
  500 holds). Its conclusion: no version of the method reaches 10⁶ without a saving against √m/T for prime m.
- **Theorem C** (`PUSH24/XII5/PROOF.md`, written; `check.py` exit 0): for α ∈ {1/8, 1/10, 3/40, 1/14, 1/20, 1/30}
  and m ≥ B₁(α) (1,016,260; 2,496,644; **7,940,196**; 9,660,004; 40,450,084; 205,636,324), a digit with J or K ≥ αm
  satisfies q·x³ ≡ τ (mod m), with r | m/d, r < R(α), q < 2e₀r (or 4e₀r), 0 < |τ| ≤ H(α)·e₀·r^{3/4} (doubled for
  even r), d | τ, τ ≢ 0 (mod m); at 3/40 R = 11,174, H = 87.32. **Corollary P** (m/g prime): r = 1, q < 2g,
  |τ| ≤ H·g; prime m: x³ ≡ τ, 0 < |τ| ≤ 87. **Corollary P′**: prime m ≥ 22,026,351: |τ| ≤ 13 (α = 3/40); prime
  m ≥ 6,880,923: |τ| ≤ 10 (α = 1/10). **Corollary E**: for m ≥ 7,940,196 an end-passing pair has both digits in
  𝒞(3/40), or one digit with an end ≥ m/8 in 𝒞(1/8); the longer end's digit is in 𝒞(1/10). **Composite m:** no
  small uniform list (q < 1,206,684, |τ| ≤ 5.13·10⁶ at 3/40); Proposition D is a per-m divisor-cover sieve.
  Changes against the consultation: low position 1 excluded (a carry when b | x²); H by arcsin (87.3, not 138);
  B₁ with a monotonicity proof (+324 at 3/40); composite example corrected.
- **Enumeration** (`enum_101_30001.out`, every digit with an end ≥ ⌈3m/40⌉, every base 101–30,001): 34,811 digits;
  the strict r = 1 form fails last at m = 1,685; no prime m with such an end from 3,000 to 30,000; **ends above m/8
  occur** (0.144m at m = 1,101, 0.131m at 3,678, 0.1257m at 10,072 for x = m − 2), so the roadmap's "every end is at
  most m/8" is false at these sizes.
- **Check** (`PUSH24/XII5/CHECK.md`, an independent agent, 2026-12-13 14:07–14:47 UTC, code `check2/`): **no
  ERROR, no GAP**; Theorem C, Corollaries P, P′, E signed as written for α ∈ {1/8, 1/10, 3/40, 1/14}; **two SLIPs**,
  both for α < 1/14 (d ≤ 27 cited for every α; at 1/20 and 1/30 "τ ≢ 0 (mod m)" was not proved in the even-r case).
  Repaired after the check in `PROOF.md` (v1 kept as `PROOF-v1.md`): d ≤ D(α), τ ≢ 0 from m > 8d², range stated as
  the six tabled α with B₁ > 8D² and G² < B₁ checked (author's test H4; the repair not re-read by the checker).
  Experiments: every constant reproduced (B₁, R, H for all six α; P′ thresholds); 1,835,377 digits vs the digit
  formulas, 0 mismatches; enumeration m = 100…6,000 identical to the author's (30,806 rows); prime m have no end ≥
  3m/40 above m = 1,423 (≈ 5,600× below B₁(3/40)); full bases m = 100,003, 1,016,263, 1,016,284, 7,940,197,
  7,940,204, 7,940,223 and others: no counterexample (x = m − 2 has K = m/8 + 6.5 at 1,016,284 and 7,940,204). Not
  checked: §7's composite example and survey, Proposition D numerically, §8's closure table, Theorem C for composite
  m with r > 1 at α = 1/10, 1/8 (vacuous in every tested base), no base between 10⁵ and 10⁶ except 100,003, none above
  8·10⁶.
- **Verdict.** Above 7,940,196 the long ends are classified; the list is short for m/g prime and not for composite m.
  The classes are named, not closed (only F–F, G3–G3 outside its core and G3–F outside m = 3·2^f are). Conjecture 12
  is not settled; a complete proof is not in sight with the present lemmas.
- **Second reading** (2026-12-15, `PUSH24/XII5/CHECK-B.md`; the referee's returned text, recorded by the director):
  Theorem C and Corollaries P, P′, E proved, with the gaps filled (the P′ monotonicity step needs 2M̄ > 1 + 2/b);
  slips: H(1/14), H(1/20) tabled rounded down (now 93.97, 160.61; no corollary uses them), Lemma 2 cosmetic at
  E = 7, 8. Corrected in `PROOF.md` with a dated note. Label: checked twice.

## C12.5 Conjecture 12, round four: Theorem MixGF (mixed pairs G3–F) checked once, and a roadmap; conjecture 12 is not settled (2026-12-12 19:04–19:25 UTC; ivory; `PUSH24/XII2/PROOF4.md`, `ROADMAP4.md`)

- **Theorem MixGF** (`PUSH24/XII2/PROOF4.md`, `check4.py` exit 0): with 12 | m and 9 ∤ m, a nice two-run word with one
  digit in G3(m) and the other in F(m), in either order, needs m = 3·2^f (above 100,001: b = 196,609, 393,217,
  786,433, …). Rests on Lemma F3 (walls of F digits when 3 | m), G3W, T3, Q3 and the C12 computation.
- **Roadmap** (`PUSH24/XII2/ROADMAP4.md`): a complete proof on this route needs the reduction (proved), the computation
  to 10⁵ (done), a classification of long ends into an explicit finite list of slow classes beyond an explicit base
  (open; the list is only observed complete; the C12 candidates at b = 14,644 and 99,532 are pairs with
  gcd(x², m) = 9 and 2x³ ≡ −27, a class not listed before; the wall lemmas cannot give the classification), each
  family closed, and a bridging computation (cost about b^2.5: about 850 core-hours to 10⁶).
- **Check** (`PUSH24/XII2/CHECK4.md`, an independent agent, 19:12–19:25 UTC, code `check4b/`): Theorem MixGF **sound
  given the C12 computation; no ERROR, no GAP; one SLIP** in a helper script (`lib4.py` cites Lemma W rows for t = ±2
  F digits, not proved there; the census with Lemma F3 alone closes the same bases). Census re-run on all 50,000
  bases 100,001 < b ≤ 10⁶ with 12 | m, 9 ∤ m: 49,997 closed, 3 open (196,609, 393,217, 786,433), with no end-passing
  mixed pair there (largest end 0.0998m, 0.107m, 0.028m against L = 0.2m). The roadmap's three claims confirmed:
  (i) the q = 2, g = 9 class at 14,644 and 99,532 (the only end-passing pairs above 10⁴ in eight sampled bases, both
  outside the named families; pairs searched among the 300 digits with the largest J per base); (ii) the wall method
  as it stands cannot give the classification (an assessment of the tools, not an impossibility theorem); (iii) the
  cost scaling b^1.5 per base, b^2.5 in all. Not checked: G3W(c) and T3 by experiment; mixed pairs above 1,253 by
  actual words except at the three open bases; pairs outside the 300 largest-J digits.
- **Verdict.** One mixed pair closed outside m = 3·2^f. Not in Lean. Conjecture 12 is not settled; a complete proof is
  not in sight with the present lemmas.
- **Second reading** (2026-12-15, `PUSH24/XII2/READING-B-M4.md`; the referee's returned text, recorded by the director;
  no comparison with `CHECK4.md`): MixGF proved as stated, no gap; one slip (the step w ≤ 6.001/H needs M₃ ≥ 2,000;
  corrected in `PROOF4.md`, nothing downstream changes). Label: checked twice.

## C5.4 Conjecture 5 proved in Lean 4 against the conjectures' own statement and audited: `Conj5.conj5_holds : Niceness.conj5`, b₀ = 4096 (2026-12-12 12:47–17:45 UTC; eventeo; `F5/`)

- **What** (in the audit's words, `F5/conj5/AUDIT.md`). `theorem Conj5.conj5_holds : Niceness.conj5`, the statement
  imported unchanged from the pinned dependency `7eb2feab5b3d1cc61ca5d67cc75c25ead954cc6c` (byte-identical to an
  independent clone of the upstream repository), on `propext`, `Classical.choice`, `Quot.sound` only. In plain
  mathematics: for every b ≥ 4096 there is K(b) such that for every k ≥ K(b) with `KFeasible b k` some n has every digit
  0, …, b − 1 exactly k times in the base-b digits of n² and n³ together (no leading zeros, concatenated). No hypothesis
  on the primality of b − 1 or the parity of b. K(b) = `KK b` is an explicit definition containing `Classical.epsilon`
  choices: definite, not computable. `conj5_holds = ⟨4096, theoremA⟩`. Package `conj5` (library `Conj5`, 15 modules,
  14,938 lines, on `knice`).
- **b₀.** 4096 in Lean (the interior condition IC(b) is proved in Lean only for b ≥ 4096, by a crude chain), 216 in the
  written proof of C5.3. The range 216–4095, Theorem B and Theorem C below 4096 are in writing only.
- **Design** `F5/BLUEPRINT-F5.md` (one designer, 12:47–13:46 UTC; `blueprintF5_check.py` 66 checks, 246,808
  instances, 0 failures; every statement compiles in a scratch package): nothing in the written proof found false;
  departures: zero-coefficient sites in the count formula, the switch lemma as a local criterion by summation by
  parts, the root as a multivariate polynomial, IC from b ≥ 4096. Skeleton S0 13:53 UTC (14 modules, 93 `sorry`).
- **Legs** (13, on eventeo, 14:12–17:30 UTC): ARITH (14:12), COSETS (14:20), HIGH (14:23), DESIGN (14:24), SITES
  (14:29), STRINGS (14:51), MACRO (15:05, 6 of 7; `upF_lift` false as restated), FIX1 (15:15, erratum E1 applied),
  SWITCH (15:31, new module `SwitchAux`), COMPARE and SOLVE+MAIN (15:47), FORMAL (16:21), EXPAND (16:51, erratum E2),
  AFFINE (17:30: no `sorry` left; integration head `e9cebd4`).
- **Errata** (`F5/ERRATA.md`): three statements of the design false as restated and repaired: E1 `upF_lift` (an
  unbounded lift with a truncated natural difference; now with the hypothesis `hL`); E2 `siteList_ok` and
  `topSite_mem` (the separation allowed equal sums of distinct offset multisets, and A_top = 0; `RootOk` now carries the
  chamber, `topSite_mem` assumes 1 ≤ A_top). In each case the written proof states the correct condition; the errors
  were in the formal restatement only.
- **Audit** (a fresh agent, build 17:31–17:40, report 17:45 UTC; evidence `F5/conj5/audit/`): the theorem's type is
  literally `Niceness.conj5` through the upstream definitions; the dependency byte-identical to an independent clone;
  mirror = integration head by sha256; build exit 0, 18,342 jobs, 0 `sorry`; `Check.lean` 79 lines, standard axioms;
  an own axiom walk over all 4,204 package constants reaches exactly the three standard axioms; no forbidden construct
  (three `irreducible_def`, compiler auxiliaries: harmless); not vacuous (`KFeasible b (10j)` for every b ≥ 4096, hence
  k-nice numbers for arbitrarily large k; `¬ KFeasible 4096 1`); the errata's repairs checked in the package. **No ERROR,
  no GAP.** Not checked: the kernel, toolchain and Mathlib (trusted); whether the upstream Lean statement is the
  intended mathematics; the written proof and the blueprint.
- **Verdict.** Conjecture 5 is proved in Lean against the conjectures' own statement, with b₀ = 4096. No explicit
  k-nice number.

## C5.3 Conjecture 5 proved in writing by an explicit construction (`conj5` with b₀ = 216); three independent AI referee reports, no error; not formalised; not read by a human; no explicit k-nice number (2026-12-12 05:22–10:47 UTC; ivory; `PUSH24/V2/`, `ADVISOR/2026-12-12-conj5min.md`)

- **Label:** proved in writing; three independent AI referee reports, no error; not formalised; not read by a human;
  no explicit k-nice number is produced (the threshold K(b) is finite but astronomically large and not evaluated).
- **Consultation** (an outside model, two turns, 05:22–06:08 UTC, $1.76 printed plus one aborted call of unknown
  cost, at most about $0.75; tests `ADVISOR/2026-12-12-conj5min-tests/`). Asked for the minor-arc estimate (MIN) of
  C5.1, it proposed instead an explicit sparse rational root with prescribed square digits in periodic gaps, an
  exactly affine count map, and switches that correct the rounding (turn 1: prime b − 1; turn 2: every large base by
  lifted coefficients, an isolation certificate, a recipe for b = 32 with m = 6·10¹⁶ and more than 10²⁸ switches).
  Tested exactly: the orbit identity, the lattice of index b − 1, affineness in an offset, the column digits in
  interior columns, single switches at adequate separation, the lifted-column lemma on real roots in bases 10 and 7
  (120/120). Corrected: the interior condition holds for prime b − 1 ≥ 19, not only ≥ 101. On (MIN) itself: no
  estimate.
- **Kill test, Reduction B** (06:21–07:41 UTC, plan written before any run): the exact limiting count map at b = 32
  (prime branch) has full rank 31 for m ≥ 480 (rank drops at m = 60, 240 from coarse state strings); the affine
  solution approaches the nominal offsets like c/m (c ≈ 1,000–2,300) and enters the global valid region at
  m ≈ 5·10⁵; composite branch b = 26 full rank at m = 480–1,920; validated against real roots in base 8. **No kill
  criterion met.**
- **Proof** (`PUSH24/V2/PROOF.md`, one prover, 07:43–09:06 UTC; `check.py` 13/13 exact tests, never used as steps):
  Theorem C (every b ≥ 20 with the interior condition IC(b): there is K(b) such that every feasible k ≥ K(b) has a
  k-nice number), Proposition IC (b ≥ 216 by hand; b − 1 prime ≥ 19), Theorem A (`conj5` with b₀ = 216), Theorem B
  (b − 1 prime ≥ 19). IC fails exactly for b ∈ {21, 22, 23, 25, 27, 28, 29, 31, 33, 34, 35, 37, 40, 43, 46, 52, 58,
  64, 70} in [20, 400] (exact computation, not part of the proof), so b ≥ 71 is covered computer-assisted. Feasibility
  enters only through Theorem F (a), (b) of C5.1, proved in Lean (C5.2). Nine stated departures from the model's text.
- **Referee A** (`PUSH24/V2/CHECK-A.md`, 09:07–10:10 UTC, code `checkA/`): cold line-by-line reading, every lemma
  re-derived; **sound, no error**; two small gaps closed in two lines (positivity of n; consecutive sites in Lemma
  6.6); six slips. Would sign `conj5` with b₀ = 216 as the Lean file states it (quantifier order, every base ≥ 216,
  every feasible k, the unpadded word, n ∈ ℕ). Experiments: the count formula on 2,188 site expansions (262,026
  positions); structured roots on real integers in nine bases (up to 830,478 digits); one and two switches on real
  integers (a word of 91.8 million digits); IC exact for 20 ≤ b ≤ 400 (smallest margin 1.040 at b = 76 on
  [71, 400]). Not checked: Lemmas 7.4–7.6 and §9 at their real scale (reading only), IC for b > 400 by experiment,
  more than four switches, real integers with more than three offsets.
- **Referee B** (`PUSH24/V2/CHECK-B.md`, 09:07–10:29 UTC, code `checkB/`): built the construction stage by stage in
  eight bases; **no error, no gap in any stage it could build**. Real integers: count formula, roots (cubes up to
  4.3·10⁷ digits), bulk digits (3,579 square gaps, 13,851 cube gaps), affineness, chamber walls, one switch (cube
  1.06·10⁸ digits), lengths and residue; count formula only: one to four switches with Definition 6.1 literally;
  modelled only: Lemmas 7.4–7.6 at scale (at small m the solution is far outside the region, as the proof says).
  **No k-nice number can be produced by this method at any computable size** (base 6: about 3.6·10⁵ switches,
  log₁₀ T > 1.3·10⁶). Not checked: §§7–9 at real scale, Definition 6.1 on real integers, b = 20 for switches.
- **Referee C** (`PUSH24/V2/CHECK-C.md`, 10:28–10:47 UTC, code `checkC/`): §7 and §9 re-derived and evaluated in
  exact arithmetic at the proof's real m for b = 20, 24, 26, 30, 39, 49, 76, 216: non-singular; |t* − t⁰|∞/ρ between
  8.0·10⁻⁵ and 7.3·10⁻³ for b ≤ 76 and ≤ 0.0625 at b = 216 (needed < 1/2); ‖F − F^id‖₁ within the bound; the lift
  selection for composite b − 1 correct as written (mechanism exact, statistics by Monte Carlo, not instantiated at
  m ≈ 10⁴⁸⁺). **No error, no gap; two harmless slips** (§9 imposes the composite threshold for prime b − 1 too; §10's
  size estimate too small by a factor of order 10³·p², unused). Not checked: the boundary columns at real m (bounded
  as unknowns), the lift choice at scale, b = 216 by exact inversion, everything outside §7/§9.
- The repairs are applied to the text (the first version is kept as `PUSH24/V2/PROOF-v1.md`).
- **Verdict.** Conjecture 5 as stated (b₀ = 216) holds by a written proof that three independent AI referees found
  free of error. Not formalised; not read by a human; no explicit k-nice number. Open: bases below 20 and the 19
  failing bases ≤ 70; a Lean formalisation; an explicit witness; `MinorArcBound` in itself.

## C12.4 Conjecture 12, round three: Theorem M3 for the family G3 (g = 3, τ = ±9) and the g = 4 digits outside F(m), proved in writing and checked once; conjecture 12 is not settled (2026-12-12 08:15–09:06 UTC; ivory; `PUSH24/XII2/PROOF3.md`)

- **What** (`PUSH24/XII2/PROOF3.md` §1–§3; `check3.py` exit 0). Reflection walls for any τ (Lemmas P_τ, S_τ, E′_τ,
  W_τ); for G3(m) = {x = 3r : 0 < r < M, 3r³ ≡ ±1 (mod M)}, 3 ∥ m, M = m/3: the wall table G3W, run bounds W3,
  transverse walls T3, square factors Q3, and **Theorem M3**: a nice two-run word with both digits in G3 needs
  b > 100,001 and M ∈ 𝓔₃, the explicit set of M ≥ 33,334 where none of W3, T3, Q3 applies (in [33,334, 400,000):
  the 46,347 values P and 2P with P prime, and 102 others). For G4′ (gcd(x², m) = 4, x³ ≡ ±8, ±16, ±24, ±32, x ∉ F(m)):
  **G4′-5**, a pair in G4′ ∪ F not inside F needs v₂(m) odd ≥ 3; **Lemma H** (the digits m/2 ± 2); **G4′-H**, no nice
  word with high digit m/2 ± 2 and low digit m − 2, for v₂(m) even, for v₂(m) = 3 (M ≥ 526; C12 below), and for
  v₂(m) ≥ 5 when 3s′² ≤ 2M. Kill test (`KILLTEST3.md`): every base with 3 ∥ m to 60,000 (66 end-passing G3 pairs,
  all in 𝓔₃), G4′ and F to 30,000; no nice word.
- **Check** (`PUSH24/XII2/CHECK3.md`, an independent agent, 08:55–09:06 UTC, code `check3b/`): **all sound as written,
  no ERROR, no GAP; one SLIP in a measured sentence no proof uses** ("no end-passing word of the orientation (high
  m − 2, low m/2 ± 2) to b = 30,000": there are 75 such pairs at bases 17–1,253, none from 1,254 to 9,000), corrected
  in the check. Experiments: the run bounds against windows of distinct cube digits (worst ratio 0.9998, 0 failures);
  every base with 3 ∥ m to 75,000 (81 end-passing G3 pairs, all in 𝓔₃: 54 with M prime, 21 with M = 2·prime, the
  rest small; 0 nice); the 𝓔₃ census to 400,000 reproduced; G4′ ∪ F pairs to 9,000 (every digit-sum survivor with
  v₂(m) odd ≥ 3; 0 nice); Lemma H(d) on 2,867 words. Not checked: T3's window statement directly, Q3 by experiment,
  G3 beyond 75,000, G4′ beyond 9,000, the mixed G3–F sketch.
- **Verdict.** Open: the G3 core M ∈ {P, 2P} (the plane covering of Theorem M2 does not transfer: the slopes lie in
  ℤ[ω, ∛3], with only a P^(−1/3) covering); for G4′ a general wall table, the partners of m − 2 with τ = ±24, the other
  orientation, G4′-H with v₂(m) ≥ 5 and 3s′² > 2M; the mixed pairs G3–F, G3–G4′; g = 9 and g = 8; the effective
  long-end lemma. Not in Lean.
- **Second reading of Theorem M3** (2026-12-15, `PUSH24/XII2/READING-B-M3.md`): proved as stated, no gap; three slips,
  corrected in `PROOF3.md` with a dated note (the measured count 66 is right; `check3.out` double-counts two pairs from
  overlapping output files). Label for M3: checked twice; the G4′ part of this entry stays checked once.

## C5.2 Conjecture 5: Theorems F, V and the reduction R proved in Lean 4 and audited; conjecture 5 is not proved (2026-12-12 05:40–08:02 UTC; eventeo; `PUSH24/V/knice/`)

- **What** (in the audit's words, `PUSH24/V/knice/AUDIT.md` §3). Package `knice` (library `KNice5`, twelve modules,
  5,768 lines, on `ladder`), through the imported `KNice`, `KFeasible`, `word`, `len`, `conj5` at
  `7eb2feab5b3d1cc61ca5d67cc75c25ead954cc6c`:
  - **`feasible_iff`** (b ≥ 64) and **`feasible_iff_six`** (b ≥ 6): `KFeasible b k` ⟺ kb mod 5 ≠ 1 and not (b mod 4 = 3
    and k odd), every k. **`knice_feasible`**, **`len_sum_mod5`** for b ≥ 2. The criterion is false at exactly
    (b, k) = (2, 2), (2, 4), (2, 5), (4, 2), (5, 1) (the audit's test on 6,169 pairs).
  - **`theoremV`:** for R₀ ≥ 1, J ⊆ {0, …, b − 1} with #J = j, (⌊log₂ b⌋ + 5 + R₀ + 15⌈√j⌉)^447 ≤ b, b⁴ ≤ k and k
    feasible: some n has ℓ(n²) + ℓ(n³) = kb, n² + n³ ≡ k·b(b − 1)/2 (mod b − 1), N_c(n) = k for c ∈ J, and
    Σ_{c∉J}(N_c(n) − k)² < (46(b − 1)/R₀)². `theoremV_all` (J all digits) is vacuous (proved in the audit).
  - **`reductionR`:** under (⌊log₂ b⌋ + 17)^447 ≤ b, b⁴ ≤ k, k feasible and **`MinorArcBound b k`**, a k-nice number
    exists. **`conj5_of_minor`:** if `MinorArcBound b k` holds for all large b and all large feasible k, then
    `Niceness.conj5`. No constant of the environment has type `Niceness.conj5`.
  - **`MinorArcBound b k`:** there is m with (b − 1) | m and m > 2kb such that m^−(b−1)·Σ over the minor grid points a
    of |Σ_{n∈A} e(a·N(n)/m)| < (b − 1)|A|/(4(kb)^(b−1)); A = the roots with both necessary conditions, a minor = at
    ℓ²-distance > 1/4 from each of the b − 1 points (Jc/(b − 1))_c. The written (MIN) on a grid, with P₀ replaced by
    (kb)^−(b−1) (so slightly stronger).
- **Design** `PUSH24/V/BLUEPRINT-V.md` (from 05:40 UTC; check script 127,642 checks, 0 failed): no measure theory;
  finite kernels (a `TrigRep` comparison, a Jackson-type kernel with exact Parseval moments); Theorem R on a grid
  (ℤ/m)^(b−1) instead of the torus; Theorem F with an explicit residue for b ≥ 64. Legs on eventeo: P `ParamsV`, L
  `LocF` (to 07:08), K `Kernel`, `Jackson` (to 07:18), V `TheoremV` (to 07:39), R `Arcs`, `TheoremR` (to 07:40,
  integration head `81d175f`).
- **Audit** (a fresh agent, build 07:41–07:44, report 08:02 UTC; evidence `PUSH24/V/knice/audit/`): mirror = head by
  sha256; build exit 0, 18,353 jobs, no `sorry`; standard axioms for every listed theorem; no forbidden construct
  (one `irreducible_def`, small `decide`, decidability instances: harmless); nothing declared in `Niceness` except
  two auto-generated equation lemmas. Non-vacuity in Lean: the hypothesis of `theoremV` at b = 2^5562 with a
  feasible k = 2b⁴ and the instance with J = ∅. `MinorArcBound`: does not mention `KNice`; fails at every tiny
  instance computed (b = 3, 4, k ≤ 8; left/right 66–930), including ones with k-nice numbers, so it is sufficient,
  not necessary; judged a genuine open estimate. **No ERROR; two GAPs of wording:** the least b for `theoremV` with
  (R₀, j) = (1, 0) is 5567^447 ≈ 2^5561.88 (2^5562 is the least power of two); `theoremV` also assumes R₀ ≥ 1 and
  J ⊆ {0, …, b − 1}.
- **Verdict.** In Lean: the feasibility criterion, the bounded-defect theorem, and the reduction of `conj5` to the
  explicit hypothesis `MinorArcBound`, which is open. **Conjecture 5 is not proved.**

## LOW.3 The digit-sum local limit theorem in its ε-form for every base ≥ 2^28, 2^166, 2^848 (d = 2, 3, 4), thresholds discharged in Lean, audited; gap H1 of LOW.2 closed (2026-12-12 06:21–06:29 UTC; eventeo; `PUSH24/T/digitsum-low/DigitSumLow/HeadlineBest.lean`)

- **What** (`PUSH24/T/digitsum-low/AUDIT-HEADLINE.md`, section "HeadlineBest (gap H1)"; design `PUSH24/TH/DESIGN.md`
  §H1). Module `DigitSumLow/HeadlineBest` (115 lines; integration head `2e09b73`; nothing else changed).
  `dy_kbest`: for (d = 2, b ≥ 2^28), (d = 3, b ≥ 2^166), (d = 4, b ≥ 2^848) there is k ≥ 2 with (K_k) at stage 3, and the
  separate condition holds. `digit_sum_local_limit_pow2_best`, `digit_sum_local_limit_gaussian_pow2_best`: the ε-form
  and the Gaussian form for every natural b above the bound, every P ∈ ℤ[X] of degree d with positive leading
  coefficient and P ≥ 0 on ℕ, every C ≥ 0; conclusion types identical to LOW.2's corollaries.
- **Audit** (the same auditor, 06:21–06:29 UTC): the diff against `78ea8f6` is three files; mirror = head by sha256;
  build exit 0, 18,350 jobs; standard axioms; no forbidden construct; the numerals discharged by `norm_num` and
  `linarith` from `Real.log_two_lt_d9`; non-vacuity in Lean at b = 2^28 + 1, 3·2^166, 2^848 + 7 and the full ε-form at
  b = 2^28 + 1, P = 3X² + X + 5. Exact evaluation: 2^28, 2^166, 2^848 meet stage 3 at k = 40, 332, 1272; 2^27, 2^165,
  2^847 fail for every k ≥ 2 (limits 2^27.045, 2^165.366, 2^847.079; the auditor's argument, not a Lean statement);
  D₁ = 13399, 488655, 6339607 against 1119, 4383, 17055 at k = 4. **No ERROR, no GAP**; REMARKs: k is existential in
  `dy_kbest`; the minimality is not a Lean statement; with larger D the ε-form takes hold much later (no rate shows it).
- **Verdict.** In Lean the ε-form and the Gaussian form hold for every base ≥ 2^28, 2^166, 2^848 (degrees 2, 3, 4), the
  least powers of two stage 3 can reach at any k.

## C12.3 Conjecture 12: Theorem M2, the main slow family F(m) in every base, proved in writing and independently checked; conjecture 12 is not settled (2026-12-12 05:08–07:10 UTC; ivory; `PUSH24/XII2/PROOF2.md`, `ADVISOR/2026-12-12-c12-round2.md`)

- **Second consultation** (the outside model, three turns, 05:08–05:50 UTC, $2.02; tests
  `ADVISOR/2026-12-12-c12-round2-tests/`): a transverse wall sweep that leaves only M = 2P in 𝓔 (checked line by line;
  T1: 348 bases, 2,072 digits, identity 0 failures); a square-plane method by Eisenstein lattices; the elimination of
  the ω–ω pair and of the R1 pairs through a box bound and a finite certificate (T4: 8,252 primes, 0 failures). For
  g = 9: Lemma 9A supported to b = 400,000; **"3 and m − 3 are dead" refuted** (J(m − 3) = M − 2, K(m − 3) = M + 3 at
  b = 9·2^s + 1, s = 11 … 15, including 147,457 and 294,913); its replacement Lemma 9B **withdrawn by the model
  itself**. The census of true long ends corrected round 1's count: g = 3 with τ = ±9 (up to 0.13m) and the g = 4
  digits outside F(m) are the real remaining families.
- **Theorem M2** (`PUSH24/XII2/PROOF2.md`, 06:14 UTC; `check2.py` exit 0): "In every base b, no nice two-run number
  [a]^u [c]^v has both digits a ≠ c in F(m) (the g = 4, τ ∈ {±8, ±16}, 4 | P family of `PROOF.md` §0). There is no
  residual range." Lemmas: T (transverse wall sweep) and Corollary T (𝓔 ⇒ M = 2P); Sq (square segments as lifted
  progressions); Λ, Cov2, Cov3 (Eisenstein-lattice covering); Ω (the ω–ω pair); R0, R6, R7 (m − 2 with an ω-digit);
  B (box bound, Fourier and Gauss sums, P ≥ 200,000); B′ (`cert.py`, the 8,252 primes P ≡ 1 mod 3 in [12,500, 200,000),
  0 failures, 5.4 s); R (R1 impossible). Rests on the C12 reduction and computation to 100,000 and on Theorem M.
- **Check** (`PUSH24/XII2/CHECK2.md`, an independent agent, 06:25–07:10 UTC, experiments `PUSH24/XII2/check2b/`):
  **sound; no ERROR, no GAP; two harmless SLIPs** (a cell-coordinate margin, 0.003 rather than 0.005; a range [2, M − 3]
  where [1, M − 2] suffices), corrected in the check. Classification of 𝓔 by killing lemma, M ∈ [25,000, 10⁷]: 297,712
  elements, 0 uncovered (Lemma T 124,258; Ω + R with the certificate 8,252; Ω + R with Lemma B 165,202). An independent
  certificate (8,252 primes, 0 failures, worst gap 0.2869M against ≈ 0.288M; full-set gaps 28× inside); Ω and R6/R7
  arithmetic at every core prime in [12,500, 10⁷) (331,458, 0 failures); 362,400 covering tests; Lemma T on 40 (D, H)
  cases; actual words at core bases (0 nice; every predicted collision present). Not checked: C12's computation
  beyond the family words; its own code on all of [200,000, 10⁶) (Lemma B covers it); words above 23,677; Lemma T's
  window statement for M > 30,000.
- **Verdict.** No nice two-run root has both digits in F(m), in any base; 𝓔 of Theorem M is closed for this family.
  Open: g = 3 with τ = ±9; the g = 4 digits outside F(m) (τ = ±24, ±32, 4 ∤ P); g = 9 and g = 8; and an effective form
  of the lemma that every long end comes from a named family. Not in Lean.
- **Second reading** (2026-12-15, `PUSH24/XII2/READING-B-M2.md`; recorded by the director): Theorem M2 proved as stated,
  no gap; five numeric slips, each checked against its inequality (margins far larger) and corrected in `PROOF2.md`
  with a dated note. Label: checked twice.

## LOW.2 The digit-sum local limit theorem in its ε-form for every base ≥ 2^40, 2^237, 2^1190 (d = 2, 3, 4), threshold discharged in Lean, audited; gap G1 of LOW.1 closed (2026-12-12 05:15–05:58 UTC; eventeo; `PUSH24/T/digitsum-low/DigitSumLow/Headline.lean`, `PUSH24/TH/`)

- **What** (in the audit's words, `PUSH24/T/digitsum-low/AUDIT-HEADLINE.md` §4). Module `DigitSumLow/Headline` (1,116
  lines, design `PUSH24/TH/DESIGN.md`) added to `digitsum-low`; nothing audited before was changed.
  1. **ε-forms** `digit_sum_local_limit_written`, `_low`, `_dy`: character for character `digitsum-exact`'s
     `digit_sum_local_limit`, with B₀(d) ≤ b replaced by the stage's (K_k), (ln b + 4)^(k·g) ≤ b^(k−1), and its separate
     2-power condition: for d ≥ 2, k ≥ 2, every P ∈ ℤ[X] of degree d with positive leading coefficient and P ≥ 0 on ℕ,
     every C ≥ 0: for every ε > 0 there is m₀ such that for all m ≥ m₀ and all s with |s − c_w| ≤ C·b·√w,
     |count − m·R_P(s)·U_w(s)| ≤ ε·m·R_P(s)·U_w(s).
  2. **Gaussian forms** `digit_sum_local_limit_gaussian_*`: the same with exp(−(s − c_w)²/(2σ_w²))/√(2πσ_w²).
  3. **w ≥ b** `low_C_written_large`, `low_C_large`, `low_C_dy_large`: Theorem T of the stage for every w ≥ b under an
     extra condition (R), 4·10⁶·D₁²·(2 + 0.44·ln b) ≤ b and 4·W₁ ≤ b; at k = 4 (R) holds at the least admissible power of
     two in every row except stage 3, d = 2 (there from 2^47).
  4. **Corollary** `digit_sum_local_limit_pow2`, `_gaussian_pow2` (with `dy_k4`): the ε-form and the Gaussian form
     for every natural b ≥ 2^40 (d = 2), 2^237 (d = 3), 2^1190 (d = 4) and every such P; no parity, primality or
     monic condition; the thresholds are discharged inside Lean (stage 3 at k = 4). 2^39, 2^236, 2^1189 fail (K_4).
     For comparison B₀(d) = e^151.38, e^946.23, e^5650.73, about 2^219, 2^1366, 2^8153.
- **How.** Design `PUSH24/TH/DESIGN.md` and one leg (TH, 05:15–05:43 UTC, `PUSH24/T/digitsum-low/NOTES.md` "TH"); integration head `78ea8f6`.
- **Audit TH** (a fresh agent, build 05:45–05:49, report 05:58 UTC; working files
  `PUSH24/T/digitsum-low/audit-headline/`): the diff against the audited head `667bc6d` is three files
  (`Check.lean`, `DigitSumLow.lean`, the new module); mirror = integration head by sha256; build exit 0, 18,348 jobs,
  no Mathlib file compiled; 29 statements on the three standard axioms; the ε- and Gaussian forms accepted by Lean
  as the exact package's types; the corollary instantiated in Lean at b = 2^40 + 1, P = 3X² + X + 5, C = 1/2,
  ε = 1/100; the thresholds re-checked with exact integers (margins 0.30, 1.11, 2.26 bits). One `set_option`
  outside the allowed list (`exponentiation.threshold 4000` on `dy_k4`), harmless. **No ERROR; one GAP, H1:** "least
  powers of two" holds at k = 4 only; with larger k `digit_sum_local_limit_dy` gives bases from 2^28 (k = 40), 2^166
  (k = 328), 2^848 (k = 1091), not discharged in Lean (closed by LOW.3: 2^28, 2^166, 2^848 discharged in Lean). REMARKs: C = 0 may leave the window empty; (R) is an extra
  hypothesis, not exact's unconditional case w ≥ b; LOW.1's G1 is closed and G2 is discharged in the corollary.
- **Verdict.** In Lean, the digit-sum local limit theorem (ε-form and Gaussian form) holds for every base ≥ 2^40,
  2^237, 2^1190 in degrees 2, 3, 4, for every integer polynomial of that degree with positive leading coefficient and
  non-negative on ℕ.

## CLT.1 A central limit theorem for the number of distinct output digits of a root, with an explicit Kolmogorov rate, proved in writing and independently checked; not in Lean (2026-12-12 05:26–05:46 UTC; ivory; `PUSH24/CLT/`)

- **What** (`PUSH24/CLT/PROOF.md`, repaired version; first version `PROOF-v1.md`). D(n) = `Niceness.distinctLetters b n`,
  I_b = `Niceness.I b`, μ_b = b(1 − (1 − 1/b)^b), σ_b² the exact occupancy variance of b balls in b boxes.
  **Corollary A:** for every b ≥ 2^100 with b mod 5 ≠ 1 (2^100 itself is excluded; the least admissible base is
  2^100 + 1), sup_x |P_{n∈I_b}(D(n) ≤ μ_b + xσ_b) − Φ(x)| ≤ 180·(ln b)^(2/3)·b^(−1/6) (0.0292 at b = 2^100 + 1, where
  the computed bound of Theorem A is 0.0289). Theorem A: the same with free parameters under six explicit
  hypotheses. Corollary A′: with (1 − 1/e)b and c₀b, c₀ = e⁻¹(1 − 2e⁻¹), at an extra 1.3/√b; |σ_b² − c₀b| ≤ 0.7.
  **Theorem B:** every fixed moment of (D − μ_b)/σ_b converges to the Gaussian one (no rate).
- **Inputs.** Nine statements of the audited Lean package `edge` (`binom_moment`, `card_excE_le`, `card_I_ge`,
  `card_partial_le`, `card_block_fibres`, `block_mod`, `card_midE`, `distinct_vs_missing`, `mu_near`) and its
  definitions; Esseen's smoothing inequality (Feller II §XVI.3 Lemma 2); for Theorem B, convergence of moments under
  uniform integrability (Billingsley). The occupancy central limit theorem is proved in the text (real zeros by a
  Rolle induction, so the occupied count is a sum of independent Bernoullis). Nothing from the unformalised paper
  proof of line E is used.
- **Why b^(−1/6).** The edge digits: η = b − g ≈ 3.4·10⁴·Ω²(ln b)² positions, balanced against Esseen's 3/Ω. The model
  alone has rate of order b^(−1/2) (measured 0.202/σ_b, a lattice effect).
- **Check** (`PUSH24/CLT/CHECK.md`, an independent agent, 05:29–05:41 UTC, experiments `PUSH24/CLT/check2/`): **sound;
  no ERROR; one GAP** (Esseen's lemma was cited without its mean-zero hypothesis; repaired by centring, an extra
  term (2Ω/π + 0.4)·10e·b^(1−ρ)/σ_g below 2^(−10⁵), the constant 180 survives) **and four SLIPs** (0.0325 for 0.0292;
  the coefficient 2.42 not sharp; "≈ 0.64/σ" for 0.202/σ in the notes; a derivative bound tested on part of its range),
  all repaired 05:46 UTC. The nine Lean statements matched hypothesis by hypothesis; the six hypotheses of Theorem A
  evaluated at b = 2^k + {0, 1, 2}, k from 100 to 3000 (ratio 178.18 to 177.26 against 180). Experiments: real zeros
  and the Bernoulli law to b = 120; the model's Kolmogorov distance 0.0829 … 0.0065 at b = 60 … 10⁴ (0.202/σ_b); D on
  10⁵ uniform roots at every admissible b = 20–80: the mean 0.02–0.26 below μ_b, variance ratio 1.11 → 1.00 (an O(1)
  edge shift; the rate cannot be tested at such b). Not checked: Feller's and Billingsley's exact wording; the Lean
  proofs themselves (taken from the audit); real zeros numerically beyond b = 120.
- **Verdict.** The central limit theorem for D(n) over I_b holds from b = 2^100 with the rate (ln b)^(2/3)·b^(−1/6),
  proved in writing and checked, not in Lean. Open: a better rate, a local limit theorem for D, the counts of values
  occurring exactly r ≥ 1 times.
- **Second reading** (2026-12-15, `PUSH24/CLT/CHECK-B.md`): proved as stated, no gap; one harmless slip (Lemma 12's
  coefficient 2.42 could be 1.02; already said in the text, kept). Label: checked twice.

- **Rate improved by CLT.2** (2026-12-15, contributed, checked twice): 100·(ln b)^(3/4)·b^(−1/4) for the same statement.

## C5.1 Conjecture 5: three partial theorems and the exact gap; the conjecture is not proved (2026-12-12 04:20–05:38 UTC; ivory, eventeo; `PUSH24/V/`)

- **What** (`PUSH24/V/PROOF.md` §0; N_c(n) the occurrences of the digit c in the digits of n² followed by n³;
  ℒ = ⌊log₂ b⌋; t_k = k·b(b − 1)/2 mod (b − 1)):
  - **Theorem F** (feasibility): for b ≥ 2, n ≥ 1, Σ_c N_c(n) = ℓ(n²) + ℓ(n³) and Σ_c c·N_c(n) ≡ n² + n³ (mod b − 1);
    ℓ(n²) + ℓ(n³) ∈ {5L − 3, …, 5L}; for b ≥ 4096, `KFeasible b k` ⟺ kb ≢ 1 (mod 5) and not (b ≡ 3 (mod 4) and k odd).
    The check: true for every b ≥ 6 and k ≥ 1; false at exactly (b, k) = (2, 2), (2, 4), (2, 5), (4, 2), (5, 1).
  - **Theorem V** (unconditional): with G := ℒ + 5 + R₀ + 15⌈√j⌉ and G^447 ≤ b (every b ≥ 2^5562 for R₀ = 1, j = 0), for
    every j-set J of digits and every feasible k ≥ b⁴ some root n satisfies both necessary conditions, N_c(n) = k for
    c ∈ J, and Σ_{c∉J}(N_c(n) − k)² < (46(b − 1)/R₀)².
  - **Theorem R** (conditional): for b ≥ 2^5564 and feasible k ≥ b⁴, #{n ∈ A : N(n) = k·1} ≥ (b − 1)|A|P₀/4 −
    ∫_𝔪 |χ(θ)| dθ over the minor set 𝔪; so the minor-arc estimate (MIN), ∫_𝔪 |χ| < (b − 1)|A|P₀/4, implies a k-nice
    number. **(MIN) is open; conjecture 5 is not proved.**
  - **Proposition G** (why the L¹ method stops): the comparison needs an envelope sum Σ_a g(a) ≤ G with G^447 ≤ b;
    Σ_a g(a) ≥ 1/max_a |φ_f(a/b)| for every unimodular f; for the Thue–Morse digit function in b = 2^r it is
    ≥ b^0.188/1.3 [P]; for random phases it is 0.886·√b, b = 256–4096 [M].
- **Probe** (exact enumeration, bases 3–12, `probe_out/`): the attained count vectors span a lattice of index exactly
  b − 1 in every length class of bases 3–8 with more than 74 roots (187 classes; no extra obstruction); k-nice
  numbers exist for every feasible k from a small k₀(b) on as far as enumerated in bases 3–10 (e.g. b = 3, k = 24:
  41,347); at the centre the counts are 0.73–0.92 of the naive model.
- **Check** (`PUSH24/V/CHECK.md`, an independent agent, 05:13–05:38 UTC, files `PUSH24/V/check2/`): all three theorems
  **sound, no ERROR**; the two steps the proof had only read from the Lean sources (Lemma 2.3, and Lemma 2.2 with
  Corollary 2.5 for a residue r and any lengths) were compiled by the checker in Lean on a clone of `ladder`
  (`PUSH24/V/check2/VCheck.lean`, no `sorry`, standard axioms); no open GAP; three SLIPs, none affecting a theorem (b^0.188/1.3
  where §9 proves /1.14; b ≥ 4096 weaker than needed; a remark on base 2 in the notes). Experiments: Theorem F against
  the definition on 11,960 + 4,497 pairs; the lattice and k-nice data reproduced in bases 3–8; the envelope bound on
  55 digit functions; constants L* = 5562 … 5582 reproduced. Not checked: the audited Lean packages' proofs; §§4–8
  beyond paper (Theorem V cannot be tested at any computable base); whether (MIN) holds.
- **Verdict.** Proved in writing and checked, not in Lean as a whole: the closed form of `KFeasible`, a bounded-defect
  form of conjecture 5 for b ≥ 2^5562, and its reduction for b ≥ 2^5564 to one minor-arc estimate, which is open. (Superseded the same day by C5.2: all three are in Lean and audited, Theorem R as a reduction to the open hypothesis `MinorArcBound`.)

## C12.2 Conjecture 12: a partial theorem for the main slow family beyond base 100,000 (Theorem M), proved in writing and independently checked; the exceptional set 𝓔 and the other slow families stay open (2026-12-12 03:16–05:09 UTC; ivory; `PUSH24/XII2/`, `ADVISOR/2026-12-12-c12.md`)

- **Consultation** (an outside model, three turns, 03:16–03:56 UTC, $2.39; `ADVISOR/2026-12-12-c12.md`, tests
  `ADVISOR/2026-12-12-c12-tests/`). Lemma 1 (an inverse theorem: a long collision-free end forces q·x³ ≡ τ of bounded
  height) read line by line, no error, not effective (m > 8.3·10⁸ at α = 0.1); Lemma 2 (phase strip, asymptotic):
  empirically sharp to b = 10⁵; Lemma 3 (reflection walls): all 2,365 runs ≥ 0.075·m at bases 1,000–18,000 have
  M = m/4 prime (1,667) or twice a prime (698); Lemma 4 (cross-end conic): explains the one exceptional base 693 among
  190 triples; Lemma 5 (2-adic digit sum): proved, 0 violations in 1,681 candidates; Lemma 6 (three intercepts): all
  31,475 words tested collide, but its Step 2 is an unproved equidistribution claim. **Refuted on the way:** the
  run-end timing prediction (331 of 3,168 long runs miss it as specified) and the resonance scores with j ≤ 16 (they
  do not separate at m/g ≤ 750).
- **Kill test** (`PUSH24/XII2/KILLTEST.md`, 04:12 UTC) on the hole the consultation left, c = m − 2 at the low end with
  M = 2P: 9,499 family words to base 20,000, each with at least 21 values shared between the mirrored middle square
  segments and the forced low digits; 3,883 words with every high digit a to base 6,000, none without a shared value.
  The factorisation rule and the b = 693 conic were reproduced with independent code. Passed.
- **Theorem M** (`PUSH24/XII2/PROOF.md` §5, 04:21 UTC; repaired 05:09 UTC, first version `PROOF-v1.md`; `check.py`
  exit 0). With m = b − 1, 4 | m, M = m/4: F(m) = {x = 2r : 0 < r < 2M, r³ ≡ t (mod 2M) for some t ∈ {±1, ±2}},
  p = (r³ − t)/(2M); 𝓔 = the M ≥ 25,000 with e = v₂(M) odd, Q = M/2^e squarefree with every prime factor > √M/8, some
  prime factor of Q ≡ 1 (mod 3), and 2^e > √M/8 if e ≥ 3. If n = [a]^u[c]^v is nice with a ≠ c both in F(m), then
  b > 100,001, M ∈ 𝓔, t_a, t_c = ±1, and: if v₂(M) = 1, p_a and p_c are odd (neither digit is 2, a + c ≠ m); if
  v₂(M) ≥ 3, both are even and neither digit is 2 or m − 2. Corollary: for M = 2P, exactly three admissible digits and
  at most 12 words per base. Uses the C12 reduction and the C12 computation to base 100,000 (C12.0, C12.1).
- **Check** (`PUSH24/XII2/CHECK.md`, an independent agent, 04:30–05:05 UTC, experiments `PUSH24/XII2/check2/`): sound
  given the two C12 inputs; **no ERROR, no GAP the theorem depends on, five SLIPs** (C12's range is b ≤ 100,000, and
  b = 100,001 ≡ 1 mod 5 has no nice number; the written reason for case 3's inequality, which holds for M ≥ 2,527;
  Lemma 8's tail bounds; the prose on composite Q; labels in `check.py`), all repaired with no change of statement.
  Theorem M does not use the consultation's Lemmas 1, 2, 4, 6. Experiments: the theorem directly in every base
  b ≡ 1 mod 4, b mod 5 ≠ 1, 11 ≤ b ≤ 100,001 (19,998 bases: 170,164 family digits, 3,609 end-passing pairs,
  3,394,989 words, 117 pass the digit sum, 0 nice); the wall lemmas on 1,682,042 walls (0 failures; with step D
  instead of 2D, 308,116 of 617,874 fail); Lemma W on 93,503 window tests (0 failures); the density of 𝓔 by an
  independent sieve: 36,820 of 975,001 values M in [25,000, 10⁶] (3.78 %), 19,997 of them M = 2P. Not checked: the
  C12 computation for words with a digit outside F(m), the consultation's unused lemmas, the density-0 argument for
  𝓔 (stated without proof).
- **Verdict.** For pairs with both digits in F(m), conjecture 12 holds in every base outside 𝓔; it is not settled.
  Open: 𝓔 (infinite; for M = 2P three digits and at most 12 words per base remain, needing a middle-segment or
  cross-end argument), and the slow families with gcd(x², m) = 9, 3, 8 and the rest. Not in Lean; no human has read it. (Superseded by C12.3: 𝓔 is closed for this family by Theorem M2.)
- **Second reading** (2026-12-15, `PUSH24/XII2/READING-B-M.md`; the referee's returned text, recorded by the director):
  Theorem M proved as stated, no gap; four minor slips, corrected in `PROOF.md` with a dated note. Label: checked twice.
- **Correction (2026-12-20 05:08 UTC; `F12S/AUDIT-STATEMENTS-NEXT.md` §2, `F12S/conj12s/AUDIT-C0-C57.md`):** XII2 §0's reduction [C12]
  says the forced high digits are digits of n², n³; that sentence is false at the digit a = m ((a/m)² = 1). [C12] itself
  still holds there: a nice word with a = m has u ≤ 2 (`C12/SKETCH.md`), so u ≤ K(a) by the convention K ≥ 7. The
  Lean proof `c12_0_holds` closes that case separately. Note: `PUSH24/XII2/CORRECTION-2026-12-20.md`. [C12] is now
  proved in Lean in `F12S/conj12s/` (`F12S/conj12s/F12S/Next/C0.lean`), audited (F12S.5); the written proof remains the record of the argument.

## EDGE.1 The uniform-digit model for the middle digits as theorems: joint equidistribution (E1), the law of large numbers for the number of distinct digits over I_b, θ = 0.6405, conditional uniformity (E3), proved in Lean 4 and audited (2026-12-12 02:24–04:58 UTC; ivory, eventeo; `PUSH24/E/`)

- **What** (in the audit's words, `PUSH24/E/edge/AUDIT.md` §4; b ≥ 2^100 throughout, ℓ = ⌊log₂ b⌋, "digit t of x"
  = ⌊x/bᵗ⌋ mod b, zero-padded). Package `edge` (library `Edge`, 2,877 lines in eleven modules) on `conj6`,
  `weyl-top`, `digitsum-crude` and the conjectures repository pinned at `7eb2feab5b3d1cc61ca5d67cc75c25ead954cc6c`:
  - **`E1`, `card_excE_le`:** for all j, ρ, σ put κ = 26(3j + ρ) + 1, λ = (161j + 53ρ + σ + 3)(ℓ + 1); an explicit
    set excE of residues mod b^λ, depending only on (b, j, ρ, σ), has #excE·b^σ ≤ b^λ; for all s, T, n₀ with
    s + λ + κ ≤ T and n₀ mod b^λ ∉ excE, every set J of at most j positions (e, t) with e ∈ {2, 3}, s + 2λ ≤ t,
    t + κ + 2 ≤ e(s + T), t + 1 ≤ b (GAP 3: this exact range, digits zero-padded), and every v < b on J:
    |#{x < b^T : digit t of (n₀ + x·bˢ)^e = v(e, t) on J} − b^T/b^#J| ≤ 2b^T/b^(#J+ρ). s ≥ λ is not assumed;
    `E1_block` is the block form.
  - **`LLN`:** for b mod 5 ≠ 1 and every real t > 0, #{n ∈ I_b : |D(n) − (1 − 1/e)b| > t√b + 4000(ℓ + 1)²} ≤
    (3/t²)·#I_b, with I_b = `Niceness.I b` and D = `Niceness.distinctLetters b` imported from the conjectures
    repository. **`almost_all_lower`:** for b mod 5 ≠ 1, ε > 0 **and 8000(ℓ + 1)² ≤ εb** (GAP 1),
    #{n ∈ I_b : D(n) < (1 − 1/e − ε)b} ≤ 12/(ε²b)·#I_b. Behind them, on every fibre: `fibre_lln`, `fibre_var`.
  - **θ:** `theta_I`: for every b ≥ 2^100 with b mod 5 ≠ 1 some n ∈ I_b has D(n) ≥ 0.6405·b. `theta_holds` and
    `conj6_theta` say "there is some B" (GAP 2: 2^100 is the proof's witness there); `conj6_theta` assumes the
    conjectures' `Admissible` (b mod 5 ≠ 1 and b mod 4 ≠ 3) and is literally the body of `Niceness.conj6` with
    θ = 6405/10000 (it implies `Niceness.conj6`; that corollary is not stated in the package). This improves the
    constant 633/1000 of `Conj6.conj6_holds`; the method's limit is 0.64053.
  - **`E3`:** with E1's position conditions, λ ≤ s and s + λ + κ ≤ T, for S a union of whole blocks
    [H·b^(s+T), (H + 1)·b^(s+T)) filtered by any event in (⌊n/b^(s+T)⌋, n mod bˢ):
    |#{n ∈ S : pattern v on J} − #S/b^#J| ≤ 2#S/b^(#J+ρ) + #{n ∈ S : n mod b^λ ∈ excE} (content only when σ > #J).
  - Not in the package: the central limit theorem (the paper proof reduces it to the uniform model, not proved),
    and the counts of values occurring exactly r ≥ 1 times. (The central limit theorem was then proved in writing, not in Lean: CLT.1.)
- **Paper proof and check.** `PUSH24/E/PROOF.md` (a prover, 02:24–02:40 UTC; `check.py` exit 0, probes):
  E1 with j up to about b/(10⁴·log₂ b), factorial moments, the law of large numbers, E3. Independent check
  `PUSH24/E/CHECK.md` (02:33–02:55 UTC, experiments `PUSH24/E/check2/`): all three sound, no ERROR, two GAPs with
  repairs (lemmas of the conjecture-6 design used outside their stated setting, which their proofs allow; the
  variance step needs Efron–Stein, 3/t² for 2/t²).
- **How.** Design `PUSH24/E/BLUEPRINT-E.md` (one designer, from 03:00, back 04:05 UTC; check script
  509,834 checks, 0 failed; E1 and the fibre law already compiled in a scratch package). Departures from the paper
  proof, each proved in the design: the middle starts at s + 2λ (no gcd, λ a quarter of the paper's); moments from
  one Bonferroni inequality for products (gives every binomial moment of the missing-value count, not the counts
  of values occurring r ≥ 1 times); the variance by μ₂ ≤ μ² instead of Efron–Stein; roots through I_b's
  order-convexity, not the four shapes; θ from the moment lemma with K = j = 10; E1 for every fibre. Assembly E-M0
  (04:05–04:16; 39 proved, 18 `sorry`); legs on eventeo: EA = M1 `Roots` (to 04:28) then M4 `LLN` (to 04:52), EB =
  M2 `Theta`, M3 `E3`, `binom_moment`, `E1_block` (04:18–04:37).
- **Audit** (a fresh agent, build 04:54–04:56, report 04:58 UTC; `PUSH24/E/edge/AUDIT.md`, evidence `audit/`):
  rebuild from the mirror (sha256 of all 17 tracked files equal to the integration head `2edca0a`; pinned clone
  clean, dependencies untouched), exit 0, 18,330 jobs, no `sorry`; 29 `#print axioms` lines and 17 more of its own,
  standard axioms only; `decide` not used; one auto-generated equation lemma `Niceness.len.eq_1` (states the
  imported definition); E1 instantiated in Lean at every b ≥ 2^100 (j = ρ = σ = 1, a residue outside excE produced
  from `card_excE_le`); I_b non-empty (`card_I_ge`); b = 2^100 + 1 satisfies every hypothesis of `LLN` and
  `theta_I`. **Every claimed theorem proved; no ERROR; three GAPs of wording** (above).
- **Verdict.** The uniform-digit model for the middle digits of roots holds as theorems for b ≥ 2^100: joint
  equidistribution outside an explicit exceptional set of low parts, the law of large numbers for the number of
  distinct digits over the conjectures' I_b, and conditional uniformity on whole blocks; and the existence form of
  conjecture 6 with θ = 0.6405 for every b ≥ 2^100 with b mod 5 ≠ 1.

## LOW.1 Lower base thresholds for the digit-sum theorem in three stages, proved in Lean 4 and audited: ln b ≥ 27.64, 163.96, 824.24 for d = 2, 3, 4 at k = 4, against 151.38, 946.23, 5650.73 (2026-12-12 02:12–04:15 UTC; eventeo; `PUSH24/T/digitsum-low/`)

- **What** (in the audit's words, `PUSH24/T/digitsum-low/AUDIT.md` §4). Package `digitsum-low` (libraries
  `WeylLow`, `DigitSumLow`; 11 modules, 3,815 lines, 3,861 with the roots and `Check.lean`) on `weyl-top`,
  `digitsum-crude` and `digitsum-exact`. Three final statements, each the explicit Theorem C of `digitsum-exact` in
  case (β) form: for d ≥ 2, an integer k ≥ 2 and b with **(ln b + 4)^(k·g) ≤ b^(k−1)** and a separate 2-power
  hypothesis; P ∈ ℤ[X] of degree d, leading coefficient 0 < ℓ ≤ b^a′, P ≥ 0 on ℕ; m ≥ (dH)² with H the height of
  the lower coefficients; m₁ ∈ {0, 1}; w the number of digits of P(m), A = max(1, ⌈log_b w⌉); **W ≤ w**;
  0 ≤ C ≤ 0.33√(ln w), |s − w(b − 1)/2| ≤ C·b·√w and **(C + 1)D/√w ≤ 10⁻³**: N_s = m(b − 1)ν·U_w(s)(1 + ϑ) with
  |ϑ| ≤ 25(C + 1)D/√w + 0.45·w^(−1/3), (b − 1)ν = R_P(s)(1 + η), |η| ≤ (b − 1)/m, and N_s = 0 when R_P(s) = 0.
  - **Stage 1, `low_C_written`:** κ = 1 − 1/k in condition (K), the written exponents of Theorem A; g = 10, 46, 218;
    separate hypothesis 2^(2a_d + c_d + 4) ≤ b (2^32, 2^140, 2^665).
  - **Stage 2, `low_C`:** a sharper top-coefficient inverse theorem, `invTopLow` (Theorem A′, with `vinogradov2`
    = Lemma V′ and `invTop_two`): (a′, e′, c′, f′) = (3, 2, 13, 4), (25, 10, 39, 14), (117, 42, 141, 50) for d = 2, 3, 4
    against the written (6, 2, 16, 6), (31, 10, 74, 26), (129, 42, 403, 134): a, c, f smaller, e the same (the
    comparison is not a Lean statement); g = 8, 34, 134; separate 2^23, 2^93, 2^379.
  - **Stage 3, `low_C_dy`:** dyadic arcs; g = e′ + f′ = 6, 24, 92; separate 5·2^(2a′ + c′ + 4) ≤ b.
- **Thresholds** (least ln b allowed by the first hypothesis; claimed = evaluated by the audit from the Lean
  hypotheses, `PUSH24/T/digitsum-low/audit/numbers.py`, every entry to two decimals), at k = 4 and, in brackets, the infimum as k → ∞
  (not attained):

  | stage | d = 2 | d = 3 | d = 4 |
  |---|---|---|---|
  | packages of 2026-12-11 (B₀(d)) | 151.38 | 946.23 | 5650.73 |
  | S1 | 54.19 (37.18) | 362.04 (255.75) | 2243.21 (1610.29) |
  | S2 | 40.49 (27.63) | 251.25 (176.69) | 1278.67 (914.20) |
  | S3 | 27.64 (18.75) | 163.96 (114.62) | 824.24 (587.15) |

- **How.** Design `PUSH24/T/BLUEPRINT-T.md` (one designer, 42 minutes, back 02:54 UTC; kill criterion, a gain
  under ×1.5 in ln B₀, not met). Independent paper check `PUSH24/T/CHECK.md` (one reader, 02:54–03:20 UTC,
  scripts `PUSH24/T/check2/`): all three stages sound, no ERROR; 76,901 adversarial instances of Lemma V′, 230
  sums for Theorem A′₂, 432 parameter sets at bases that are not powers of 2, 0 failures; one slip that matters
  (the blueprint's tables rounded to nearest, so never into Lean unrounded) and two thin justifications
  supplied. Skeleton T0 (03:04–03:15, 57 theorems, 50 `sorry`); eight legs on eventeo, up to six at once: T1
  `Params` (03:16–03:26), T23 `Flat`, `Main` (03:17–03:24), W1 `Vinogradov2` (03:22–03:31), D2 `Dyadic/Big`,
  `Generic` (to 03:32), D1 `Dyadic/Level` (03:26–03:35), W2 `Quadratic` (to 03:36), W3 `Expo2`, `Main`
  (03:33–03:41), D3 `Dyadic/Main` (03:36–03:48). **No statement or definition was changed by any leg.**
- **Audit TA** (a fresh agent, 03:49–04:15 UTC; `PUSH24/T/digitsum-low/AUDIT.md`, evidence `audit/`): rebuild from
  the mirror (sha256 equal to the integration head `667bc6d`; dependencies identical to the audited mirrors),
  exit 0, 18,340 jobs, nothing of Mathlib compiled; 13 statements on the three standard axioms; no forbidden
  construct; the definitions read from `#print` and the D rows recomputed (316 and 1119 also in Lean); all nine
  thresholds re-evaluated; non-vacuous for P = X^d at the least power of 2 and of 6 above each threshold
  (|ϑ| ≤ 0.025; for example stage 2, d = 2, b = 2^59 from w ≈ 1.1·10¹¹). **No ERROR; two GAPs:** **G1**, the
  theorems are the explicit form only: the range of w is the two hypotheses W ≤ w and (C + 1)D/√w ≤ 10⁻³ (D grows
  linearly in k and in A); there is no case "w ≥ b suffices", no ∀ε∃m₀ and no tendsto statement in Lean (the
  asymptotic theorem follows on paper for fixed b, P, C, not in Lean). **G2**, the thresholds are the k = 4 values;
  the least ln b decreases strictly in k with an infimum that is not attained, and D ∝ k, so a smaller base costs
  a later range of w; the separate 2-power hypothesis is implied numerically by the first for every k ≥ 2 and
  d ≤ 8, but not in Lean: the theorems carry it. (G1 closed by LOW.2; the separate hypothesis is discharged in the corollaries of LOW.2 and LOW.3.)
- **Verdict.** In Lean, the explicit local limit theorem for the digit sum of P(n) now holds from ln b ≥ 27.64,
  163.96, 824.24 (d = 2, 3, 4, k = 4), with the range conditions and the separate hypothesis as above; squares in
  base 2^64 are covered (stage 2 at k = 4). [J] Bases 2 and 10 stay out of reach of the method (the design's heuristic floor, BLUEPRINT-T §1.8).

## BX.4 Below exhaustive, round 4: six lenses and an outside consultation, all closed (2026-12-12 02:32–03:54 UTC; ivory; `PUSH24/X/BRIEF.md`, `PUSH24/X/X1` … `X6b`, `ADVISOR/2026-12-12-subexp.md`)

- **Set-up.** One explorer per lens, each obliged to end with an exact probe or a proof of failure against
  `DEAD-ENDS.md`, with tools the earlier rounds lacked (the exact finite Fourier expansion of a digit
  event, the inverse theorem for cubic sums with explicit exponents, the prescribable low digits). Bar for a
  structural gain: ×1.3.
- **X1, lattices** [M]: fails. A lattice call finds a planted root only when the prescribed block is about 3u
  digits (squares) or 5–6u (cubes) for u unknown digits; 232 of 232 pairs tested lose, by ×1.3–11
  (`PUSH24/X/X1/NOTES.md`).
- **X2, the two ends together** [P/M]: fails. Every batch test on the bilinear structure is one digit tree
  deepened by k levels; ×1.000 against the best-shaped overlap join at bases 10–25 (`PUSH24/X/X2/NOTES.md`).
- **X3, carries as a finite machine** [P/M]: fails. Beyond a tree node only the next digit's coset of
  gcd(2a₀, b) or gcd(3a₀², b) is known; it removes 1.8 % and 0.7 % of pairs at bases 64 and 65 in a model
  (`PUSH24/X/X3/NOTES.md`).
- **X4, counting without visiting with the exact expansion** [P/M]: fails. No main-term-plus-sizes bound can
  certify an empty subtree; an exact truncation needs 10³–10⁹ times more frequencies than the subtree has points
  (`PUSH24/X/X4/NOTES.md`).
- **X5, where the odds are** [M]: fails. Production's fields at bases 64 and 65 differ by at most about 1 %;
  reordering by leading digits gives ×1.01–1.02 on a first pass for +7.7 % on the whole base
  (`PUSH24/X/X5/NOTES.md`).
- **X6 and X6b, top certificates on root cells** [M]: sound and outside the view model, but fails by the rule fixed
  beforehand: the best hybrid order keeps ×1.136 fewer words on 25 whole base-64 slices against the ×1.15 line;
  without reordering ×1.077 (a small optimisation, not a structural gain) (`PUSH24/X/X6/NOTES.md`,
  `PUSH24/X/X6b/NOTES.md`).
- **Outside consultation** (an outside model, two turns, $1.69; `ADVISOR/2026-12-12-subexp.md`, tests
  `ADVISOR/2026-12-12-subexp-tests/`) [P/M]: resonant progressions and denominator indexes; its lemmas verified
  exactly, then closed by its own overlap-exchange argument: k extra certified digits per low entry compete with
  b^⌈k/2⌉ (deepening the low tree), not with the completions avoided; cheap runs only on a cone of 123 of
  1.15·10⁶ low residues at base 40. Kept as the benchmark for future certificate ideas.
- **Framing of conjecture 2** (from the consultation; a model-based remark, not a proof): the known methods cost
  N_b·e^(−cb), not b^(L/2) (base 64: 10^18–10^19 against N = 10^22.6 and b^(L/2) = 10^11.7); under the uniform-digit
  model the expected number of nice numbers exceeds b^((1/2−ε)L) once b is above about 2 × 10⁴, so the literal
  statement cannot hold there; meaningful targets are a larger c (limits 0.187 for plain pair testing, 0.478 for
  ideal reporting, I(u) = u + (1 − u)ln(1 − u)) or a cost far below the pair count at bases 60–200.
- **Verdict.** Line X closed: six lenses and the consultation, seven rows in `DEAD-ENDS.md` §1. Nothing
  below exhaustive search; a negative for these approaches as tried, not a theorem about all methods.

## LADDER.1 Conjecture 10's statement for every even base, and exact balance among m blocks of the alphabet, proved in Lean 4 and audited (2026-12-12 02:19–03:53 UTC; eventeo; `PUSH24/L/ladder/`)

- **What** (in the audit's words, `PUSH24/L/ladder/AUDIT.md` §3). Package `ladder` (library `Ladder`, 3,031 lines
  in ten modules) on `conj10`, `weyl-top`, `digitsum-crude` and the conjectures repository pinned at
  `7eb2feab5b3d1cc61ca5d67cc75c25ead954cc6c`:
  - **`conj10_even`:** there are a real c > 0 and a natural B such that for every natural b with 2 ∣ b, b mod 5 ≠ 1,
    b ≥ B: c·|A_b|/√b ≤ #{n ∈ A_b : lowHalfCount(b, n) = b/2}, through the imported `Niceness.A` and
    `Niceness.lowHalfCount`. c = 1/8 and B = 2^80000 are the proof's witnesses, not in the theorem's type (GAP 1);
    the explicit form is **`main10_even`**: for b ≥ 2^80000, 2 ∣ b and any `Setup b w₂ w₃ N₁ M`,
    #{t < M : Cong}/(8√b) ≤ #{t < M : Cong ∧ Scnt = b/2} (zero-padded digits, no b mod 5 hypothesis). The audit
    derived `Niceness.conj10` from `conj10_even` in Lean in four lines.
  - **`mainJ_r`, `mainJ`, `mainJ_lower`:** for m ≥ 2, m ∣ b, (m(⌊log₂ b⌋ + 5))^447 ≤ b and a `Setup` interval, with
    C = #{t < M : (b − 1) ∣ n² + n³}, X the number of those t for which every block c < m of b/m consecutive
    labels receives exactly b/m of the w₂ lowest digits of n² and the w₃ lowest of n³ (zero-padded),
    P = b!/((b/m)!^m·m^b) and D = (37548(m + 4) + 2)(⌊log₂ b⌋ + 1): |X − C·P| ≤ 2(m(4D)²/b)·C·P, and
    C·(m!/(2m^m))/√(b^(m−1)) ≤ X. C and X count the congruence set of an interval, not A_b, and b need not be even
    (GAP 2); the stated D is `mainJ_r` at r = 446 (`mainJ_r`: 1 ≤ r ≤ 446, D = (84(m + 4)(r + 1) + 2)(⌊log₂ b⌋ + 1)
    under (m(⌊log₂ b⌋ + 5))^(446(r+1)) ≤ b^r; GAP 4).
  - **`theoremJ_A`:** for m ≥ 2, m ∣ b, 2 ∣ b, b mod 5 ≠ 1, (m(⌊log₂ b⌋ + 5))^447 ≤ b:
    (m!/(2m^m))·|A_b|/√(b^(m−1)) ≤ #{n ∈ A_b : every block receives exactly b/m of the digits of n² and n³}. The
    lower bound only, through A_b; it needs b even (GAP 3).
- **Range.** (m(⌊log₂ b⌋ + 5))^447 ≤ b allows m = 2ʲ up to j ≈ k/447 at b = 2ᵏ, against k/2328 in the written
  Theorem J (C10J.1), and any m dividing b; the smallest admissible ⌊log₂ b⌋ is 6064 (m = 2), 6356 (m = 3), 6562
  (m = 4). Two arguments compiled in the design give the wider range: any κ < 1 in the level sum, and the cube's
  arc from the top coefficient alone.
- **How.** Design `PUSH24/L/BLUEPRINT-L.md` (one designer, 67 minutes, back 03:19 UTC; scratch package with
  36 lemmas proved; the third rung, the digit sum in this frame, left out: about 550 more lines for a weaker error
  than the written one). Skeleton S0 (03:19–03:27; ten modules, 52 `sorry`); six legs on eventeo: M1 `Even`
  (03:28–03:36), M6 `ParamsJ` (to 03:39), M2 `ExpandL`, `Blocks` (to 03:42), M3 `CompareL` (to 03:44), M7 `MainJ`
  (to 03:46), M5 `CountJ` (to 03:48). **No statement was changed by any leg.**
- **Audit** (a fresh agent, build 03:49–03:50, report 03:53 UTC; `PUSH24/L/ladder/AUDIT.md`, evidence
  `audit/`): rebuild from the mirror (sha256 of all 16 tracked files equal to the integration head `563008a`;
  pinned clone clean), exit 0, 18,350 jobs, only the `Ladder` targets built; 66 `#print axioms` lines, standard
  axioms only; no forbidden construct; nothing declared in `Niceness`; non-vacuous: (m, b) = (2, 2^6101),
  (3, 3·2^6400), (4, 2^6701) satisfy every hypothesis (`decide +kernel`), and the hypotheses force the relative
  error 2m(4D)²/b ≤ 1/2. **Every claimed theorem proved; no ERROR; four GAPs of wording** (above).
- **Verdict.** Conjecture 10's statement holds in Lean for every even base with b mod 5 ≠ 1 (not only b = 2ᵏ).
  Exact balance among m blocks is proved in Lean two-sided over the congruence set of an interval, and as a lower
  bound over A_b, with a wider range of m than the written Theorem J. Not proved: the two-sided estimate through
  A_b; anything about A_b for b ≡ 1 mod 5.

## LEAN610.6 The conjectures repository's own `conj6` (existence form) proved in Lean 4 and audited, from the base 2^100 on (2026-12-11 22:46 – 2026-12-12 01:35 UTC; eventeo; `LEAN610/conj6/`)

- **What.** `theorem Conj6.conj6_holds : Niceness.conj6`, his statement imported unchanged from
  danstoyell/nice_numbers_research at `7eb2feab5b3d1cc61ca5d67cc75c25ead954cc6c`: ∃ θ > 1 − e⁻¹, ∃ B, ∀ b ≥ B
  admissible, ∃ n ∈ I_b with θ·b ≤ distinctLetters b n. Proved through `T6`: **B = 2^100, θ = 633/1000, every b ≥ B
  with b mod 5 ≠ 1** (b mod 4 ≠ 3 is not used). Package `conj6`: 2,756 lines, 13 modules (`Bridge`, `Params`, `Lead`,
  `Digits`, `LinCong`, `Greedy`, `Fourier`, `ExpSum`, `Phase`, `Resonance`, `Equi`, `Bonferroni`, `Main`), on
  `WeylTop` and a few lemmas of `DigitSumCore`.
- **The mathematics is new in its second half.** The design (`LEAN610/BLUEPRINT-6.md`, 16,900 words, one
  designer continuing a first designer's drafts, 66 minutes) keeps the written proof's greedy low digits and
  Bonferroni of order 4 and replaces the equidistribution (written: Weyl differencing, an explicit divisor
  bound, Fejér smoothing, a window ladder, a finite list of resonances against a greedy tree) by: D1 roots with
  one leading digit; D2 exponential sums of a cubic phase with rational coefficients through `WeylTop.invTop`
  (a large sum forces 1 ≤ Q ≤ 2^68·δ^−22 clearing the denominators; no divisor bound, hence B = 2^100 against
  about 2^16000); D3 the exact finite Fourier expansion of a digit event on ℤ/b^(t+1), weights of ℓ¹ norm ≤ b²
  vanishing at non-zero frequencies divisible by b; D4 a free prefix of λ = 800(⌊log₂ b⌋ + 1) digits chosen by
  averaging, resonances as congruences modulo b^λ. The method gives 0.6386·b − O(log b); `numerics` proves 0.637; the final statement uses θ = 633/1000, with room.
- **Checked on paper before any proving** (an independent reader, 10 minutes, no Lean;
  `LEAN610/BLUEPRINT-6-CHECK.md`, experiments `LEAN610/check6/`): the four departures sound; four one-line
  reasons supplied (J1–J4); exact experiments that could have failed: lengths for every b ≤ 6000; 776 greedy
  completions (b divisible by 2, 3, 5, 6, 30 included); the Fourier facts for b ≤ 12; the resonance statements
  on 548,010 frequency vectors; the final bound at 128 bases from 2^100 to 2^1000.
- **How.** Skeleton S0 (11 minutes: 21 definitions, 66 statements, 43 open, the bridge `conj6_of_T6` already
  proved); seven legs, two at a time: S1 `ExpSum` (12 min), S2 `Fourier` (9), S4 `Digits`, `LinCong`,
  `Greedy` (10), S3 `Phase` (12), S5 `Resonance`, `Equi` (14), S6 `Lead`, `Bonferroni`, `Params` (14), S7 `Main`
  (15). About 2.4 million subagent tokens with the design and the paper check. **No statement of the skeleton
  was changed by any runner**; the three internal statements of the final assembly that the skeleton's runner
  had to write himself were proved as they stood; the assembly found no proved module too weak. My checks
  after every hand-back and at the end: no `sorry` in code, no forbidden construct, nothing in his namespace,
  his package at the pinned commit with a clean status, `#print axioms conj6_holds`: the three standard ones.
- **Audit A6** (a fresh agent, 19 minutes; `LEAN610/conj6/AUDIT.md`, evidence `LEAN610/conj6/audit/`): rebuild
  with his repository fetched fresh; byte-for-byte identity with an independent clone; unchanged upstream; the
  theorem's stored type is his constant; the proof term is `conj6_of_T6 T6_holds`; 191 `Niceness.*` constants
  all from his modules; his statement agrees with his prose and is not trivially satisfiable; `theta_ok` from
  Mathlib's `exp_one_lt_d9`; toy checks in Lean at base 10. The audit's checklist was met.
- **Verdict.** The existence form of conjecture 6 is closed in the sense of its author's repository, and the
  theorem itself is stronger than the written one in its threshold (2^100 for about 2^16000) at θ = 0.633 for
  0.635. **The new equidistribution argument has no human-readable write-up beyond the design document**; it
  has been checked by one AI reader on paper and by Lean's kernel. With LEAN610.10 both packages are done.

## LEAN610.10 The conjectures repository's own `conj10` proved in Lean 4 and audited (2026-12-11 22:46 – 2026-12-12 00:22 UTC; eventeo; `LEAN610/conj10/`)

- **What.** `theorem Conj10.conj10_holds : Niceness.conj10`, his statement imported unchanged from
  danstoyell/nice_numbers_research at `7eb2feab5b3d1cc61ca5d67cc75c25ead954cc6c` (a pinned Lake dependency):
  ∃ c > 0, ∃ B, ∀ b = 2ᵏ (k ≥ 3, 4 ∤ k), b ≥ B: c·|A_b|/√b ≤ #{n ∈ A_b : exactly b/2 digits of n², n³ below b/2}.
  Proved with c = 1/8, B = 2^80000. Package `conj10`: 2,671 lines, 11 modules (`Basic`, `Bridge`, `Weyl2`, `Local`,
  `Expand`, `Transfer`, `Compare`, `Invert`, `Binom`, `Params`, `Main`), on `WeylTop` and `DigitSumCore`.
- **How.** The design `LEAN610/BLUEPRINT-10.md` (24,600 words, one designer, 40 minutes, after a first
  designer was cut off by a session authentication failure; `conj10_holds` compiled from the main theorem and
  the bridge already in the design's scratch package); skeleton S0 (10 minutes; 24 definitions, 92 statements,
  76 open); six legs, two at a time: T1 `Weyl2` (11 min: `invTwo : InvTwo 257 84 707 232`, both top
  coefficients of a cubic Weyl sum from `invTop` by a finite Fourier expansion and Abel summation), T5 `Compare`
  (12), T3 `Local`, `Expand` (11), T2 `Basic`, `Bridge` (7), T4 `Transfer`, `Invert`, `Binom` (11), T6 `Params`,
  `Main` (11). About 1.9 million subagent tokens with the design. **No statement of the skeleton was changed by
  any runner; no bridge lemma was false.** My checks after every hand-back, and at the end on eventeo: 0 `sorry`,
  no forbidden construct, nothing in his namespace, his package at the pinned commit with a clean status,
  `#print axioms`: the three standard ones.
- **Audit A10** (a fresh agent, 10 minutes; `LEAN610/conj10/AUDIT.md`, evidence `LEAN610/conj10/audit/`):
  rebuild from the mirrors with his repository fetched fresh; `diff -r` of Lake's copy against an independent
  clone at the pinned commit: identical; upstream `Statements.lean` and `Basic.lean` unchanged at HEAD
  `8849265`; the theorem's stored type is literally `Niceness.conj10`; all 227 `Niceness.*` constants come from
  his modules; his statement agrees with his prose; content: |A_b| ≥ b/2 > 0 (`card_cong_lower`); toy checks at
  b = 8 in Lean (I₈ = {16..22}, A₈ = {20, 21}, balanced: {21}). The audit's checklist was met.
- **Departures from the written proof** (`C10/PROOF.md`), each proved on paper in the design first: I_b
  through sixth powers; the congruence by additive characters modulo b − 1; the two-coefficient inverse theorem
  from Theorem A; the low-half local factor through base b/2; dyadic rationals through the core's b-smooth
  dichotomy; natural-number levels; inversion on ℤ/(b + 1); C(2m, m)²·4m ≥ 16ᵐ instead of Wallis.
- **Verdict.** Conjecture 10 is closed in the sense of its author's repository: his Lean statement is proved.
  Second of the twelve proved here against his own statement (after `conj7`). Noted, not pursued
  (`LEAN610/IDEAS.md`): the same proof would cover every even base with b mod 5 ≠ 1; B = 2^60000 with one sharper lemma. (Done the same day: LADDER.1, `Ladder.conj10_even`.)

## LEANC.X Theorems B and C exactly as written proved in Lean 4 and audited: the whole digit-sum theorem is machine-checked (2026-12-11 18:43–20:50 UTC; eventeo; `LEANC/digitsum-exact/`)

- **What.** Lake package `digitsum-exact` (library `DigitSumExact`, 15 modules, 4,107 lines) on the generic core
  of `digitsum-crude` and on `weyl-top`: `theoremB_i`, `theoremB_ii`, `theoremB_iii`, `theoremB_bracket` (§0.3);
  `theoremC`, `theoremC'` (any H), `theoremC_large` (the Remark), `theoremC_tendsto`, `theoremC_gaussian` (§0.4);
  `U_gaussian`, `epsU_le` (Lemma 8.1, with interval integrals and the Gaussian Fourier transform);
  `Threshold` (x₀, B₀), `Lambda` (λ_b), `Params` (the eight standing inequalities, `exact_coreHyp`), `Eadd`,
  `Edge` (§9.3), `Range` (§10.2); `Numbers` (§11: 19 statements, the thresholds for d = 2…6 to two decimals,
  the parameter tables, D = 228 and 370, W_low at 2^1366 and 10^411, the least powers, `theoremC_d3`); and my
  addition `Headline`: `digit_sum_local_limit` and `digit_sum_local_limit_gaussian` (for fixed b ≥ B₀(d), P, C:
  |count − m·R_P(s)·U_w(s)| ≤ ε·m·R_P(s)·U_w(s) for all large m and all s with |s − c_w| ≤ C·b·√w; and with the
  Gaussian density).
- **How.** Skeleton X0 (14 minutes: 17 definitions, 67 statements, with a clause-by-clause comparison of the final
  statements against §0.3, §0.4), then six legs in linked clones, two at a time: X1 the local limit theorem
  (29 minutes; the design's riskiest module), X2 thresholds, λ_b, parameters, error bound (23), X3 edge average
  and Theorem B (38), X4 range and Theorem C (33), X5 the numbers (22; every one certified by `norm_num` with
  rational bounds, the module compiles in ten seconds), X7 the headline corollaries and the README (10). About
  1.8 million subagent tokens. **No statement of the skeleton was changed by any runner**; every written
  inequality of Lemma 7.4, §9.3, §9.4, §10.2 is true in Lean as written; no number of §11 was found wrong.
  My checks: `sorry` counts and forbidden constructs after every hand-back; at the end 0 `sorry`,
  `lake env lean Check.lean` with the three standard axioms for 31 statements; the compiled `theoremC` and
  `digit_sum_local_limit` read against the written statement and my own.
- **Audit X6** (a fresh agent, 21 minutes, 288k tokens; `LEANC/digitsum-exact/AUDIT.md`, artifacts in
  `LEANC/digitsum-exact/audit/`): rebuild of the three packages from the mirrors, exit 0; 34 statements on the
  standard axioms; Theorem B, Theorem C, the Remark and Lemma 8.1 equivalent to the written text clause by
  clause (the η clause of Theorem C, `theoremC_gaussian`, `theoremC_tendsto` stronger); `params` against §0.3
  symbol by symbol: no discrepancy; every number recomputed in Python: agreement; hypotheses of `theoremC`
  discharged in Lean for P = X³, b = 2^1366 in both cases; headline statements true and non-trivial, with one
  caveat for the reader (an empty window at C = 0 when w(b − 1) is odd). No Lean counterpart: the "≈"
  approximations, x₀ beyond two decimals, some intermediate remarks of §11.
- **Verdict.** The exact package meets its definition of done; with it Theorem A, Theorem C with cruder numbers, and Theorems B and C as written are all in Lean. Total: about 10,300 lines of Lean in three packages (1,000 + 5,200 + 4,100), one design document
  of 20,000 words, 21 agent legs (1, 20), about 5.5 million subagent tokens.
- **What this changes.** The digit-sum theorem of `C10U/PROOF.md` no longer rests on AI readings of a long
  written proof. Left for a human: to read the Lean statements and the definitions they use, and the question
  of priority.

## LEANC.C The digit-sum theorem with crude constants proved in Lean 4 and audited: the generic core and `crude_C` (2026-12-11 17:13–19:13 UTC; eventeo; `LEANC/digitsum-crude/`)

- **What.** Lake package `digitsum-crude` on top of `weyl-top` (Lean v4.36.0, Mathlib v4.36.0), 5,202 lines:
  library `DigitSumCore` (15 modules: the product formula for digit-product functions, the local factor φ with
  ρ = 24/25 and τ = 1/(b + 1) for b ≥ 10, the envelope, arc mass, the transfer from Theorem A, the dichotomy for
  rationals with b-smooth denominators, the law U_N, the model and its exact inversion on ℤ/(w(b − 1) + 1), the
  comparison, the generic Theorem B: `core_main`, `core_B`, `core_rel` under a structure `CoreHyp` of
  inequalities between naturals, with Theorem A as the hypothesis `InvTop d a e c f`) and library `DigitSumCrude`
  (symmetry, unimodality, moments, maximum and flatness of U_N by finite sums only; the crude parameters;
  `crude_C`; `crude_C_tendsto`).
- **Statement of `crude_C`.** d ≥ 2, g = 2e_d + f_d, b ≥ 2^(2g(2⌈log₂ g⌉ + 3)) and b ≥ 2^(2a_d + c_d + 4) (2^220, 2^1380,
  2^8284 for d = 2, 3, 4), P ∈ ℤ[X] of degree d, 1 ≤ ℓ ≤ b^a′, P ≥ 0 on ℕ, |γ_i| ≤ H, m ≥ (dH)², w = digits of P(m),
  D = 2g(⌊log₂ b⌋ + 2)(a′ + max(1, ⌈log_b w⌉) + 5), w ≥ 10¹²D², 25(2s − w(b − 1))² ≤ b²w: the count over
  {m₁, …, m₁ + m − 1}, m₁ ≤ 1, equals m(b − 1)ν(s)U_w(s)(1 + ϑ) with |ϑ| ≤ 4·10⁵·D/√w; (b − 1)ν = R_P(1 + η),
  |η| ≤ (b − 1)/m; count 0 when R_P(s) = 0.
- **How.** A relay on eventeo, each runner in its own clone with the Mathlib directory linked: the design
  (`LEANC/BLUEPRINT.md`, one agent, 72 minutes, 560k tokens); skeleton C0 (13 minutes: 42 definitions,
  111 statements, 99 `sorry`); then eight legs, two at a time: C1 `Compare`, `Generic` (27 min), U1 the four
  uniform-sum modules (27), C2 `Dist`, `Fourier`, `Arc` (12), C3 `Uniform`, `Model` (17), C4 `Phi`, `Envelope`
  (19), C5a `Basic`, `Residue`, `PolySize` (14), C5b `Smooth`, `Transfer` (11), C6–C8 `Params`, `Main` (33).
  About 2.0 million subagent tokens for the proofs, 0.56 million for the design. Every hand-back checked by me
  on eventeo (`sorry` counts, forbidden constructs, at the end `lake env lean Check.lean`: the three standard
  axioms for ten statements).
- **What the relay found in the design.** Two statements false as printed (a missing range clause in
  `chiJ_expansion`, `chiMod_coeff`) and five missing positivity hypotheses, all caught by the skeleton's runner;
  after that **no statement was changed by any runner**: the structure `CoreHyp` and every interface held. The
  nine departures from the written proof (D1–D9) went through as written or by shorter routes (the arc lemma
  with constant 1; the envelope sum without parity cases).
- **Audit C9** (a fresh agent, 9 minutes, 197k tokens; `LEANC/digitsum-crude/AUDIT.md`, artifacts in
  `LEANC/digitsum-crude/audit/`): rebuild of both packages from the mirrors in its own root, exit 0, no Mathlib
  file compiled; axioms standard; `crude_C` and `Dcr` character for character the blueprint's Appendix B;
  against the written Theorem C: weaker by design (window b√w/10; thresholds; w ≥ 10¹²D²; D; no Gaussian form),
  not comparable in the error term (smaller than the written one once w > 2.3·10⁶² at d = 2, b = 2^220),
  stronger in needing no a′ ≤ log₂ b; nothing vacuous (P = X², b = 2^220: g = 10, D = 26,640, w ≥ 7.1·10²⁰,
  ϑ ≤ 0.38); toy checks compiled in Lean (`dsum`, `U 2 2 1 = 1/2`, `U 3 2 2 = 1/3`, `RP 4 X² 1 = 2`,
  `RP 11 X² 3 = 0`, `nu`); thresholds recomputed.
- **Verdict.** The crude package meets its definition of done. My estimate was two to four weeks; it took two
  hours from the design's arrival. What a human now has to trust for this theorem: Lean's kernel and Mathlib,
  and that the Lean statement and its definitions (about forty lines) say what is claimed.
- **Opportunities noted by the runners** (`LEANC/IDEAS.md`, unverified, for the research cycle): a lower base
  threshold at the price of a larger D (the exponent κ of condition (K)); the comparison needs only b ≥ 10;
  W_low about four times smaller; Lemma 10.1 from m ≥ max(2H + 1, H(d − 1)²); the elementary flatness bound
  works for any window below one standard deviation.

## LEANC.A Theorem A (the inverse theorem for the top coefficient, explicit exponents) proved in Lean 4 and audited (2026-12-11 16:03–16:44 UTC; eventeo; `LEANC/weyl-top/`)

- **What.** Lake package `WeylTop` (Lean v4.36.0, Mathlib v4.36.0): `WeylTop.top_coefficient_inverse` (d ≥ 1, real
  coefficients γ₀…γ_d, M ≥ 1, 0 < δ ≤ 1: |Σ_{m<M} e(P(m))| ≥ δM ⟹ ∃ 1 ≤ Q ≤ 2^(a_d)δ^(−e_d), ‖Qγ_d‖ ≤
  2^(c_d)δ^(−f_d)M^(−d)), with `expo` the recursion of `C10U/PROOF.md` §0.2; `expE_closed`, `expF_closed`,
  `expo_table` (d ≤ 6, by `decide`), `expo_props` (g_d ≥ 10, f_d ≥ e_d, f_d ≥ d, e_d + f_d ≥ 8 for d ≥ 2).
  Modules: Basic 187, Expo 187, VanDerCorput 127, Vinogradov 120, Main 353 lines.
- **How.** One formaliser (brief `LEANC/BRIEF-A.md`): 33 minutes, 271k tokens, nine local commits (skeleton
  with `sorry`s at 16:09; Lemmas 1.1–1.4 at 16:17; the induction at 16:28; Lemma 1.5 at 16:33). My check of the
  hand-back on eventeo: no forbidden word in any source; `lake env lean Check.lean` prints
  `[propext, Classical.choice, Quot.sound]` for the five statements; the main statement is the brief's.
- **Audit** (a fresh agent, brief `LEANC/BRIEF-AUDIT.md`, 10 minutes, 144k tokens; `LEANC/weyl-top/AUDIT.md`,
  logs `LEANC/weyl-top/audit/`): rebuild of the mirror in its own checkout, exit 0, "Build completed successfully
  (18262 jobs)", no Mathlib file compiled; axioms as above; `expo` = the written recursion for every d ≥ 1 (proof
  by induction; Python agreement for d ≤ 40); every difference from the written statement equivalent (Q ∈ ℕ;
  γ : ℕ → ℝ; `δ⁻¹ ^ n` = (δ⁻¹)ⁿ; `distInt x = |x − round x|`); content at d = 2: γ₂ = 1/4, M = 4000, δ = 0.7 gives
  |S| = 2828.4 ≥ 2800, bound 0.0348 with Q ≤ 130, so 4 | Q (re-derived by me by hand).
- **Routes that differ from the written proof** (statements unchanged): d = 1 by the chord bound |e(x) − 1| ≥ 4‖x‖;
  f_{d−1} ≥ d − 1 from the recursion directly; Lemma 1.2 allows ε = 0. **Not proved:** the side remarks of
  Lemma 1.5 (which entry of each maximum is largest; closed form of g_d; monotonicity).
- **Opportunities noted** (`LEANC/IDEAS.md`): δ ≤ 1 is redundant in Theorem A; the d = 1 case has a factor 2 of
  slack that integer exponents cannot carry. Neither changes a threshold (for cubes the threshold is set by
  x₀(g), not by 2^(2a+c+4)).
- **Verdict.** Package A meets its definition of done. My estimate was one to two days; it took under an hour
  including the audit. Theorem A needed no analysis outside Mathlib's elementary library; the two packages for
  Theorems B and C do (a local limit theorem, product formulas, many numerical inequalities), so I do not scale
  their estimates by this ratio yet.

## C10U.1 One self-contained proof of the digit-sum theorem: written, read four ways, repaired (2026-12-11 14:45–15:22 UTC; ivory; `C10U/`)

- **Why.** To have one self-contained proof and statement. The theorem was proved across seven files in layers of "used unchanged" and "replaced"
  (34,000 words). Done-criteria fixed first: `C10U/SKETCH.md`.
- **What exists.** `C10U/PROOF.md` (15,400 words; first version `PROOF-v1.md`): **Theorem A** (inverse theorem for
  the top coefficient of an exponential sum with a polynomial phase, explicit exponents, every degree),
  **Theorem B** (the local limit theorem for s_b(P(n)) on an interval of n), **Theorem C** (the final statement:
  for d ≥ 2, every integer b ≥ B₀(d), every P ∈ ℤ[X] of degree d with leading coefficient ℓ ≥ 1 and P ≥ 0 on ℕ, all
  0 ≤ n < m: the count of n with s_b(P(n)) = s is m·R_P(s)·U_w(s)·(1 + η)(1 + ϑ) in the central window, with explicit
  ϑ, η → 0; a remark gives the range w ≥ max(b, 2^a′) for any leading coefficient). Nothing is cited but classical
  facts (A0)–(A10) of its appendix. `check.py` (exit 0, 34 s) re-verifies every exact identity at toy size, the
  exponent arithmetic of Theorem A for d ≤ 6, every numerical inequality at extreme parameters, B₀(d) and the
  tables. No mathematics was added and no constant re-tuned.
- **Who did what.** Prover: one agent, 21 minutes, 430k tokens, from my brief (statements fixed by me;
  `BRIEF-PROVER.md`). **Readings of the unified text:** (1) mine, every section line by line, every constant of
  §§1–11 recomputed: no error found; I passed one wrong decimal (15·ln 13.62) and four sentences that were false
  as written. (2) Cold checker A (5 minutes, allowed to open only `PROOF.md`; analytic half, §§1–7): **no
  error and no gap**; own experiments (`checkA/`: Theorem A's arithmetic to d = 7, the arc lemma by brute force
  over 2,025 cases, the dichotomy at twelve bases, every rounded constant two digits further). (3) Cold checker B
  (5 minutes, same rule; §§7–11 and the assembly): **no error and no gap in Theorems B and C**; three slips;
  own experiments (`checkB/`: exact U_N against the Gaussian at seven bases, the edge average on 400 instances,
  part (ii) in 60-digit decimals, the range grid, the lemma on m₀(P) over 136,440 cases). (4) Outside referee
  GPT-6.2 Astra, $1.01 (`ADVISOR/2026-12-11-c10u-referee.md`): all seven parts "correct"; "no missing specialist
  estimate or unverified substantive lemma hypothesis"; four sentences false as written on which nothing
  depends; notation collisions; a sharper remark (the cap on the leading coefficient can be replaced by
  w ≥ max(b, 2^a′)); a more careful description of the 2011 paper.
- **Slips the consolidation exposed in the sources** (none changes a theorem): `C10D/PROOF.md` used
  b²/(b² − 1) ≤ 1 + 10⁻¹⁰⁰ without a reason (true since ln b > 151) and took "x₀(g) ≥ 151" from a table for d ≤ 6
  (now proved for every g ≥ 10); a value I had inserted on 12-10 was rounded the wrong way (1.0234 for 1.0233…);
  `C10/PROOF.md` counted two rationals in an arc that holds one.
- **Repairs applied by me** (first version kept; script re-run, exit 0): the false sentences (the sum of a product
  envelope; the centred one-digit identity at non-zero integers; "=" for "≤"; the sign of a derivative below 7);
  the parameter 17Y renamed c_ρ; "b-smooth" defined for integers; laws on integer points; prerequisites (A0);
  bracketed test labels declared evidence, not premises; §0.6 quotes the 2011 problem and says what that paper
  proves; the remark with the explicit range; rounded values restated as inequalities.
- **Done-criteria** (`SKETCH.md`): (a) my reading, (b) two cold checkers, (c) outside referee, (d) repairs with
  the first version kept and the checks re-run: all met. Rule 3 (an error in a source that changes the theorem):
  did not occur.
- **What it still is not.** Read by a human; formalised; a statement below B₀(d), outside the window, or for
  integer-valued polynomials with rational coefficients. The constants of Theorem A cannot be tested at
  reachable sizes; its proof is two pages and was read by four readers.
- **Cost.** Subagents: three (prover, two checkers). Outside model $1.01 (December $7.43 of $10).

## C10B.1 The digit-sum theorem in every integer base above the threshold, not only prime powers (2026-12-11 05:43–06:09 UTC; ivory; `C10D/PROOF-ALLBASES.md`)

- **What was established (written, not in Lean).** Theorem S_P and Corollary S_P of C10D.1 hold for every integer
  base b ≥ B₀(d) (e^151.38, e^946.23, e^5650.73 for d = 2, 3, 4) with the same statement, except that the number of
  edge positions D becomes D_b = D + ⌈λ_b·K₁⌉ − K₁, λ_b = max over primes p | b of ln b/(v_p(b)·ln p) (1 for a prime
  power, log₂ b exactly when b ≡ 2 mod 4). At d = 3 (a′ = 0, A = 1): D_b = 167 + ⌈61λ_b⌉: 228 for prime powers, 370
  for powers of ten. The clean condition "w ≥ b" still suffices; for fixed b, D_b = O_b(ln w).
- **Why it is short.** `C10S3/PROOF-PRIMES.md` §1 had already audited every lemma for "any integer b"; the prime
  power is used in one lemma only, the dichotomy for a rational r of denominator ≤ b^K against the points J/(b − 1)
  (SP Lemma 6.3ᵖ). Its general form (Lemma 6.3^b): if r − J/(b − 1) has only primes of b in its denominator, bⁱr
  reaches J/(b − 1) modulo 1 from i ≥ λ_bK on (instead of K); otherwise ‖bⁱr − J/(b − 1)‖ ≥ b^(−K−1) for every i, with
  the same recurrence; at most one J is of the first kind (gcd(b, b − 1) = 1). Only the first index moves, so the
  middle positions must start at D_b ≥ λ_bK₁; every other inequality is monotone in D.
- **Kill criteria** (`C10D/SKETCH-ALLBASES.md`, written first). K1 (no other use of the prime power): passed, by
  the checker's audit and SP §1. K2 (the lemma by brute force at composite bases): passed twice
  (`C10D/check_allbases.py`: every reduced r and every J at 17 (b, K) pairs, strided at 4 more, 600,000 pairs,
  61 s; the checker's own program: 14 pairs exhaustively and bases up to 2310, up to 37 million pairs a run; no
  violation; the stabilisation index equals max_p ⌈⌊K·log_p b⌋/v_p(b)⌉ ≤ ⌈λ_bK⌉). K3 ("w ≥ b" survives): passed
  (the chain of §3; grid `[§C]`, margins ln(λ/10⁻³) ≤ −56, ln(W_low,b/w) ≤ −134).
- **Readings.** Written by me (the first proof in this line not written by a prover agent). One independent
  checker that saw only the proofs (16 minutes, `C10D/check5/`): **"no error found"**; the audit of every step that
  uses arithmetic of the base; every constant of §3 recomputed; exact identities and the edge-aware model at
  bases 6, 10, 12, 15; three wording slips (O_b(ln w) for fixed b, not O((ln w)²); the worst-case number is a value
  at the threshold, not a bound; equality λ_b = log₂ b iff b ≡ 2 mod 4), repaired by me (`PROOF-ALLBASES-v1.md`
  kept). My brief asked the checker to prove the lemma before reading it, which it could not do since the lemma
  is in the file it had to read first; it derived the exact index independently instead. **No outside referee** (the extension is two pages and its one lemma is elementary).
- **What it is not.** A statement below B₀(d); a result any human has read; anything for the search.

## L7.10 Literature sweep #10, 2026-12-06 to 2026-12-11: the inverse theorem's statement is in Tao's notes; nothing found for the local limit theorem (2026-12-11 05:46–05:58 UTC; one agent, 10 minutes; `L7/BRIEF-2026-12-11.md`, `L7/2026-12-11.md`)

- **Statement A (the top-coefficient inverse theorem of C10D, Part I): known in shape.** T. Tao, *254B Notes 1:
  Equidistribution of polynomial sequences in tori* (2010; *Higher order Fourier analysis* §1.1): Lemma 10 (the
  Vinogradov lemma), **Exercise 21 (the top coefficient only: a non-zero k ≪ δ^(−O(1)) with ‖k·α_s‖ ≪ δ^(−O(1))/N^s)**,
  Lemma 11 (all coefficients); the route is ours. I read the page myself (the three statements and the sentence
  "The above exercise only controls the top degree coefficient…"): confirmed. Explicit, ε-free exponents for every
  degree were not found; the classical explicit inverse theorems (Baker 1982, corrected 1992; Baker–Chen–
  Shparlinski 2024; Hu, arXiv:2609.02478) have exponent about d with N^ε losses and δ above a power of N.
  A Lean statement of the same theorem with unspecified constants was merged into TauCetiProject/TauCetiRoadmap on
  2026-12-01 (pull request 3267; verified by me through the GitHub API).
- **Statement B (the local limit theorem of C10D, Part II): not found**, for any degree ≥ 3, in any base; nothing
  from 2025–2026. For squares no written theorem over ℤ with a quotable main term was found (only a claim that the
  methods permit it, and Morgenbesser 2010 for ℤ[i], not read), so there is no published main term to compare with.
- **A lead, not verified:** the 2011 paper's own "q large" hypothesis may come from the same mechanism as ours (the
  L¹ norm of the digit function's Fourier transform is q^(o(λ))); to be read in the paper before any description
  of where our mechanism comes from.
- **Not read this week:** every source that is a PDF only (Green–Tao 2012, the Drmota–Mauduit–Rivat papers,
  Baker–Chen–Shparlinski). The agent's attempt to extract PDF text with `uv run --with pypdf` was declined by the
  harness; it stopped, and I have not tried another route.
- **Listings:** arXiv math.NT (195), cs.DS (137), cs.CC (89) for the week: nothing on digits of polynomial values
  or on joins. Mesa 26.3.2 (2026-12-09) fixes an RDNA4 code-generation bug: "aco/sched_vopd: fix
  independence checks. We must ignore potential byte offsets." (commit `1346a1a` on the 26.3 branch, read by me from
  the branch's log; Cc: mesa-stable, no Fixes tag, so every earlier stable version has it, 26.1.6 included); found
  through wrong results in an unrelated workload on an R9700. Our device tests passed on the RX 9070 XT at 26.1.6
  on 2026-12-03, so nothing suggests our kernels are affected. Dan's repository unchanged at `8849265`.
- **What changed here because of it:** Part I is now described as the explicit-constant version of a known
  statement, in `C10D/PROOF.md` (I.3), `FINDINGS.md`.

## C1.0 Conjecture 1 at base 32: counter adapted and validated, prediction frozen, count launched on the M4 (2026-12-10 05:55–06:28 UTC; one engineer, 33 minutes; `C1/`)

- **What runs.** The pair-balanced level counts Q_j(32) for (n, n²): 338,267,855,850,524 candidates
  (n from 1,125,899,906,842,624 to 6,369,051,672,525,772, 11 + 21 digits, n ≡ 0 or 30 mod 31), in 720 restartable
  pieces, six processes at low priority on the M4, in a run directory there. Launched
  2026-12-10T06:17:55Z; after ten minutes 7.93 × 10⁸ candidates/s (7.6 ns per candidate per process), no error
  line; expected finish about 2026-12-15 05:00 UTC. Collect with `bash C1/src/collect32.sh` (it deletes
  nothing on the M4); it has been tested on synthetic input only.
- **The counter** (`C1/src/pairs.c`, from C8's): sixteen 4-bit fields fill the 64-bit word. The argument the
  counter relies on (no field above 14 on the counted path) holds; the side argument of C8's README (a total
  below 2⁶⁴) does not hold at sixteen fields and is not relied on: every counted verdict is redone exactly
  (`C1/NOTES.md`). Base 16 has no candidates at all (no length split), so it cannot serve as a check.
- **Validation before the count** (`C1/README.md`, `C1/runs/`): bases 12, 14, 18, 20 in full against the Python
  reference, equal; base 24 in full (7,617,937,806 candidates) identical to C8's log line for line; base 32, five
  windows of 2.7 × 10⁸ candidates with every candidate through the exact path, on ivory and on the M4: no
  MISMATCH, equal checksums and histograms; one window of 2.1 × 10⁶ candidates against pure Python, equal. Not
  exercised at base 32: a root of level 0 or 1 (none fell in a window; same code as at bases 24–30).
- **Prediction frozen at 2026-12-10T06:17:20Z**, 35 s before the launch (`C1/model/pred_v3_b32.txt`, hashes in
  `pred_done_b32.txt`): Q₀ = 1,594.03, Q₁ = 96,475.39, m(m − 1)Q₀/(4Q₁) = 0.9914; total pair-balanced 15,132,298.
  My brief named `edge_model3.py` as the frozen model; that file was written after the base-30 count. The engineer
  froze the right one (`edge_model2.py 32 3`, the run behind base 30's prediction); the other gives the same
  numbers at the same setting (`model/check_model3_b32.txt`, checked by me). Rule 1 of `C1/SKETCH.md` corrected.
- **Verdict rules** (fixed before the count, `C1/SKETCH.md`): pooled last step over bases 30 and 32: deficit if
  ≤ 1 − 3σ, none at the level measured if within 2σ of 1. Nothing is known yet.

## C10D.1 The digit-sum local limit theorem for every degree and every integer polynomial; the cube threshold at e^946 (2026-12-10 05:50–06:26 UTC; ivory; `C10D/`)

- **What was established (written, not in Lean).** `C10D/PROOF.md`. Part I, **Proposition W_d**: if
  |Σ_{0≤m<M} e(P(m))| ≥ δM for a real polynomial of degree ≤ d with coefficient γ_d at m^d (any M ≥ 1, 0 < δ ≤ 1), some
  1 ≤ Q ≤ 2^(a_d)·δ^(−e_d) has ‖Qγ_d‖ ≤ 2^(c_d)·δ^(−f_d)·M^(−d); (a, e, c, f) = (6, 2, 16, 6), (31, 10, 74, 26),
  (129, 42, 403, 134), (518, 170, 2087, 690) for d = 2…5; e_d = (2/3)(4^(d−1) − 1), f_d = (d − 1)e_d + 2d. Part II,
  **Theorem S_P and its Corollary**: for d ≥ 2, P ∈ ℤ[X] of degree d, leading coefficient 1 ≤ ℓ ≤ b^a′ (a′ ≤ log₂ b),
  P ≥ 0 on ℕ, prime power b ≥ B₀(d) = e^151.38, e^946.23, e^5650.73 (d = 2, 3, 4), m ≥ (dH)², w the digit length of
  P(m): #{0 ≤ n < m : s_b(P(n)) = s} = m·R_P(s)·U_w(s)·(1 + η)(1 + ϑ) in the window |s − c_w| ≤ C·b·√w,
  C ≤ 0.33√(ln w), with |ϑ| ≤ 25(C + 1)D/√w + 0.43w^(−1/3) + 1.48b^(−1/2)w^(−0.0465), |η| ≤ (b − 1)/m, for w ≥ b (or
  W_low ≤ w < b and (C + 1)D/√w ≤ 10⁻³); 0 when R_P(s) = 0. At d = 3, a′ = 0: D = 228 (was 1874) for w ≤ b,
  ≤ 67.6·log_b w + 190.1 beyond; W_low(1, b) = 456 + 63⌈88.77·log₂ b⌉. It contains C10F.1's statement.
- **Whose idea.** Mine, this morning, from re-reading S3 §4 and §7 and C10 §4: (1) the polynomial enters the cube
  proof only through the transfer lemma; (2) that lemma uses only the top coefficient, while the constants 78 and
  232 it quoted are those of the second coefficient (Step 4 of C10 Proposition 4.5); Steps 1–2 give an induction
  on the degree for the top coefficient (`C10D/SKETCH.md`, with kill criteria K1–K4; my recursion
  `C10D/director_w.py`: f = 8, 36, 176, thresholds e^190, e^1190, e^6895). The prover's: Dirichlet's lemma in the
  small-M case, which lowers f_d by e_d (thresholds e^151, e^946, e^5651); the parameter τ₁ that keeps the edge
  mass under control for large leading coefficients; the lemma m₀(P) = (dH)². Two numbers in my sketch were
  mis-evaluated (e^152, e^6600 for my own recursion) and are corrected there with a note.
- **Probe before the prover** (`C10D/probe.py`, `probe_1.out`–`probe_3.out`; 400,000 random n per case): no
  off-lattice value in any case; with E edge digits kept at each end and the middle uniform, the total-variation
  distance from the sample falls toward the sampling noise as E grows for nine (base, P) cases, degrees 2–5,
  bases 6–27, non-monic and composite included (table in `SKETCH.md`); one row measured nothing (an interval of
  4,915 integers) and is marked so.
- **Readings.** Prover: one agent, 18 minutes, 304k tokens. **Mine:** Part I line by line against my own
  derivation (every exponent, both hypotheses of Lemma 4.1, the table to d = 4 by hand); every changed inequality
  of Part II recomputed (parameters at d = 2, 3, 4; items 1–7; E_small, E_big; §8.4 at D ≥ 60; (iii); m₀(P); the
  Corollary's chain); my own list of every place where S3, SP, NX use a numerical size: no error found. **I did
  compute the logarithmic derivative in II.7, saw that it is negative only from x > 5, and did not record that
  the text said "x ≥ 4"**: the referee did. **Outside referee** GPT-6.2 Astra, $1.01
  (`ADVISOR/2026-12-10-c10d-referee.md`): Part I "correct"; Part II correct with two numerical arguments to
  repair (D ≥ 60 was only true for the table's exponents, the abstract input allowed D = 54; the derivative
  claim); the audit "correct for the imported analytic steps", with S3 §8.5's two base-dependent facts to
  re-justify; the corollary's cap a′ ≤ log₂ b made explicit; a qualified answer to the 2011 problem (prime-power
  bases, ℤ[X], the central window, effective). **Independent checker** (one agent that saw only the proofs,
  7 minutes, `C10D/check2/`): **"no error found"**; re-derived the induction before reading it (same recursion);
  Table I to d = 7 in exact integers; the audit list ("no place is missed"); the same D = 54 slip; adversarial
  polynomials (bX³, (b − 1)X² + 1, non-monotone); exact identities at bases 3–9 to 6·10⁻¹³; exact laws over 10⁵
  values. (It wrote one scratch file with a shell heredoc instead of the file tool and said so.)
- **Repairs applied by me** (`PROOF-v1.md` kept): Input W requires e + f ≥ 8; r from the exact bound; S3 §8.5's
  two facts re-justified; "decreasing for x > 5"; "degree at most d"; the table's rounding directions
  (1.14·10¹² → 1.141·10¹²; W_low 7,634,859 at the exact threshold, 7,634,922 at the rounded one); a remark for
  leading coefficients above b^⌊log₂ b⌋; II.8's grid ratios marked as observations. `check.py` re-run by me before
  and after: exit 0.
- **Kill criteria.** K1 (induction closes): passed. K2 (no lower coefficient, coprimality or monotonicity
  needed): passed, confirmed by both outside readings. K3 (agreement with `C10S3/PROOF-NX.md` at P = X³): passed
  (same statement, smaller constants). K4 (probe): passed before the prover started.
- **What it is not.** Read by any human; in Lean; a statement about bases below e^151 (d = 2), e^946 (d = 3) or
  about bases that are not prime powers; about integer-valued polynomials with rational coefficients; about the
  tails; anything that changes the search.
- **Cost.** Subagents: one prover, one checker; outside model $1.01 (December $6.42 of $10).

## C10F.1 The digit sum of cubes in a fixed base, prime-power bases, and all n ≤ m (2026-12-09 05:42–06:23 UTC; ivory; `C10S3/`)

- **What was established (written, not in Lean).** (1) `PROOF-PRIMES.md`: Theorem S₃ holds for every prime power
  b = pʲ ≥ B₀ = e^10812.159… = 2^15598.648… (same parameters and constants; "dyadic" becomes "denominator a power of p";
  odd-b versions of three local lemmas). (2) Corollary F: with A := max(1, log_b w) it is a local limit theorem in a
  **fixed** base: |ϑ| ≤ 25(C + 1)D/√w + 0.43w^(−1/3) + 1.48b^(−1/2)w^(−0.0465), D ≤ 563·log_b w + 1563 for w ≥ b; for
  W_low(1, b) ≤ w < b it needs 1874(C + 1)/√w ≤ 10⁻³ as well. (3) `PROOF-NX.md`: the same for n uniform on {1, …, m} (w the
  number of digits of m³; cubes padded with leading zeros; the transfer lemma loses b^κ₀, κ₀ = 1, absorbed by the
  existing slack in D) and for sub-intervals of length ≥ m/b: #{n ≤ m : s₃(n) = s} = m(b − 1)ν_m(s)U_w(s)(1 + ϑ),
  (b − 1)ν_m(s) = R(s)(1 + η), |η| < b^((4−w)/3).
- **Whose idea.** Mine: that Theorem S₃, stated for every real A with a base threshold free of A, already covers a
  fixed base when A = log_b w (`C10S3/FIXED-BASE.md`, with its kill criterion; I had reported the opposite on
  12-08), and that prime bases are what the literature's setting needs. The prover's: the audit and the odd-b
  lemmas, and one correction to my note (the case w < b). The outside referee's: the route to n ≤ m by padding.
- **Literature (`L7/2026-12-09-dmr-problem2.md`, one agent, 4 minutes; their preprint read in full).** Drmota,
  Mauduit, Rivat 2011: Theorem for primes q ≥ q₀(d) (q₀(3) ≤ e^2183 by their Remark 1), constant depending on α;
  Problem 2 (the number of n ≤ x with s_q(P(n)) = k near the mean) "remains open for d ≥ 3"; nothing later found
  (52 citing papers; arXiv to 2026-08; nearest: Spiegelhofer 2023, parity of the binary digit sum of cubes). A
  negative search, not a priority determination.
- **Readings.** `PROOF-PRIMES.md` (one prover, 17 minutes): mine, line by line, constants recomputed with
  their direction: no error; outside referee GPT-6.2 Astra, $0.79 (`ADVISOR/2026-12-09-c10f-referee.md`): both
  claims correct, "no hidden deterioration" in A, two justifications repaired (the reason for (iii); a mis-stated
  logarithmic derivative, which I had not checked); independent checker (`C10S3/check3/`): **"no error found"** on
  both claims, with the list of every place where A enters; experiments: the dichotomy lemma on 9.9·10⁶ (r, J)
  pairs for prime powers up to 343 (threshold sharp), the odd-b envelope in exact rationals, |φ₁| ≤ 0.8270 for
  every b from 64 to 5000, Lemma U* at odd b, Corollary F's arithmetic at 80 digits for 968 values of A up to
  10⁶, and the exact law in the fixed bases 7 and 8 (TV 0.129 → 0.048 for w = 9 → 27 at b = 7) and by sampling at
  b = 127 (0.052, 0.026, 0.0155 at w = 30, 120, 480; 0.857 without the cube-residue factor). `PROOF-NX.md` (one
  prover, 8 minutes): mine, line by line: no error; independent checker (`C10S3/check4/`): **"no error
  found"**, two cosmetic points; padded identities exact to 2·10⁻¹³ on 14 intervals; the length condition in exact
  integers on 10,246 cases (κ₀ = 3 would fail, 4 is needed for sub-intervals); every parameter margin at 60
  digits (least: 0, as stated, then 0.155); TV on [1, m] decreasing in w at b = 7, 8, 67. No outside referee for
  this file (its route was the referee's).
- **Repairs applied by me** (`PROOF-PRIMES.md`, `PROOF-NX.md`; the provers' texts kept as `…-v1.md`): two
  justifications and five cosmetic points; check scripts re-run, exit 0. No statement changed.
- **Limits.** P = X³ only; prime powers ≥ e^10812; the central window C ≤ 0.33√(ln w); rests on the chain C10 → S₃ →
  primes → n ≤ m, every link read only by AI systems. Not formalised; no human has read any of it.

## C10S3.1 Theorem S₃: a local limit theorem for the digit sum of cubes when w ≤ b^A (2026-12-08 05:42–06:29 UTC; ivory; `C10S3/`)

- **Statement proved (in writing, not in Lean).** b = 2ᵏ, k ≥ 15599; A ≥ 1; n uniform on 𝓘_w = {n : b^(w−1) ≤ n³ < b^w};
  W_low(A, k) ≤ w ≤ b^A with W_low = 2D + (K₁ + 2)⌈c₁k⌉ (A = 1: D = 1874, K₁ = 469, c₁ = 88.4, W_low ≈ 41,636·k).
  |P(s₃ = s) − (b−1)ν(s)U_w(s)| ≤ ε·(b−1)ν(s)U_w(s) + 2b^(−1.2A−3/2); for |s − w(b−1)/2| ≤ C·b√w, C ≤ 0.33√(ln w),
  (C+1)D/√w ≤ 10⁻³: ε ≤ 25(C+1)D/√w + 0.43w^(−1/3), and on cube residues the additive error is ≤ 1.48b^(−1/2) of the
  main term; P = 0 off the cube residues. Corollary: every base b = 2ᵏ with
  max(2^15599, (3 ln N)^(1/A)) ≤ b ≤ 2^√(3 log₂ N/c₃(A)), N = b^(w/3), c₃(1) = 45855.4.
- **Whose idea.** Mine: the statement (cubes alone, an interval, the lattice factor (b−1)ν(s)), the remark that the
  number of digits decouples from the base because the L¹ mass is only summed over arcs (hence w ≤ b^A and bases
  down to (log N)^ε), the J-models carrying e(J·n³/(b−1)) (`C10S3/SKETCH.md`, kill criterion first). The prover's,
  and better than my sketch: one global model Σ_J χ_J at every θ with an exact inversion (no windows, no counting
  lemma), the Dirichlet-kernel bound for the b − 2 unselected model terms, a uniform-in-b local limit theorem for
  uniform digit sums (Lemma U*), and the honest lower end W_low ≍ A²·log b instead of my constant w₀(A).
- **Probe before the proof (`C10S3/probe.py`; 2–4×10⁵ sampled n; total-variation distance between the sample and
  (b−1)ν(s)·Gaussian; no sample off the lattice):**

| b | w | TV to the model | sampling noise (rough) | TV to the model without the cube-residue factor | mean − centre |
|---|---|---|---|---|---|
| 64 | 30 | 0.084 | 0.008 | 0.857 | −21 |
| 64 | 120 | 0.042 | 0.012 | 0.857 | −21 |
| 64 | 480 | 0.025 | 0.024 | 0.857 | −21 |
| 128 | 60 | 0.050 | 0.022 | 0.662 | −35 |
| 128 | 240 | 0.034 | 0.043 | 0.662 | −34 |
| 32 | 200 | 0.031 | 0.015 | 0.646 | −10 |

  (Cube residues: 9 of 63, 43 of 127, 11 of 31.) **My slip:** the first five long runs hung in my integer
  cube-root routine (a linear search from a float estimate); stopped by PID, routine replaced by an exact Newton
  iteration and tested, runs repeated; the table is from the repeat.
- **The proof (`C10S3/PROOF.md`, one prover, 29 minutes, about 5,400 words; cites C10 and C10S by lemma).**
- **Readings.** (1) Mine, line by line, every lemma and every number of §7–§9 re-derived: no error in substance;
  I passed two unsafe roundings. (2) Outside referee, GPT-6.2 Astra, $0.68
  (`ADVISOR/2026-12-08-c10s3-referee.md`): every item correct; two repairable roundings (ln(1/0.96) rounded up;
  a bound on w^(−0.3466) used for w^(−0.3465999)); the commentary on the gap to be softened; "Theorem S₃ follows";
  not known to it in the literature. (3) Independent checker (one agent that read only the three proofs;
  `C10S3/BRIEF-CHECK.md`; scripts and outputs in `C10S3/check2/`; its hand-back is the report): **"no error
  found"**. Its experiments: the model and inversion identities exactly at toy size (errors ≤ 3·10⁻¹¹); the
  envelope by brute force (max ratio 1.000, reached only where the envelope is 1); the arc-mass lemma with random
  and adversarial position-dependent envelopes (15 cases, at most 2 strings per prefix); the dichotomy
  exhaustively and by sampling over about 2.3·10⁷ windows (0 violations; raising τ by 10⁻⁶ does fail);
  |φ₁(j/(b−1))| = 1/b exactly; Lemma U* against exact laws with N from 4 to 400 and b up to 2¹⁵ (max error 0.751
  of the bound); sampling (TV 0.086 → 0.043 at b = 64); the parameters at eight values of A and four of k
  (Φ(15598) = −0.401, Φ(15599) = +0.218).
- **Repairs applied by me at 06:29 UTC** (`PROOF.md`; the prover's text is `PROOF-v1.md`): the two roundings,
  c₃(1) = 45855.4, the commentary of §10, four clarifications; `check.py` re-run under a time limit, exit 0. No
  statement changed.
- **Limits.** Powers of two only; astronomically large bases and lengths (N ≥ 2^(1.4·10⁴·k²)); w ≥ W_low; rests on
  the inverse theorem of C10 (known in the literature without explicit constants: Green–Tao 2012, Proposition
  4.3, read today). Does not answer the fixed-base problem. Not formalised; no human has read it.
- **Harness.** The prover's first run of its check script hung (its own slow cube root); the harness declined its
  `pkill`. The process (PID 1202619 on ivory, one core at nice 19, writing nothing) was not stopped by the agent or
  by me; it outlived the 30-minute limit the prover expected and was gone by 06:42 UTC, about 40 minutes after
  it started, when the agent's session ended. The final `check.py` runs in seconds.

## C10S.1 Theorem S: a local limit theorem for the digit sum of n² and n³ in base 2ᵏ (2026-12-07 05:42–06:18 UTC; ivory; `C10S/`)

- **Statement proved (in writing, not in Lean).** b = 2ᵏ, k ≥ 36369, 4 ∤ k; Σ(n) = sum of the base-b digits of n² and
  n³, a multiple of b − 1 on A_b. |P(Σ = b(b−1)/2)/((b−1)U_b(b(b−1)/2)) − 1| ≤ 1.2·10⁷/b, U_b the law of the sum of b
  independent uniform digits; √(6/(πb))(1 − 1/b)(1 − 0.21/b) ≤ (b−1)U_b(centre) ≤ √(6/(πb))(1 + 0.21/b) for every
  even b ≥ 64. Off-centre: every s ∈ (b−1)ℤ with |s − b(b−1)/2| ≤ C·b^(3/2), C ≤ √(ln b)/5, error
  3.4·10⁴(C + 1)/√b. Comparison on the window |θ| ≤ 1/(2(b−1)): sup|χ − χ_mod| ≤ 376·b^(−1.987).
- **Whose idea.** Mine, from the literature sweep's pointer (Drmota–Mauduit–Rivat 2011 list the fixed-base digit
  sum of degree ≥ 3 as open): the statement on the lattice (b − 1)ℤ, the reduction to the window by periodicity
  (which makes the arcs at J/(b − 1) negligible instead of main terms), the threshold 0.84/b for non-dyadic arcs,
  the comparison of the two edge averages (`C10S/SKETCH.md`, kill criterion first). The prover's: one envelope
  for the true and the model factor, the sharp form of the non-dyadic lemma (every τ ≤ 1/(b + 1)), the explicit
  local limit theorem for uniform digit sums by the ζ-series of log(sin πz/πz).
- **Probe before the proof (`C10S/probe.py`; 10⁶ sampled roots of A_b at b ≤ 128, 2×10⁵ at 512; every sampled Σ on
  the lattice):**

| b | P(Σ = b(b−1)/2) | √(6(b−1)/(πb(b+1))) | ratio | mean of Σ − centre, in units of b − 1 |
|---|---|---|---|---|
| 32 | 0.19985 | 0.23678 | 0.844 ± 0.002 | −0.94 |
| 64 | 0.15648 | 0.17007 | 0.920 ± 0.002 | −0.87 |
| 128 | 0.11817 | 0.12120 | 0.975 ± 0.003 | −0.64 |
| 512 | 0.06100 | 0.06096 | 1.001 ± 0.009 | −0.81 |

- **The proof (`C10S/PROOF.md`, one prover, 12 minutes, about 4,500 words; cites the conjecture-10 proof by
  lemma and standard facts).** C10's k₀, D = 705, K₁, K₂, T = b³ unchanged.
- **Readings.** (1) Mine, line by line, every inequality re-derived as written: no error; I found two of the
  textual slips. (2) Outside referee, GPT-6.2 Astra, $0.58 (`ADVISOR/2026-12-07-c10s-referee.md`): every item
  correct; one repairable ("=" for "≤" in Lemma U (e)) and seven cosmetic points; "Theorem S follows"; no prior
  growing-base theorem known to it, nor a fixed-base one for cubes. (3) Independent checker (one agent that
  read only the two proofs; `C10S/BRIEF-CHECK.md`, scripts and outputs in `C10S/check2/`; its hand-back is the
  report): **"no error found"**. Its experiments: envelope by brute force at b = 64 … 4096 (largest ratio 0.999);
  the non-dyadic lemma exhaustively for eleven (b, K) and by sampling: the minimum over r of the window maximum is
  never below 1/(b + 1) and equals it at r = 1/(b + 1), so the lemma is sharp; bounds on D(θ) for b up to 2²⁰;
  Lemma U and the edge-average bound against exact big-integer distributions (N·max error 0.141–0.156 against
  0.2001; largest |R − 1|/bound 0.745); the centre value at b = 64, 128, 256; sampling (0.914, 0.974, 0.999); the
  arithmetic at k = 36369.
- **Repairs applied by me at 06:18 UTC** (`PROOF.md`; the prover's text is `PROOF-v1.md`): the equality sign and six
  cosmetic corrections; `check.py` re-run, exit 0. No statement changed.
- **Limits.** Rests on the conjecture-10 proof. Astronomically large bases. The sum over both powers only (the
  digit sum of n³ alone and bases other than powers of two are remarks). Does not answer the fixed-base problem.
  Not formalised; no human has read it.

## C10J.1 Theorem J: exact balance among 2ʲ blocks of the alphabet, an extension of conjecture 10 (2026-12-06 05:45–06:11 UTC; ivory; `C10J/`)

- **Statement proved (in writing, not in Lean).** b = 2ᵏ, 4 ∤ k, m = 2ʲ, 1 ≤ j ≤ k/2328 − log₂(k ln 2 + 2) (equivalently
  k ≥ k₀(j), k₀(j) ≤ 2400j + 36369). The proportion of n ∈ A_b whose b digits of n² and n³ fall exactly b/m into each
  of the m blocks of b/m consecutive labels is M_j(b)(1 + ε), M_j(b) = b!/((b/m)!ᵐmᵇ),
  |ε| ≤ 2(m + 2)(932m + 32)²/b + 220·b^(−m/6−0.4879). Also: the same for every target within C√b of the centre, and
  sup|χ − χ_mod| ≤ 175·b^(−2m/3+28/2328). j = 1 is conjecture 10.
- **Whose idea.** Mine: the statement (a ladder of levels with niceness at j = k and the odds model's b!/bᵇ as
  M_k), and the reading of which lemmas of the conjecture-10 proof carry over (`C10J/SKETCH.md`, kill criterion
  first). The prover's: ρ_j = 1 − 1/(6m²) uniform in the angles (my worry about that step did not arise), the
  exact product identity for the edge shift, the constants.
- **Probe before the proof (`C10J/probe.py`, 10⁶ sampled roots of A_b at b ≤ 128, 2×10⁵ at 512, 4×10⁴ at 2048):**

| b | P(balance)/M₁ | P(balance)/M₂ | Pearson statistic at j = 3: mean (model 7), variance (model ≈ 13.9) |
|---|---|---|---|
| 32 | 0.937 ± 0.003 | 0.921 ± 0.013 | 7.51, 17.98 |
| 64 | 0.970 ± 0.003 | 0.950 ± 0.022 | 7.16, 14.63 |
| 128 | 1.002 ± 0.004 | 1.025 ± 0.038 | 7.04, 14.11 |
| 512 | 0.998 ± 0.012 | 0.92 ± 0.23 (16 hits) | 7.01, 14.02 |
| 2048 | 0.994 ± 0.038 | (too rare to sample) | 7.00, 14.14 |

  The lowest block receives about one digit more than its share at every base (an edge effect); departures
  shrink with b. Kill criterion (a) not triggered.
- **The proof (`C10J/PROOF.md`, one prover, 11 minutes, about 3,500 words; cites the conjecture-10 proof by
  lemma and Robbins' Stirling bounds).** Envelope and L¹ norm grow by m; non-dyadic arcs with ρ_j = 1 − 1/(6m²);
  threshold T₀ = bᵐ, edge D = 233m + 8; inversion on the m-torus; the binding condition is κ = 776 ln G/ln b ≤ 1/3
  with G = m(ln b + 2).
- **Readings.** (1) Mine, line by line, every inequality of the new lemmas, §7, §8 and §9 re-derived: no error
  found, **but I missed a mis-stated inequality** (below). (2) Outside referee, GPT-6.2 Astra, $0.52
  (`ADVISOR/2026-12-06-c10j-referee.md`): every item correct, two repairable slips (Lemma 8.1′ states
  −y − y² ≤ log(1 + y), false at y = −1/2; the meant y − y² ≤ log(1 + y) gives the same bound; and 1.25331 is
  √(π/2) rounded down), three cosmetic points; "Theorem J follows, no change to its range or constants". (3)
  Independent checker (one agent that read only the two proofs; `C10J/BRIEF-CHECK.md`, scripts and outputs in
  `C10J/check2/`): **"no error found"**, three cosmetic points; experiments: envelope and ρ_j by brute force up to
  m = 4096 (the aligned angles attain the supremum, (1 − sup)·m² ∈ [0.1776, 0.1828] ≥ 1/6), arc mass at b = 8, 16,
  the edge-shift and off-centre lemmas on 6,000 exact cases each (worst ratio to the bound 0.908), §9's
  arithmetic for j = 1 … 30, sampling at b = 64, 128 (0.975 ± 0.032, 0.976 ± 0.054). It did not catch the two
  slips the referee found. Its report file could not be written (the harness declined the write; not worked
  around); this entry is the record of its verdict.
- **Repairs applied by me at 06:11 UTC** (`PROOF.md`; the prover's text is `PROOF-v1.md`): the two slips and the
  cosmetic rewordings; `check.py` re-run, exit 0. No statement changed.
- **Limits.** Rests on the conjecture-10 proof (its inverse theorem's constants cannot be tested at any
  reachable size). Bases are astronomically large (k ≥ 36369). Nothing at the level of single labels: the range
  of j stops at k/2328. Not formalised; no human has read it.
- **Harness note.** The prover reported one declined shell edit of its own proof file and then made the edit
  with the editing tool; only its four deliverables changed (checked by file times).

## C6C.0 Conjecture 6, constructive form: no explicit rational family holds 3b/4 in bases 2ᵏ (2026-12-05 05:46–07:01 UTC; ivory; `C6C/`)

- **Question.** His `conj6constructive`: a poly(b) program that outputs, for every b = 2ᵏ (4 ∤ k), a root with at
  least 3b/4 distinct digits among n² and n³. Equivalent: some fixed polynomial-size explicit family has such a
  member in every such base. Kill criterion written first (`C6C/SKETCH.md`): pursued only if some family reaches
  0.75b at every k in {5, 6, 7, 9, 10, 11, 13, 14} and is still ≥ 0.76 at k = 13 and 14.
- **Method.** One engineer on `C6C/BRIEF-PROBE.md`: `probe.py` with a C digit helper; families A (repdigits
  P(bᴸ − 1)/m + e, |e| ≤ 2), B (two runs), C (denominator m²), D0–D4 (denominators b + 1, b² + 1, b² ± b + 1,
  m(b + 1)), E (the engineer's own: repdigits + t, |t| ≤ b), R (20,000 random roots). Every root of each family
  except C and D at k = 14 (200,000 sampled) and B at k ≥ 9 (pairs from the 60 best repdigits). Sizes up to
  1.7×10⁷ (E, k = 14). Outputs `out/`, `report.out`, `winners.out`, `conj_*.out`; summary `NOTES.md`.

Best fraction of distinct digits:

| k (b = 2ᵏ) | repdigits ± 2 | two runs | repdigits + a shift up to b | other denominators (best of six) | best of 20,000 random roots |
|---|---|---|---|---|---|
| 7 | 0.727 | 0.758 | 0.758 | 0.750 | 0.734 |
| 9 | 0.684 | 0.705 | 0.717 | 0.691 | 0.689 |
| 10 | 0.691 | 0.706 | 0.706 | 0.695 | 0.678 |
| 11 | 0.685 | 0.695 | 0.699 | 0.680 | 0.664 |
| 13 | 0.684 | 0.691 | 0.697 | 0.681 | 0.647 |
| 14 | 0.680 | 0.681 | 0.683 | 0.678 (sampled) | 0.643 |

- **Verdict: negative; the kill criterion is met and the line is parked.** From k = 9 on no family reaches 0.75
  (best 0.717, E at k = 9); at k = 13 and 14 the best is 0.697 and 0.683. On bases not used to form the model
  (k = 15, 17, 18) the best repdigit is 0.675, 0.673, 0.673.
- **Why.** The winners share one feature: a square with no repeated digit (both windows distinct and disjoint,
  0.4b; 496 of the 2,590 repdigit roots at k = 14). Their cube windows are random-like: 0.90–0.91·L distinct inside
  each (random: 0.906), pairwise intersections ≈ L²/b, no member with pairwise disjoint cube windows at any k. That
  gives 0.4 + 0.6(1 − e^(−0.6)) = 0.671 plus O(√b) from selection. P/m, P² mod m and P³ mod m of the winners show
  no pattern.
- **The arithmetic of 3/4 (mine).** With a fraction x of the output digits distinct by design and the rest
  random, coverage is 1 − (1 − x)e^(−(1 − x)): 3/4 needs x ≥ 0.643 against the 0.4 that the digits of n control.
  The constructive form at θ = 3/4 therefore sits behind the same wall as the search (BX): control of the cube's
  middle.
- **Checks.** The engineer's: coverage and windows against a plain digit loop on 200 roots per base, the root
  filter on 50 per base, 0 mismatches; witnesses n = 20 (b = 8, 6 digits) and n = 2,047,783,347 (b = 32, 24
  digits). **Mine (`C6C/verify_director.py`, plain big integers):** both witnesses; the k = 14 repdigit winner
  (P = 200, e = −1) has 11,143 distinct digits; family A at k = 13 recomputed whole: 100 roots, best 5,607
  (0.684). All equal to the probe's.
- **Not verified:** families other than these; the O(√b) term is empirical. Incidents the engineer reported: four
  processes for about 5 s (the limit was three); two runs killed by the harness's 30-minute limit and re-run.

## C12.1 Conjecture 12: no nice two-run root in any base ≤ 100,000 (2026-12-04 06:11–07:08 UTC; ivory and the Apple M4; `C12/`)

- **Result (a computation, not a proof for every base).** In every base b ≤ 100,000 the only nice root made of u
  copies of a followed by v copies of c is 69 in base 10. Known before: bases ≤ 256, and 512.
- **How.** One engineer on `C12/BRIEF-FAST.md`: `halfblock.c` computes J(c) and K(a) of C12.0's reduction by
  exact integer recurrences (no big integers), lists every (a, c, u) with u ≤ K(a), v = L − u ≤ J(c) that passes
  the digit-sum congruence, and `exact.py` checks those with big integers. Run: `run.sh`, 100 chunks, 20 min 52 s
  on the M4 with 8 threads (9,970 CPU-seconds); outputs `chunks/`, `all_cands.txt`, `NOTES.md`.
- **Counts.** 30,157 candidates reach the exact check (30,013 at bases ≤ 400, 144 above, the last at b = 99,532);
  only (b, a, c, u, v) = (10, 6, 9, 1, 1) is nice.

| b | max J/L | max K/L | max (max J + max K)/L | max of max J/√(b ln b) |
|---|---|---|---|---|
| 10–99 | 0.950 | 0.950 | 1.900 | 0.90 |
| 100–999 | 0.967 | 0.970 | 1.913 | 1.45 |
| 1,000–9,999 | 0.719 | 0.657 | 1.294 | 4.11 |
| 10,000–100,000 | 0.625 | 0.628 | 1.253 | 11.65 |

- **My sketch was wrong in its plan** (the engineer's finding, confirmed by me): J(c) < L/2 fails. Digits whose
  cube is nearly a simple fraction of m = b − 1 are slow: c³ ≡ −8 (c = b − 3 in 439 of the 6,400 bases between
  1,000 and 9,000, all with b ≡ 1 mod 4: J = (b − 1)/8 − 2 or − 2.5, my own count), c³ ≡ ±9, 2c³ ≡ −27. Bases in
  which some pair a ≠ c passes both ends: 105 of 1,600 (1,000–2,999), 251 of 5,600, 507 of 16,000, 1,388 of 56,001
  (30,000–100,000). The median of max J/√(b ln b) stays near 0.9.
- **Checks.** The engineer's: all 64,320 J(c) at bases ≤ 400 equal the big-integer probe's; the probe's 456
  survivors are inside the candidate lists in every base ≤ 400; forced digits confirmed on 279 real words; J and K
  against big-integer versions at 8 large bases. **Mine, with my own code (`verify_director.py`, outputs
  `verify_p1.out`, `verify_p2*.out`):** every one of the 30,157 candidates re-checked for niceness (only 69); max
  J, max K, their positions and the candidate list recomputed from the definitions at 27 bases between 454 and
  99,532 (5 chosen for having candidates, 22 random), all equal to the run's.
- **Not verified:** at the other bases above 400 the enumeration has one implementation (validated as above). The
  engineer wrote two scratch files outside `C12/` by mistake and deleted them.
- **Conclusion.** The kill criterion of the sketch is met for the proof (the extreme digits are not
  small-denominator fractions of m, and pairs of them pass both ends): **no proof for every base is attempted.**
  What stands: the reduction, and the conjecture in every base ≤ 100,000. Reaching 10⁶ would cost about 110 hours
  of the M4 (cost ∝ B^2.5) and is not planned.
- **Correction** (2026-12-20 03:39 UTC): "every base ≤ 100,000" is what the run plus Proposition V give: the run covered every base
  2 ≤ b ≤ 100,000 with b mod 5 ≠ 1 (80,000 bases); the bases b ≡ 1 (mod 5) are settled by Proposition V (`F12S/AUDIT-STATEMENTS.md`).

## C12.0 Conjecture 12 (two-run roots): a reduction to the two ends, and a probe (2026-12-04 05:58–06:11 UTC; ivory; `C12/`)

- **Statement.** Dan Stoyell's conjecture 12: a root whose base-b digits are u copies of a followed by v copies of c
  is nice only for 69 in base 10. Before today: repdigits excluded in every base (his proof), two-run roots brute
  forced in bases ≤ 256 and 512 (D. Zelenskii).
- **Reduction (mine, proved in `C12/SKETCH.md`).** The low v digits of n² and n³ depend on (c, v) only; the first
  u − 3 digits of n² and u − 4 of n³ are those of (a/m)² and (a/m)³, m = b − 1. With J(c) and K(a) the longest
  runs whose own digits are distinct, a nice root needs J(c) + K(a) ≥ L = ⌈b/5⌉. Each is a property of one digit.
  His page expects "short runs are the real work"; the reduction says there is no short-run problem, because a
  short run leaves the other one long.
- **Probe (`C12/probe.py`, exact big integers; kill criterion in its header, written before the first run).**
  Filters that never lose a nice root: digit-sum congruence, low end, high end forced on the interval of n,
  disjointness of the two; survivors fully checked. Commands: `python3 -I probe.py $(seq 10 400)` and
  `… 500 512 600 640 700 800 900 1000 1024`; outputs `probe_10_400.out`, `probe_big.out`.

| bases | bases with a possible length | words surviving the four filters | nice |
|---|---|---|---|
| 10–49 | 32 | 333 | 69 (base 10) |
| 50–99 | 40 | 102 | none |
| 100–149 | 40 | 18 (last base with any: 148) | none |
| 150–400 | 201 | 0 | none |
| 500, 512, 600, 640, 700, 800, 900 | 7 | 0 | none |

- max over c of J(c): 17 of L = 20 at base 100, 34 of 50 at 250, 50 of 100 at 500, 54 of 160 at 800: the size of
  the largest of b first-collision times of random sequences, √(b ln b/2)·(1.1–1.3).
- **Conclusion.** The kill criterion asked for a bounded number of surviving families; there are none from base
  150 on, so the line is opened. What a proof for every base needs is two one-digit lemmas (J(c) < L/2 and
  K(a) ≤ L/2 for b ≥ B₀) and a computation below B₀; my rough count puts an explicit B₀ at 10⁶–10⁸. A rigorous fast
  version without big integers went to base 10⁵ the same morning (C12.1, which also corrects the plan: the two
  lemmas are false). Not a proof of the conjecture.

## C10.1 Conjecture 10: a written proof, c = 0.79 (2026-12-03 05:45–07:15 UTC; ivory; `C10/`)

- **Statement proved (in writing, not in Lean).** For every b = 2ᵏ with k ≥ 36369 and 4 ∤ k, at least 0.79·|A_b|/√b
  of the roots n ∈ A_b have exactly b/2 of the b digits of n² and n³ below b/2; in fact the probability is
  √(2/(πb))·(1 + o(1)). This is Dan Stoyell's `conj10` (his `Statements.lean` at `7eb2feab`) with c = 0.79 and
  B = 2^36369; any c < √(2/π) works with a larger B. B is effective and astronomically large.
- **Whose idea.** Mine: the setting, the exact Fourier product formula for digit-product functions, the remark that
  their L¹ norm is X^o(1) in a growing base, and the obstacle (the leading digits). **The route past the obstacle
  is the outside advisor's** (GPT-6.2 Astra, `ADVISOR/2026-12-03-c10-llt.md`): stratify frequencies by the size of
  the exponential sum; an inverse theorem for Weyl sums puts the large ones on arcs around rationals; the Fourier
  weight on those arcs depends only on a prefix and a suffix of the frequency's digits. The exact-coin lemma of
  C10.0 and my recursion over scales are not used.
- **The proof (`C10/PROOF.md`, one prover, 31 minutes, about 5,500 words; only Wallis' product is cited).**
  The inverse theorem for cubic sums is proved in the text with explicit constants (van der Corput twice and a
  Vinogradov-type lemma, no divisor bound): a sum of size δM forces Q ≤ 2²⁴⁰δ⁻⁷⁸ with ‖Qγ_j‖ ≤ 2⁷¹¹δ⁻²³²M⁻ʲ. The
  congruence defining A_b is handled by passing to one residue class modulo b − 1, which is where non-dyadic
  rationals appear. On arcs of sums above b⁻³, all but 705 digit positions at each end of each power behave as
  independent fair bits: near a dyadic rational every middle factor is within 2πb⁻⁴ of the digit mean, near a
  non-dyadic one a factor in every 239 has modulus at most 0.96. The characteristic functions of S and of the model
  differ by O((log b)²⁸·b⁻²) for every θ; Fourier inversion and Wallis give the bound.
- **Checks.** (1) The prover's `check.py` (DFT formula, envelope, ρ, Lemma 4.1 at random, the degree-2 inverse
  theorem at M = 20000, arc mass by brute force, the transfer inequalities, the conditions for B, sampling at
  b = 32…512), re-run by me before and after the repairs, exit 0. (2) My line-by-line reading: every inequality of
  §§3–8 re-derived, no error. (3) Outside referee, GPT-6.2 Astra ($0.38; the proposer of the route, so independent
  of the write-up only): every lemma "correct"; three repairable points (integer lengths; a false monotonicity
  claim in the section on B, with a direct argument in its place; a wrong remark on an error's order); "the theorem
  follows with the stated threshold". (4) An independent checker that read only the proof
  (`C10/BRIEF-CHECK.md`, scripts and outputs in `C10/check2/`): every item re-derived, the same two slips found,
  "no error found"; experiments: Lemma 4.1 on 291,083 instances (worst ratio 0.125), the degree-2 inverse theorem
  with the proof's intermediate constants (worst ratio 10⁻⁴), arc mass on 704 brute-force cases (worst ratio
  0.0625), the model's characteristic function against sampling at b = 64…512 (within noise; a deviation at
  b = 32, outside what the proof covers), the transfer on 72 frequencies in exact rationals; the threshold
  k = 36369 recomputed independently. Its written report was declined by the harness as a file and came back as
  text; its findings are here and its scripts are in `check2/`. (5) The three repairs applied by me; the first
  version is `PROOF-v1.md`; I recomputed the threshold's margin with 50 digits (k ln 2 − 2328 ln G_b = 1.0536 at
  36369, −0.2046 at 36367). A second outside referee from another lab (Gemini 4 Carbon) returned nothing ($0.86).
- **What it is not.** Not formalised; not read by a human; the constants of the inverse theorem cannot be tested at
  any reachable size (only their pieces); nothing is proved below k = 36369; the literature has not been searched
  beyond the referee's "not known to me".
- **Conclusion.** Conjecture 10 is proved in writing with three readings and no error found. Kill criterion not
  met. Spend: two agents; $1.48 on the key for this conjecture ($0.24 + $0.38 useful, $0.86 wasted).

## C10.0 Conjecture 10 opened: the local probability is the Gaussian one; an exact lemma for the lower digits (2026-12-03 05:45–06:05 UTC; ivory; `C10/`)

- **Question.** Dan Stoyell's `conj10`: for b = 2ᵏ, at least c·|A_b|/√b roots have exactly b/2 of the digits of n²
  and n³ below b/2. A local limit lower bound; his note says it needs a local limit theorem for cube digits.
- **Probe** (`python3 -I coins.py`, output `coins.out`; roots of A_b sampled uniformly, 200,000 at b ≤ 128 and
  40,000 at b = 512, seed 7): P(S = b/2)·√(πb/2) = 0.939, 0.949, 0.995, 0.997 at b = 32, 64, 128, 512; variance of
  S over b/4 = 0.986, 1.005, 0.988, 0.993; mean of S minus b/2 = +1.04, +0.94, +0.58, +0.81. (b = 8 is degenerate:
  0.499 against 0.282.) So the conjecture holds numerically with c → √(2/π) = 0.798.
- **Exact lemma** (same script, exhaustive over all odd n < bᵐ at (b, m) = (8, 2…4), (16, 2…3), (32, 2…3),
  (64, 2): every pattern of the 2(m − 1) bits occurs equally often): for odd n the top bits of digits 1…m−1 of n²
  and of n³ are independent fair bits, exactly; from the digit recursion of the conjecture-6 proof.
- **Obstacle and lead.** My Weyl-sum treatment controls every position except a band of leading digits of each
  power; a recursion over scales did not close. The outside advisor (GPT-6.2 Astra, $0.24,
  `ADVISOR/2026-12-03-c10-llt.md`) proposed stratifying frequencies by the size of the exponential sum and using
  an inverse theorem for Weyl sums; I checked its steps and found no hole. A prover is writing it out
  (`BRIEF-PROVER.md`). Kill criterion: `SKETCH.md`, last section.
- **Conclusion so far:** nothing proved; a numerical confirmation, one exact lemma, one lead.

## C6.1 Conjecture 6, existence form: a written proof, θ = 0.635 (2026-12-02 14:40–16:10 UTC; ivory; `C6/`)

- **Statement proved (in writing, not in Lean).** There is B such that every base b ≥ B with b mod 5 ≠ 1 has a
  natural number n with ℓ_b(n²) + ℓ_b(n³) = b whose digits of n² and n³ together take at least 0.635·b distinct
  values (a random root: (1 − 1/e)b = 0.6321b). This implies Dan Stoyell's `conj6` (his `Statements.lean` at
  `7eb2feab`), without the condition b mod 4 ≠ 3. B is effective and astronomically large (about 2^16000, from a
  crude divisor bound; an estimate). His constructive form (`conj6constructive`: 3b/4 in polynomial time for
  b = 2ᵏ) is not addressed.
- **The idea (mine, `C6/SKETCH.md`).** Write n = x·bˢ + a. Digit k of n² and of n³ depends on digit k of n through
  (c₂ + 2a₀d) and (c₃ + 3a₀²d) mod b, so with a₀ = b − 1 the low s ≈ b/10 digits of n can be chosen one at a time
  to make the low s digits of n² and n³ 2s ≈ b/5 distinct values (at least b − 10k − 5 choices at step k). For
  such an a that also avoids finitely many resonances, the other 0.8b digits are jointly equidistributed, in
  every set of at most four positions, as x runs over the b^(0.1b) values with n ∈ I_b; order-4 Bonferroni then
  gives an average of 0.6378b distinct values.
- **The proof (`C6/PROOF.md`, one prover, 42 minutes, about 6,500 words; nothing cited).** Weyl differencing
  for degree 2 and 3 with exact rational leading coefficients; digit events as boxes with Fejér smoothing; a
  ladder of window scales so that close positions are grouped; resonances excluded as gcd(A + aB, b^∞) ≤ b^λ
  over an a-independent list, counted against the greedy tree (no free prefix needed); three cases by the
  denominators of the cubic, quadratic and linear coefficients. s = 0.0995b, δ = 10⁻³, about 0.0015b positions
  discarded.
- **Checks.** (1) Probe before the proof (`probe.py`, `probe.out`): mean distinct 0.638b–0.649b at bases 20–64 with
  s = ⌊L/2⌋ and 0.659b–0.663b with s = L − 2, on the formula; random roots 0.633b–0.635b. (2) The prover's
  `check.py`, 12 checks, re-run by me, exit 0 (the greedy count is attained with slack 0 for every b in 7…130).
  (3) My own line-by-line reading: no error. (4) Outside referee, GPT-6.2 Astra ($0.43,
  `ADVISOR/2026-12-02-c6-referee.md`): every lemma "correct", seven cosmetic points (applied; first version
  `PROOF-v1.md`), "the theorem follows", not known to it in the literature. (5) An independent checker that
  read only the proof (`C6/BRIEF-CHECK.md`, scripts and outputs in `C6/check2/`): every item re-derived, "no
  error found"; experiments at toy scale that could have falsified a step: 28,658 exact exponential sums at
  bases 6, 7, 10, 12, 15, 30 (every large one at a discarded position or where the toy range is too short);
  98,154 sums over all low parts looking for a resonance the conditions miss (none); joint digit frequencies of
  pairs and triples (biases only at edge positions; one unexplained excess, z ≈ 6, in 2 of 76 interior triples at
  base 12, at a toy range); the violator count of the genericity lemma by brute force (always below the bound);
  the mean on the good set against the order-4 bound at bases 20–100 (at or above it, within 0.003b at bases 20
  and 23). Its written report exists only in the session's transcript: the harness declined the file write to the
  subagent and I did not write it in its place.
- **What it is not.** Not formalised; not read by a human; the literature has not been searched beyond the
  referee's "not known to me"; nothing at the real parameters can be tested by machine.
- **Conclusion.** The existence form of conjecture 6 is proved in writing with three independent readings and no
  error found. Kill criterion not met (only Weyl-type bounds were needed; the referee found nothing to repair).
  Spend: two agents, $0.43 on the key.

## LEAN7.1 Conjecture 7 proved in Lean 4: `Conj7.conj7_holds : Niceness.conj7`, his statement imported unchanged (2026-12-02 03:46–05:50 UTC; eventeo; `LEAN7/pkg/`, `LEAN7/CHECK.md`)

- **What is proved.** Dan Stoyell's `Niceness.conj7` as defined in `conjectures/lean/NicenessConjectures/Statements.lean`
  at commit `7eb2feab5b3d1cc61ca5d67cc75c25ead954cc6c` (a pinned Lake git dependency; Lean v4.36.0, Mathlib
  v4.36.0), with witnesses c₀ = 100 and C = 1024. For b ≤ 100 the arc covers the circle and the claim is trivial;
  for b ≥ 101 the proof bounds ‖F‖ by (15/16)^(min(far pairs, ⌊(b−2)/32⌋)).
- **How it differs from the written proof** (`C7/PROOF.md`, constants (2, 87)): large c₀, so no small bases
  and no main-lobe analysis (the geometric sum is at most b/8 at distance 4/b); the pair factor 7/8 from
  |1 + z|/2 ≤ 3/4 + Re z/4, without Cauchy–Schwarz; finite sums over embeddings `Fin b ↪ Fin b` peeled coordinate
  by coordinate instead of conditional expectations; the bridge from his `splits` to embeddings with nonzero
  leading digits is 286 lines.
- **One formaliser, one run** (56 minutes; 1,518 lines in six files). **Checks:** (1) my clean rebuild from the
  mirrored sources in a fresh directory: `Build completed successfully (18273 jobs)`, `Conj7.conj7_holds :
  Niceness.conj7`, axioms `[propext, Classical.choice, Quot.sound]`; dependency at the pinned commit, clean, its
  three imported files with the sha256 of my clone; no `sorry`, `admit`, `axiom`, `native_decide`, `unsafe`,
  `implemented_by`, `extern`, `opaque`, macro or notation. (2) An independent agent (`LEAN7/CHECK.md`): its own
  build; byte comparison of the whole `conjectures/lean` tree with its own fresh clone; `#print` of his
  definitions from Lean; `#print axioms` on 17 lemmas; the kernel replayer `leanchecker` on every module of
  Conj7 and of his package (exit 0); a reading of `Main.lean` for vacuity (none: the constants are fixed and the
  bound is real above base 100). Not completed: `leanchecker --fresh`, which also replays Mathlib (50-minute
  timeout).
- **Status of the conjecture:** closed in its author's own terms (his README: settling conjecture N means
  proving `conjN` or its negation). The first of the twelve.

## C8.1 Base 30 of the (n, n²) level counts against predictions frozen beforehand: the edge model holds for 5 million events to 0.2 %; the last step sits 2σ low on 866 exact hits (2026-12-01 05:54–22:02 UTC; the M4; `C8/runs/`, `C8/model/compare_b30.py`)

- **Complete:** 33,288,397,862,502 candidates, equal to the exact count; 60 ranges tile the base, every chunk
  present, no error line; logs equal file by file to the M4's; all 51,686 level-0 and level-1 roots re-verified
  with Python integers (`runs/roots_b30.txt`); **Q₀(30) = 866, the published count.** The M4 directory is removed.
  The run took 15.9 h (estimate 12.7 h).
- **Counts against the prediction frozen at 06:46 UTC** (`model/pred_v3_b30.txt`, sha256 `e94636e0…264da7`, checked
  before the logs were opened):

| level j | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | all |
|---|---|---|---|---|---|---|---|---|---|
| counted Q_j(30) | 866 | 50,820 | 512,228 | 1,626,807 | 1,897,900 | 823,089 | 118,028 | 3,797 | 5,033,535 |
| frozen model (3 leading digits) | 926.9 | 50,666.5 | 513,542 | 1,628,876 | 1,899,745 | 826,206 | 118,696 | 3,754.9 | 5,042,414 |
| counted ÷ model | 0.934 | 1.003 | 0.997 | 0.999 | 0.999 | 0.996 | 0.994 | 1.011 | 0.9982 |
| z | −2.0 | +0.7 | −1.8 | −1.6 | −1.3 | −3.4 | −1.9 | +0.7 | −3.9 |
| counted ÷ fair labels | 0.696 | 0.778 | 0.805 | 0.836 | 0.867 | 0.896 | 0.925 | 0.972 | 0.855 |

  The other frozen versions: one leading digit 0.9910 of the total, two 0.9919. The tilt seen at base 26 (low
  levels under, high levels over) did not appear.
- **The step ratios, as a fraction of the fair-label value** R_j = 4j²/((m−2j+1)(m−2j+2)):

| step | Q₀/Q₁ | Q₁/Q₂ | Q₂/Q₃ | Q₃/Q₄ | Q₄/Q₅ | Q₅/Q₆ | Q₆/Q₇ |
|---|---|---|---|---|---|---|---|
| counted | **0.895 ± 0.031** | 0.967 ± 0.005 | 0.962 ± 0.002 | 0.964 ± 0.001 | 0.968 ± 0.001 | 0.969 ± 0.003 | 0.952 ± 0.016 |
| frozen model | 0.960 | 0.962 | 0.963 | 0.965 | 0.966 | 0.967 | 0.968 |

- **Reading by the rules written before the count.** His window ½ ≤ R ≤ 2: holds at 24, 26 and 30 (0.97, 0.972,
  0.895). My morning rule against R = 1: base 30 is below 0.90, "a penalty"; that rule ignored edge effects,
  which the frozen model puts at 0.960. The edge rule (band 0.892–1.028): **inside, by 0.003**; R is 2.1 σ under
  the model. The whole gap is the exact-hit count: 866 against 926.9 (2.0 σ), Q₁ being right to 0.3 %.
  Dan's own models put base 30 at 925–950 and noted the same −2.2 σ; pooled over all his bases (1,930 exact hits)
  the exact count is 0.99 of the model. Over the even bases 18–30 alone: 1,036 against 1,096.7, 0.945 (−1.8 σ).
  **So: no penalty for completing the last pair is supported; one of about 6 % cannot be excluded from these
  data; one anywhere near the fourfold allowance of his conjecture 1 is excluded.**
- **After the count, labelled as such:** a fourth exact low digit (`model/edge_model3.py`) moves every level by
  −0.2 to −0.3 %; applied to the frozen model it gives a total of 5,033,319 against 5,033,535 counted (z = +0.1)
  and every level from 1 to 7 within 1.3 σ; the exact hits stay at 0.937 (−1.9 σ). The fourth digit does not
  explain them.
- **What it is worth.** For (n, n²) the random-label picture with exact edges (three or four low digits and three
  leading digits of both numbers) predicts five million near-miss events of every level to a tenth of a percent,
  blind. Every step of the level ladder with statistical power is at the model's rate. The only step that
  matters for his conjecture 1, the last, has 866 events at this base and is 2 σ low. More exact hits would
  need base 32 (3.4 × 10¹⁴ candidates: a card job of about a day, not proposed today).
- **Independent recount** (2026-12-15, final: C8.2): bases 24 and 26 recounted in full by separate code written from
  the pinned definitions, equal level by level; base 30 by a 1 % sample, equal; no disagreement.

## C7.1 Conjecture 7 proved: pandigital digit words have no Fourier bias beyond the digit sum, with explicit constants; its stated corollary corrected (2026-12-01 05:47–06:50 UTC; one agent, one outside referee, my own reading; `C7/PROOF.md`)

- **Theorem (as proved).** For every base b ≥ 3, every split s + c = b, every real θ = (θ₁, θ₂) and every δ > 0:
  if the normalised sum F(θ) over all pandigital pairs (X, Y) of e(θ₁X + θ₂Y) has |F(θ)| ≥ e^(−δb), then all but
  87·δ·b of the b phases θ₁bᵖ, θ₂b^q lie in one closed arc of length 2/b. With arcs of length 1/b the same holds
  for b ≥ 4 (and fails at b = 3 by a two-element example). This is the conjecture as stated, with (c₀, C) = (2, 87).
- **How the author's sketch was completed.** (1) Condition on the position of the digit 0: what remains is an
  unconstrained bijection onto {1, …, b−1}, so the two leading positions cause no trouble. (2) The swap identity
  is exact. (3) Reveal only about (b−1)/12 pairs: the unused digits then stay dense, and for a dense subset of an
  interval the sum Σ e(xΔ) is bounded by the Dirichlet kernel plus the number of missing digits, uniformly in Δ.
  For a sparse set of unused digits the step is false (all even digits at Δ = ½), which is where the sketch had
  its hole. (4) A maximal matching of pairs with phases at least 1/b apart has at least K/2 pairs.
- **Checks.** `C7/check.py` (standard library; every lemma and every quoted constant asserted; 494 exact
  values of |F| at b ≤ 10; base 4 exhaustively over 175,674 cases): exit 0 for the agent and in my re-run
  (`check_rerun.txt`). I read Lemmas 1–6, Theorem 1, the corollary, the base-4 proposition and the final theorem
  line by line and recomputed the constant (largest value 86.87, at b = 5; limit 71.4). An outside referee
  (`ADVISOR/2026-12-01-c7-referee.md`) found no error in the lemmas or the theorem of the first version; its
  repairable points (constants rounded the wrong way, small bases, the residue section) are done in version 2,
  whose new parts I checked myself. Not done: a reading by a human mathematician.
- **The stated corollary is not right as worded.** "(X mod M, Y mod M) is equidistributed for every M coprime to
  b up to e^(c₁b)" fails outright when X has few digits (M larger than X's range), which its author does not
  mean; for the intended splits (both parts a fixed fraction of b) the theorem gives: every non-trivial
  character at most b^(−c) for M up to e^(c₁b); total variation tending to 0 only for ln M up to about
  √(b ln b); error e^(−Ω(b)) for M ≤ b^A. Moduli b^j − 1 are why: only about s/j positions have a far phase.
  Exponentially small error at exponential M is neither proved nor refuted.
- **What it is worth.** A proved structural fact about the target set (the first of the twelve to be proved),
  and a corrected statement of what it implies. It does not bear on the search, and by Dan's own H4 result no
  statement about the target set alone can prove existence.

## C8.0 The (n, n²) level counts: base 26 counted, and three predictions for base 30 frozen before its count exists (2026-12-01 05:47–06:46 UTC; ivory, the M4; `C8/`)

- **What is counted** (conjecture 8): for even b = 2m, roots n with ℓ(n) + ℓ(n²) = b and the digit-sum
  condition, whose digits of n and n² put exactly two digits in each label pair (0,1), (2,3), …; level j = number
  of pairs holding the even label twice. Q₀ = every digit once.
- **Counter** (`C8/src/`, written by an agent that was barred from the other author's code; details and
  the overflow argument in `C8/README.md`): reproduces the published (Q₀, Q₁) at bases 12, 14, 18, 20, 24
  and the published 7,617,937,806 candidates at base 24; equals a Python reference on 27 windows per build.
- **Base 26, complete** (68,478,897,012 candidates; all 3,742 level-0/1 roots re-verified):

| level j | 0 | 1 | 2 | 3 | 4 | 5 | 6 |
|---|---|---|---|---|---|---|---|
| counted Q_j(26) | 91 | 3,651 | 25,944 | 53,086 | 35,740 | 7,370 | 350 |
| fair labels (all digits uniform) | 112.2 | 4,374.0 | 30,070.9 | 60,141.8 | 39,468.0 | 7,893.6 | 328.9 |
| edge model, 1 leading digit | 93.8 | 3,745.5 | 26,373.9 | 54,022.5 | 36,303.7 | 7,433.4 | 317.0 |
| edge model, 3 leading digits | 92.4 | 3,682.8 | 25,889.7 | 52,951.4 | 35,535.9 | 7,267.3 | 309.6 |
| counted ÷ 3-digit model | 0.985 | 0.991 | 1.002 | 1.003 | 1.006 | 1.014 | 1.131 |

  His ratio R = m(m−1)Q₀/(4Q₁) = **0.972** at base 26 (window ½–2; my band 0.79–1.21): at the fair rate.
- **Edge model** (`C8/model/edge_model.py`, `edge_model2.py`; mine, written while the base-30 count ran):
  true joint law of the low three digits of n and n², true joint law of the leading k digits of both, the rest
  uniform, times b − 1 for the digit-sum class. Fair labels overshoot the base-26 total by 12 %; one leading
  digit by 1.6 % (5.7 σ); two by −0.13 %; three by −0.40 % (1.4 σ). The leading digits of n² are polynomial
  expressions in the leading digits of n, so each further digit moves the total a little.
- **Frozen for base 30 at 06:46 UTC** (count due about 19:00 UTC; nobody has looked at its level counts):

| file | sha256 | Q₀ | Q₁ | total | R |
|---|---|---|---|---|---|
| `pred_v1_b30.txt` (1 leading digit) | `62ef8083…a0bf40` | 931.1 | 50,959 | 5,079,500 | 0.9593 |
| `pred_v2_b30.txt` (2) | `5b23fa20…b27ab9` | 931.4 | 50,959 | 5,074,496 | 0.9596 |
| `pred_v3_b30.txt` (3, **primary**) | `e94636e0…264da7` | 926.9 | 50,667 | 5,042,414 | 0.9604 |

  **Reading rules added before the count** (the morning's rule against R = 1 stands beside them): "no arithmetic
  penalty for the last two labels beyond edge effects" if |R − 0.960| ≤ 2σ with σ = 0.034 (0.892–1.028); the
  per-level ratios counted ÷ model are reported with the base-26 tilt (low levels slightly under, high levels
  over) as the expectation, no threshold. Known already: the published Q₀(30) = 866 is 6.6 % under the model's
  926.9 (2.0 σ).

## CUBE.1 Pandigital cubes at bases 27, 28, 30: 2,349 against 2,338 expected (1.005); exact events of cubes follow the odds model; CUBE closed (2026-11-30 12:49–20:35 UTC; ivory and the M4; `CUBE/runs/`, `CUBE/src/compare.py`)

- **Complete:** every candidate of each base counted once (candidate totals equal N(b) exactly; the 60 M4 ranges
  tile base 30's range with every chunk present; no error line; 70 million exact rechecks, none disagreeing with
  the carried digits). All 5,508 listed numbers (hits and one-repeat near misses, bases 26–30) re-verified with
  Python integers (`CUBE/src/verify_hits.py`); lists in `CUBE/runs/hits_b*.txt` (n, kind: 0 hit, 1 repeats 0,
  2 repeats b − 1).

| base | candidates | exact hits | expected E₃ | ratio (z) | one-repeat near misses | expected (class model) | ratio (z) |
|---|---|---|---|---|---|---|---|
| 26 (the check; his count 369) | 242,819,386,475 | 369 | 384.32 | 0.960 (−0.78) | 382 | 385.6 | 0.991 (−0.18) |
| 27 | 195,528,140,641 | 97 | 112.03 | 0.866 (−1.42) | 125 | 116.6 | 1.072 (+0.78) |
| 28 | 7,181,322,244,728 | 1,743 | 1,728.83 | 1.008 (+0.34) | 1,792 | 1,733.3 | 1.034 (+1.41) |
| 30 | 13,808,714,635,451 | 509 | 497.29 | 1.024 (+0.52) | 491 | 498.9 | 0.984 (−0.36) |
| **27 + 28 + 30** | 2.12 × 10¹³ | **2,349** | **2,338.16** | **1.005 (+0.22)** | 2,408 | 2,348.8 | 1.025 (+1.22) |
| 26–30 | | 2,718 | 2,722.48 | 0.998 (−0.09) | 2,790 | 2,734.3 | 1.020 (+1.06) |

- **By the rules fixed at 12:52 UTC: on the model** (the band was 2,241–2,435; a deficit would have been below
  2,193). His conjecture 9 (2,105–2,571) holds. 95 % interval for the ratio of exact hits to the model:
  0.96–1.05. Hits and near misses together, bases 26–30: 5,508 against 5,456.8 (1.009, +0.69σ).
- **The one-repeat expectation was computed after the count** (the README promised no threshold for it): the
  same model made exact for the class (true distribution of the low three digits of a cube, other digits uniform
  with a nonzero leading digit). It explains the split the crude count gets wrong: "two of b − 1, no 0" outnumbers
  "two 0s, no b − 1" (1,303 against 1,105 at 27 + 28 + 30; model 1,274.8 and 1,074.0), because zeros are scarce
  among a cube's low digits.
- **What it settles.** The 27 % shortfall he saw at bases 10–24 (76 against 104.8) does not continue: with
  enough events the exact count sits on the model. For the odds: the step "every digit exactly once has the
  random-digit probability" is now tested on exact events that involve every digit of a cube, to ±4 %; with
  REP.2 (near misses of n²‖n³ within 1–3 %) no correction to the published odds is supported. Not tested, and
  not testable by counting: exact events of the joint word n²‖n³.
- **A number for his conjecture 1** (complete a one-swap near miss at the fair rate), in the cube setting: hits
  per one-repeat near miss are 2,349/2,408 = 0.975 against the model's 0.995: the last repeat is repaired at the
  fair rate, with no arithmetic penalty visible at the 3 % level.
- **Cost:** 7.6 h of ivory's four cores and 4.2 h of six M4 cores; nothing rented. The M4 directory is removed.
- **Independent recount** (2026-12-15, final: CUBE.2): every listed hit verified by separate code and the candidate
  tiling checked; the upper bound supported by random samples (3.2 % of the candidates, every hit matched), not
  recounted in full; no disagreement.

## CUBE.0 Pandigital cubes at bases 27, 28, 30: an exact-event test of the odds model, rules fixed before the count (2026-11-30 12:39–13:00 UTC; ivory and the M4; `CUBE/README.md`)

- **Question.** Does "every digit exactly once" happen as often as the random-digit model says, for an event
  that involves every digit of a cube? Taken from conjecture 9 of Dan Stoyell's list
  (`../2026-11-external/dan-1130-REVIEW.md`); his counts at bases 10–24 are 27 % low (76 against 104.8), base 26
  is 369 against 384.3; bases 27, 28, 30 were open.
- **Expectation,** recomputed independently (`CUBE/src/bounds.py`), equal to his: E₃ = 112.03 + 1,728.83 +
  497.29 = 2,338.15 over 2.1 × 10¹³ candidates; σ = 48.4.
- **Rules, written at 12:52 UTC with no count of these bases in existence:** on the model if 2,241 ≤ S ≤ 2,435;
  a real deficit if S < 2,193; his conjecture's window is 2,105–2,571; the one-repeat near misses T are a second
  sample without a threshold. My expectation: on the model.
- **Counter** `CUBE/src/pcube.c` (new; his was not read): third differences in radix b¹², branch-free digit
  triples, exact 192-bit recheck of everything that survives 24 low digits. **Checked:** base 24 in full gives
  18 hits and 27 one-repeat near misses, equal to his; 25 windows across bases 24–30 equal a Python reference
  on candidate counts, a checksum of every carried limb, and the distinct-digit histogram
  (`CUBE/runs/diagcheck.txt`); the M4 build repeats base 24 and the base-30 windows.
- **Base 26 in full (13:03 UTC, the last check): 369 exact hits over 242,819,386,475 candidates, equal to his
  published count;** and 382 one-repeat near misses (161 repeat 0, 221 repeat 25), which he had not counted:
  0.994 of the 384.3 the crude model gives them. All 751 listed numbers re-verified with Python integers
  (`CUBE/src/verify_hits.py`).
- **Runs started** 12:49 UTC (ivory: bases 26, 27, 28, about 7.5 h) and 12:50 UTC (M4: base 30, about 4 h). Result
  in CUBE.1.

## REP.2 The held-out test, run blind: no deficit in either neighbouring length class (1.007 and 0.972 where 0.88 was the question); REP closed (2026-11-30 05:46–06:25 UTC; modeller and counter as two agents blind to each other, the director compares; `REP/BRIEF-MODEL.md`, `REP/BRIEF-COUNT.md`, `REP/model/` (NOTES, `predictions.csv`, `FROZEN.txt`, `TEST.md`, `POSTHOC.md`), `REP/count/` (NOTES, `counts.csv`, `ranges.csv`, `extreme.csv`, sources), `REP/compare.py`, `REP/compare.out`)

- **Design.** The n whose n²‖n³ has b − 1 or b + 1 digits had never been counted; the odds model applies to them
  unchanged. Cells are (missing symbols, excess copies); the anomaly is (2, 2) at length b. The modeller
  generalised the model (low three digits exact × digit-sum class × leading digit), reproduced the known class
  to 1.0001–1.0005, and froze `predictions.csv` at 05:48:49 UTC (sha256 `94e72ef2…ace47`, recorded in the journal
  before any count existed) with the rules in `TEST.md`. The counter enumerated all 298,742,292,181 n of bases
  12–36 (C with 128-bit integers against an independent Python count on every n of bases 10–20 and on windows of
  10⁷ n at larger bases; two machines agree on three whole classes; 69 found at base 10; the known class equals
  the published counts except for the one n per base of the stored ranges' known off-by-one). I re-checked 400
  of its listed extreme numbers with Python integers: all right.

| cell (missing, excess) | length | observed | frozen expectation | ratio | reading by the rule fixed beforehand |
|---|---|---|---|---|---|
| gate: (4, 3), (5, 4) | b − 1 | 26,905; 467,208 | 26,938.6; 468,516.5 | 0.999; 0.997 | within 2 %: the model transfers |
| gate: (3, 4), (4, 5) | b + 1 | 58,606; 1,050,212 | 59,253.3; 1,058,054.9 | 0.989; 0.993 | within 2 % |
| **A = (3, 2)**, two excess copies | b − 1 | **1,012** | 1,004.9 | **1.007** [0.945–1.069] | **no deficit** (3.8 σ above 0.88) |
| **B = (2, 3)**, two missing symbols | b + 1 | **2,074** | 2,133.8 | **0.972** [0.930–1.014] | **no deficit** (3.9 σ above 0.88; 1.2 σ below 1) |
| (2, 1) | b − 1 | 22 | 22.9 | 0.96 | too thin to decide |
| (1, 2) | b + 1 | 44 | 46.5 | 0.95 | too thin |
| (1, 0) all distinct; (0, 1) one repeat | | 0; 0 | 0.25; 0.49 | | |

- **Verdict by the declared table: "neither".** Neither "two missing symbols" nor "two excess copies" carries a
  12 % deficit into the neighbouring classes; a transferable deficit above about 6–7 % is excluded.
- By base group B is 0.915 [0.84–0.99] at bases 12–24 (525 against 573.7) and 0.993 at 25–36; A is 1.003 and
  1.008. The model itself runs about 1 % high at length b + 1 (0.989–0.993 in cells of 59,000 to 12 million).
- **The original anomaly with selection allowed for** (`POSTHOC.md`): 0.88 at 582 expected, as the most extreme of
  the 30 bins that were inspected, has p = 0.068 two-sided (0.033 for deficits only; 0.0035 for the bin alone).
- **REP closed by its stop rule:** both mechanisms proposed were killed by exact computation (REP.0, REP.1),
  and a fresh statistic fixed beforehand shows no deficit. The two-missing deficit at exact length b is a
  fluctuation or something that exists only at length b and that nobody has been able to name. **What would
  reopen it:** new exhaustive data at length b (more of base 50, or a base beyond), or a mechanism specific to
  the pandigital length with a prediction for the existing 512.
- **For the odds model:** the forecasting choice this supports is no extra tail correction beyond the
  leading-digit factor (×0.98). That is a choice, not a measurement: the neighbouring cells bound a deficit that
  travels with two missing symbols or two excess copies; they do not constrain a correction that acts only on
  exact permutations (zero seen against 0.05 expected says nothing either way). The pessimistic reading (×0.67, a
  deficit compounding toward zero missing digits) stays a sensitivity scenario with no support from the new
  data. The published model is the maintainer's; no change is made.
- The outside advisor's closing view (turn 3, `ADVISOR/2026-11-30-fresh-eyes.md`): no mechanism known to it
  singles out the cell at exact length b; close the line without claiming noise was proved.

## REP.1 The split of the digit sum between the two powers changes nothing (exact); a held-out test sized (2026-11-30 04:35–04:55 UTC, the director; `REP/two_sum.py`, `REP/two_sum_large.txt`, `REP/exposure.py`; `ADVISOR/2026-11-30-fresh-eyes.md` turn 2)

- **Outside hypothesis 2** (each power's digit sum is fixed by n: n² mod b − 1 and n³ mod b − 1; the model
  conditions only on their total). Exact count by a dynamic programme over the symbols with a defect budget
  (missing symbols, extra copies), tracking the square's part sum and the cube's part sum; sanity: it counts
  exactly b! permutations. **Ratio of the two-sum prediction to the total-sum prediction, averaged over n mod
  b − 1, at 0 to 3 missing digits: 1.0000 at every base tested from 12 to 50** (18 bases; the only departures are
  at base 13: 0.988 at zero missing, 1.0008 at one). Killed.
- So both mechanisms proposed from outside are dead by exact computation, and the first look at the listed
  numbers shows no skew. What is left is a fluctuation, or something no one has named.
- **REP.2, the held-out test, sized.** The n whose n²‖n³ has b − 1 or b + 1 digits have never been enumerated.
  Cells are (missing symbols, excess copies); the anomaly is (2, 2). Expected events under uniform digits,
  bases 12–36, 3.0e11 n in all: (3, 2) 1,196 and (2, 1) 29 at length b − 1; (2, 3) 2,503 and (1, 2) 56 at
  length b + 1. Two transfer rules, declared before any count: a deficit that follows two missing symbols
  predicts 0.88 at (2, 3); one that follows two excess copies predicts 0.88 at (3, 2). Either is a 4–6 σ
  effect at these exposures; neither appearing bounds a transferable deficit at about ±6 % and leaves "specific
  to length b, or noise". About four core-hours.

## REP.0 The two-missing deficit, day zero: no skew by power in the 454 listed numbers; the first outside hypothesis killed by an existing table (2026-11-30 04:15–04:50 UTC, the director; `L8/data/notable.csv`, `L8/data/models.csv`; `ADVISOR/2026-11-30-fresh-eyes.md`)

The anomaly (L8.1): pooled over bases 12–50, numbers with exactly two missing digits are 512 against 582 expected
(0.88 [0.81–0.96]); three to six missing fit at 0.994–0.999 (not exactly 1: five missing is 14.7 σ low at ratio
0.998).

- **The 454 listed numbers (bases 22–50):** 433 have two doubled digits and 21 one tripled digit (4.6 %; uniform
  digits give 4/(3(b − 3)), about 4 %). Of the 866 doubled pairs, 16.1 % lie within n², 34.8 % within n³ and
  49.2 % across the two; position counts alone give 15.5, 35.1 and 49.4 %. Nothing points at one power or at
  the pairing of the two.
- **Outside hypothesis 1 (GPT-6.2 Astra): the fourth low digits of n² and n³ move on a line as the fourth digit
  of n varies.** Already in the tables: with four low digits exact the model expects 598.3 at two missing
  against 598.6 with three (0.998–1.000 in each base group), and nothing moves at three missing. Killed.
- The contrast between bases where a nice number is possible (0.846, 356 numbers) and where none is (0.971, 156)
  is 1.4 σ: not evidence that the cause is tied to the residue classes.
- Next, REP.1: an exact model with each power's own digit sum and no independence assumed between structure
  and digit sum; then the noise protocol (a statistic fixed beforehand; a simulated maximum-residual p-value).

## CX.2 Structured candidates across bases 17–329: periodic n make squares with no repeated digit, the cube never follows; no family comes within 20 % of nice above base 60 (2026-11-25 03:50–06:00 UTC, the director; `CX/families/fam.py`, `out_a.txt`, `out_b.txt`, `out_c.txt` (bases 281–400 still running at 329 when this was written))

**Question.** Round 2 of "below exhaustive" judged, without measuring, that algebraically structured n cannot be
nice. Do structured n come closer than random n at the bases where nice numbers are expected to exist?

**Method.** For every base 17–329 with a range (b ≢ 3 mod 4), four families inside the range, each compared with
random n of the same range (3,000 draws for mean and sd; the best of as many random draws as the family has
members, up to 20,000): `rat` n = ⌊P·b^K/Q⌋ + c for Q among b∓1 and their powers, b²±1, b²±b+1 and 2…40 (n with
periodic digits); `lin` n with digits α·i + β mod b; `sq` and `cb` the roots of squares and cubes whose digits
are α·i + β. The score is the number of distinct digits among the b digits of n² and n³ (nice = b). 751
(base, family) rows.

| family | rows | mean (family best − best of equally many random n) | largest excess over the expected random best | smallest missing fraction, bases ≥ 60 |
|---|---|---|---|---|
| rat | 188 | **+2.06** digits (178 rows with equal counts) | **+13.1** (base 290: 220 of 290) | 0.200 (base 60) |
| lin | 188 | +0.35 | +5.3 (base 134: 104 of 134) | — |
| sq | 188 | +0.61 | +4.5 | 0.237 (base 173) |
| cb | 187 | +0.83 | +3.0 | — |

Random n miss 36.6–36.7 % of the digits on average at every base (e⁻¹ = 36.8 %). **No member of any family at
any base misses fewer than 17.5 % (base 40); above base 60 the best is 20 %, and 21.9 % in bases 100–160 where
a nice number is expected.** No member within 3 digits of nice anywhere (`near={}` on every row).

**The one real effect, explained.** The `rat` outliers are n with periodic digits (base 290: period 5; base 305:
46, 281, 164, 70, 117, 93, 258, 23, 140, 234, 187, 211, …). Their **squares have no repeated digit at all (122
distinct of 122 at base 305; 114 of 116 at base 290)**, an event of probability 10⁻¹² for a random number.
Reason: for n ≈ P·b^K/Q with Q | b^p − 1, the top and bottom halves of n² are expansions of rationals with
denominator Q², whose digits in base b^p are arithmetic progressions; the three thirds of n³ are expansions with
denominator Q³, quadratic progressions. So the b output digits fall into five windows (two for the square,
three for the cube), each with nearly distinct digits inside. The cube shows it too (150 distinct of 183 at
base 305 against 138 for random digits; the five-window model predicts 149).
**But the five windows overlap each other like independent random sets.** In the Poisson count a family whose
outputs split into c internally distinct classes gains a factor e^(b/(2c)) per member over a random n
(c = 5: e^(0.1·b), 10⁶ at base 140, against the 10⁵⁹ needed), and a family with period p has about b^p
members while its classes shrink to b/(5p) digits, so the gain per member falls as the family grows. The
measured best follows the model: missing 0.8⁵ = 32.8 % on average for a five-window member against 36.8 %,
and the best of 17,000 members reaches 24 %.

**The best case worked by hand [model, not measured separately].** Q = b + 1 (n with two alternating digits):
every pair of output digits is (t − 1, b − t) for a residue t mod b + 1, so n is nice exactly when the b/2
residues used form a set with one member of each pair {t, −t}. The square's residues are −P²·j (two
arithmetic windows, which can be placed), the cube's are P³·j(j − 1)/2 (three quadratic windows that wrap
round the modulus b/100 times or more, which cannot). Counting the pair relations that remain gives odds of
about e^(−0.2·b) per member, against e^(−b) for a random n, **but the family has about 2b members per base**:
expected count 2b·e^(−0.2b), 10⁻¹⁰ at base 140. Larger Q lose the linkage between a block's digits (the
exponent returns to the random one) faster than they add members. The measured family included all of these
(every P for Q ≤ 400).

**Verdict.** The judgement of round 2 (§4) is now measured: structure buys distinctness inside each algebraic
window and nothing between windows; the best structured n at the bases that matter are 22–24 % from nice.
Nothing here is a route to a second nice number. The exact statement that would have to fail for one to
exist in such a family (five windows of digits of rationals with denominators Q² and Q³ partition the digit
set) is a finite question per (b, Q) and is not pursued: the count of members is short of the odds by more
than 10²⁰ at every base checked.

## BX.3 Below exhaustive, round 3: the attempted lower bound and its three exits (2026-11-22 05:45–06:10 UTC, the director; `BX/ROUND3.md`)

- **The numbers at base 64** [M / P]: 1.7·10^19 pair tests made; 1.3·10^16 pairs survive (37 certified digits
  distinct; measured 11.77M per slice); about 1.2·10^9 n have 52 distinct digits when both ends are read to full
  depth (uniform model); 1.2·10^-4 nice numbers expected.
- **The argument** [P + M]: output digit p of n² is a function of n² mod b^(p+1) or of n² to relative precision
  b^(p − len), so every certificate is a union of bottom-tree or top-tree nodes; the middle is uniform given
  the ends (BX.1); hence every method is a choice of tree nodes to examine, the view model whose optimum BX.1
  computed (flat join within ×1.03–1.11 at production weights, an ideal pairing on the floor). Not a theorem
  for all methods.
- **Exits:** (1) a certificate that is not a tree node: excluded [P]; (2) less than one unit per pair:
  constants (CEIL.1, CW.1, PS.1); (3) counting without visiting: number of nice n = Σ_S (−1)^(b−|S|)·#{n : n²,
  n³ use only digits in S} (Ryser), equivalently the digit histogram's Fourier transform vanishes off zero; both
  need 2^64 exact restricted-digit counts cancelling from 10^22, and the balance conditions prune nothing that
  distinctness of the certified digits does not [P].
- **Status:** nothing below exhaustive; no round 4 planned for its own sake.

## BX.2 Below exhaustive, round 2: the target stated (control 90 % of the outputs, not 40 %), the window lemma, structured families (2026-11-21 05:45–06:30 UTC, the director; `BX/ROUND2.md`, `BX/round2/window.py`, `window.out`)

- **Where nice numbers are** [P, uniform model]: log10 of the expected count per base: 64: −3.9; 70: −3.4; 100:
  −2.1; 130: −0.1; 140: +0.7; 150: +1.5; 200: +6.7. A second nice number is expected near bases 130–150 (n of
  26–30 digits), far beyond any exhaustive search.
- **What a method must control** [P]: with a fraction u of the outputs left to chance a trial succeeds with
  probability (ub)!/b^(ub); at base 140: 10^54 trials at u = 0.60, 10^19 at u = 0.10, 10^11 at u = 0.05. The join
  family with ends that share s positions (each list grows by b^(s/2)) balances at about 10^44 operations at base
  140 and 10^65 at base 200 (the same crude model gives 10^16 surviving pairs for base 64's middle-out shape;
  measured 1.3·10^16).
- **Window lemma** [P; M]: a change of n by δ·b^i leaves n², n³ unchanged below position i and above i + L + 1,
  i + 2L + 1: it scrambles 60 % of the outputs wherever i is. Measured share of outputs unchanged by a one-digit
  change: 0.371, 0.380, 0.388, 0.390 at bases 60, 100, 150, 200, flat across the digit's position (40 random n
  per base, every digit position).
- **Structured families** [P]: n = [x][0^m][y] (blocks of n² abut) is the best sparse family: 8/15 of the
  outputs controlled, u = 0.47; it has b^(2b/15) members, so it is expected to hold a nice number only for
  b > 1,808. Closed forms with provably distinct digits (ramps, cyclic numbers) are too few and lead to
  "a ramp is a perfect square" equations without solutions in the cases worked [J].
- **Status:** nothing below exhaustive. Two of the three ideas I had named as not excluded fell the same
  morning, on paper [P]: the affine middle digits for a fixed bottom are the bottom tree continued (the digit
  at position k + j depends on A only through n mod b^(k+j+1)), and no description of n other than an end
  certifies a digit (a factorisation refines an end). So the design space is "two trees met at chosen depths",
  which `N5/REVIEW.md` bounds.
- **The uniform model at large bases** [M, `BX/round2/sample.py`, 100,000–400,000 random n per base]: equal
  pairs among the b output digits exceed the uniform expectation by +0.307 (b62), +0.380 (b64), +0.283 (b100),
  +0.163 (b140), +0.182 (b200), standard errors 0.009–0.032: a bounded excess that does not grow with the base
  (the last digit alone gives +0.05 to +0.17). Nice numbers are rarer than uniform by a constant ×0.7–0.85 [J,
  Poisson heuristic]; no bias in our favour. Left for round 3: a written attempt at a lower bound for any exact
  method.

## CX.0 Construction instead of search: where a second nice number is expected, and why it cannot be built (2026-11-18, director, no hardware; `CX/NOTES.md`, `CX/ecount.py`, `CX/ecount.txt`)

- **Computed** [uniform heuristic, range count × b!/b^b over bases with a range and a root class]: bases 11–60
  (all searched, none found) carried 0.033 expected nice numbers; b62 2.2e-4, b64 1.2e-4, b65 3.3e-4. The per-base
  expectation is lowest near base 55 and then grows without bound: the running total passes 1 between bases 125
  and 128; base 140 alone expects 4.7, base 200 about 4.5 million among 1e92 candidates. Density stays e^(−b).
- **Argued, not run** (`CX/NOTES.md`): (1) generic n has no locality (any digit change rewrites 3L + 2 of the 5L
  output digits), so local search is BX's lottery; (2) carry-free polynomial n needs s²(s + 1) = b(b − 1)/2 (only
  (3, 9) for s ≤ 2,000,000, checked) and cannot give the square 2L distinct digits; (3) rational-type n (near-repdigits, Q | b − 1)
  can give n² distinct digits by design (one arithmetic progression mod b − 1) but then n³'s digits are quadratic
  in the position and would have to equal the progression's complementary run; (4) bases to 60 are exhaustively
  searched and show no structural family.
- **Conclusion: closed by argument.** No agent was started. A verified negative it is not: nothing was measured
  beyond the table.

## BX.2a The pairing gap on real masks: closed (2026-11-17 05:50–08:20 UTC, the adversary resumed; `BX/a3-adversary/NOTES.md` "Day 2", `BX/a3-adversary/day2/`; real super-units b64 712012851 and 400000017, b62 696365039 and 123456791, shape (4, 10))

- **The gap, per admissible n at b64** [M; b62 has the same ratios]: pairs 3.58e-3; passing pairs 2.64e-6; G2 flat
  64-pair words 5.61e-5; G2 kept words 2.76e-5 (kept fraction 0.492, reproducing the staged unit and the
  prototype's survivors exactly); words holding at least one passing pair 2.45e-6 (×11 below kept); optimally
  packed words 4.2e-7 (×65 below kept).
- **Why none of it is reachable:** 91 % of kept words hold no passing pair, and certifying such a word needs digits
  of the top that cover all 64 bottoms: 5–8 of the top's own digits in 86 % of cases (median 6), specific to the
  top. Covers that can be precomputed per chunk: the common mask skips 51 %, 2-covers add 7–9 %, 3-covers < 1.5 %.
- **Schemes** (costs: the G2 review's bands, word = 7 + 0.9 ps per digit ORed central, skip test 1 ps, child reorder
  5–60 ps): best practical = per-(class, unit) presence buckets on the 4–5 most frequent digits: ×1.14 at b64
  (×1.04–1.18), a loss at b62 (children outnumber kept words ×2.3); parent sort key only: ×1.03–1.06;
  clustering, full sorts, greedy chunk formation: within ×1.13 of G2's word count; two-sided blocking ×1.03;
  hierarchical masks cut only skip tests (9 % of the cost); early exit from a word saves nothing (11 of ≈ 16
  lookups still needed); a trie over tops needs ×1.43 fewer lookups per lane but more per 32-lane warp (CPU build
  0.5× G2's loop). **Ceiling with every auxiliary cost at zero: ×1.36 at b64.**
- Asymmetry: tops skewed only on digits 1–3 (45–54 % of tops at b64), bottoms only on residue digits; pairwise
  co-occurrence null; G2's 8-bit key already uses them. Not measurable here: binary matrix multiply on tensor
  cores (capped near ×1.25 by the per-pair zero test even if the multiply were free).
- **Verdict: kill criterion met (nothing ≥ ×1.5). The pairing line is closed; what is left is the cost of the
  64-pair word itself, i.e. the GPU benchmark.**

## BX.1 Below exhaustive: three independent attacks and the director's own accounting (2026-11-16 16:28–18:45 UTC; `BX/COMMON.md`; `BX/a1-progressions/NOTES.md` (+ `code/`, `out_*`), `BX/a2-digitsets/NOTES.md` (+ `code/`), `BX/a3-adversary/NOTES.md` (+ `code/`, `data/`))

- **Question:** can any method do work that grows more slowly than the number of candidates, or find a condition
  on partial information that involves the middle output digits?
- **A1, polynomial progressions and lattices: no** [M at b20–62]. Every middle output digit behaves as a random
  function of each single digit of n (b62: 36–48 values on changing one digit; random 39); no view of up to
  L − 2 digits of n and no n mod q (q ≤ 1,500) predicts a middle digit by more than 0.04 (noise 0.02); output
  digits do not predict it either. A counting identity: any prescribe-outputs-and-solve method (any lattice, both
  progressions together, solving free) pays one call per allowed choice while each fixed digit cuts one digit of
  candidates: it loses to the tree at every node (b40 prototype 41.7 k operations per top against 29.6 k).
  **New exception to "two outputs per fixed digit": ramified slices p^j | n for b = p·q** (n/p^j mod q^c certifies
  2c outputs; ×12 fewer tree nodes per candidate in the 49 | n slice at b28); useless for finding (each digit of
  slicing gives up a factor b of the expected count for ≈ e^1.2).
- **A2, the exact cover: no** [M at b17–40 and at the real b62 shape]. Complement conditions computable per side
  reject 0 of 4,400 AND survivors (0 of 150 at b62); digit-class identities reduce to the mod b − 1 root;
  mod b + 1 splits and value bounds reject < 8 % and need n. The best possible adaptive digit tree (exact DP) is
  ×4–6 worse than the flat join; CP-SAT and CaDiCaL sit at ×1–16 of that tree with no trend and ~1e5 slower per
  node, and reveal no pruning rule. Inclusion–exclusion: truncation at level m errs by exactly Σ C(f_n − 1, m)
  over non-nice n; the full sum is 2^b terms. Representations: O(L²), no merge level. Side finding: the 2026-08
  CP-SAT model admits digit-count splits that cannot occur (results unaffected).
- **A3, measurement and adversary: no hidden structure; a lower-bound model with its optimum** [M]. Every
  candidate of bases 10–33 (≈ 7e9 n) and windows at b40–62: no residue (1,643 moduli), digit statistic, position
  feature or boosted model predicts niceness or the middle (held-out R² = shuffled control); the middle given
  the ends is uniform to 1e-4 per digit, pairwise independent (square–cube pairs included), passes an all-orders
  test, and the near-nice tail matches the product formula (0.977 ± 0.016). "View certificates" model (views =
  fixed digits of n or n mod m; a view reveals outputs constant across it; discard only on a repeat): exact
  optimum for b20–33 by a fractional cover over all prefix × suffix views: the flat join is ×1.5 → ×5.9 above
  the floor at unit weights (≈ ×1.085 per base), ×1.03 → ×1.11 at production weights by b32; **an ideal join that
  pays only for pairs passing disjointness lands on the floor.**
- **The one slack left: the pairing step, which is orthogonal vectors on digit masks.** Ideal inside a transversal
  unit: ×8–27 on the pair term (A2 I8); dual trees cost 6–10× a flat AND, block prunes ×1.0–1.2, digit keys
  ×1.3–1.5; G2's sorted-chunk skip keeps 0.45–0.58 of chunk incidences.
- **Verdict:** no method below exhaustive, with measurements behind each angle. What remains is constant-factor
  structure: G2 (≈ ×5 at b64 if the GPU costs hold) and whatever of the pairing gap a GPU can take.

## N5.1 Adversarial review of the no-shortcut argument (2026-11-10, agent, no hardware; `N5/REVIEW.md`, `N5/raw/` (`psj_mc.py`, `model.py`, `psj_floor.py`, `gap64.py` and outputs); ~25 CPU-seconds)

No hole that changes the exponent. Step 1 of the argument corrected: a pair with overlap o knows
2(L + o) digits. Prefix–suffix join model: flat floor ≈ 2e18 AND-units at b62, 1.6e19 at b64;
output-sensitive floor 3.4e17 / 1.6e18; information floor 4e10 / 5e11 (unreachable: list building).
The uniform-digit model holds within 10–20 % down to joint pass rates of 1e-6 (tops measured/model
0.87–0.94 at b62, bottoms 0.76–0.95). Lattice prescription ×3000–5000 worse than the join; partial
edge digits ≤ ×1.01 per base; cost per expected find at b150 ≥ 1e34 even with free lists and a
perfect join. One open engineering idea (digit-key indexed pairing, N10).

## L8.1 Near-miss tail test of the probability model (2026-11-01, agent; `L8/RESULTS.md`, `L8/models.py` etc., `L8/data/`)

Exact detailed histograms for bases 12–49 + base 50's 24 % sample (~1.1e9 numbers in the top 7
bins; brute-force recount of b20/22/24 matches the API). **Near tail (3–6 missing digits): the
project's model applied at every depth fits within 2–3 % (pooled 0.97–0.98); the plain iid model is
13 % high** (so dropping August's ×0.846 was right). **A leading-digit factor is missing from λ**:
the top digits of n² and n³ are both set by n's top digits; adding the top digit of each power
brings depths 3–6 to 0.99–1.00 and explains the per-base scatter (χ² 3,890 → 156 over 25 bases;
correlation 0.91); at k = b it is 0.86–1.06 per base; folding it in moves today's 5.45 % to 5.34 %
(ahead: b60 ×0.99, b62 ×0.91, b64 ×1.02). **Two missing digits: 512 observed vs 582 expected, ratio
0.88 [0.81–0.96]**, even across bases but mostly from the bases that flagged it in August; the bases
added since give 0.96 [0.82–1.12]; no arithmetic cause found. One/zero missing: 7 vs 5.7, 0 vs 0.05.
**For the cost model:** the correction at k = b is ~0.67–1.0 (0.53–1.14 with CIs); today's 5.45 %
→ **~4.7 % best guess (3.7–5.3 %)**; nothing shows under-prediction; costs and search order
unchanged; METHODOLOGY's "the tail is untested" → "tested to two missing digits; may be up to
~1.5× optimistic"; 77 % of today's odds come from bases 12–25. Per-base factors: `L8/data/top_factor.csv`.
Proposed: add the leading-digit factor to
`scratchpad/2026-08-cost-probability/build.py` and the METHODOLOGY note.
