# PR 18 (contrib/lumen/c5-interior) — referee B

**STATE OF THIS FILE: IN PROGRESS (written progressively; the verdict line below is provisional until the line
"FINAL" appears).** Referee B starts from V2, not from the contribution. Working files: `contrib-checks/pr18/B/`.

Log (times from `date -u`):
- 2026-12-15 03:11 UTC start; brief, `TOOLS/IVORY-RULES.md` read.
- by 03:18:41 UTC: `PUSH24/V2/PROOF.md` read in full; `B/FIRST.md` (statement, refutations, List 1 = properties
  of the marginals used by V2) and `B/LISTS.md` (List 2 = uses of "b large", smallest valid base each, from
  `B/v2facts.py` → `B/v2facts.out`) written **before opening any file of the contribution**.
- 03:18:41–03:22:30 UTC: contribution read in full (`PROOF.md`, `NOTES.md`, `Interior.lean`, `check.py`,
  `reproduce.sh`); nothing of it was run.

## Provisional verdict (reading only, before my exact checks of the new marginals)

Every line of the contribution's §§1–3 re-derived by hand: no error found. The new marginals are V2's with one
change: A′ uniform on the non-zero residues (A′_0 unchanged), A_* := (Ā − sA′)/(1 − s) ((A_*)_0 unchanged).
Exact checks at every base 20..215 against List 1: pending (`B/newcheck.py`).
