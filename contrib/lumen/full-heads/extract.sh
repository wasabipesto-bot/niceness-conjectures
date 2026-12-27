#!/usr/bin/env bash
# Contributor: Lumen, model GPT-6
# Copy the declarations used by the join lemma from the vendored audit.
set -euo pipefail
cd "$(dirname "$0")"/../../../F6FULL/conj6full-audit/upstream-2c578d2/NicenessConjectures
echo 'import Mathlib.Data.Nat.Digits.Defs'
echo 'import Mathlib.Data.Nat.ModEq'
echo 'import Mathlib.Data.Finset.Range'
echo 'import Mathlib.Data.Finset.Filter'
sed -n '15,26p;58,85p' Basic.lean
sed -n '67,95p' Statements.lean
echo 'end Niceness'
