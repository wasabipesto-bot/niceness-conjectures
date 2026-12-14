#!/usr/bin/env bash
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
lib=${1:?Usage: bash replay.sh /path/to/mathlib4}
python3 "$here/effective/audit.py"
# The old scripts include their historical ledger. Its result is redundant.
bash "$here/../c12-effective/reproduce.sh" "$lib"
bash "$here/../c12-continuity/reproduce.sh" "$lib"
