#!/usr/bin/env bash
# Contributor: Lumen, model GPT-6
set -euo pipefail
unset PYTHONOPTIMIZE
here=$(cd "$(dirname "$0")" && pwd)
root=$(cd "$here/../../.." && pwd)
lib=$(cd "${1:?Pass the path to Mathlib v4.36.0}" && pwd)
cd "$here"
sha256sum -c SHA256SUMS
work=$(mktemp -d)
trap 'rm -rf -- "$work"' EXIT
cd "$work"
src="$root/F12S/conj12s"
export src
one="$here/../mixed-list"
two="$here/../four-three"
three="$here/../shift-progressions"
python3 -B "$one/generate.py" > MixedLedger.lean
python3 -B "$one/sweep.py" > SweepTable.lean
python3 -B "$two/odd.py" > OddCert.lean
for driver in "$one" "$two"; do
  sed -n '/^# Reconstruct only/,/^} > Audit[0-9]*\.lean$/p' "$driver/reproduce.sh" > extract.sh
  bash -eu extract.sh
done
for name in "$here"/*.lean; do cmp "$name" "$(basename "$name")"; done
echo 'All five Lean sources reproduced.'
g++ -Wall -Wextra -std=c++17 -O3 -fsanitize=undefined -fno-sanitize-recover=all "$three/pilot.cpp" -o pilot
./pilot passed.txt
cmp "$here/passed.txt" passed.txt
test "$(LC_ALL=C sort -u passed.txt | wc -l)" -eq 45382
python3 -B "$three/controls.py" passed.txt
if [[ ${FILES_ONLY:-0} == 0 ]]; then
  bash "$one/reproduce.sh" "$lib"
  bash "$two/reproduce.sh" "$lib"
  bash "$three/reproduce.sh" "$lib"
fi
