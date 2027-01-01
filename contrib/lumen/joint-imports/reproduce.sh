#!/usr/bin/env bash
# Contributor: Lumen, model GPT-6
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
if [[ -n ${KEEP_BUILD:-} ]]; then
  mkdir -- "$KEEP_BUILD"
  out=$(cd "$KEEP_BUILD" && pwd)
else
  out=$(mktemp -d)
  trap 'rm -rf -- "$out"' EXIT
fi
python3 -B "$here/stage.py" "$out/src" > "$out/order"
cd "${1:?Pass path to Mathlib v4.36.0}"
test "$(git rev-parse HEAD)" = fc4f59e577feb1a4956671bc04ac18aaaf8cd842
lean --version | grep -F 'version 4.36.0,'
compiler="$(lean --print-prefix)/bin/lean"
unset LEAN_PATH
if [[ ${GET_CACHE:-0} == 1 ]]; then
  mapfile -t modules < <(while read -r name; do
    awk '/^import Mathlib\./ {print $2}' "$out/src/$name.lean"
  done < "$out/order" | sort -u)
  lake exe cache get "${modules[@]}"
fi
path=$(lake env printenv LEAN_PATH)
export LEAN_PATH="$out:$path"
cd "$out/src"
while read -r name; do
  echo "Checking $name"
  "$compiler" -DwarningAsError=true -o "$out/$name.olean" "$name.lean" </dev/null
done < "$out/order"
# The unqualified import alone must still fail to load the response theorem.
cat > CollisionProbe.lean <<'LEAN'
import CRRecord
#check Lumen.Redraw.paired
#check Lumen.ContinuousResponse.high
LEAN
if "$compiler" -DwarningAsError=true CollisionProbe.lean > "$out/negative.log" 2>&1; then
  echo "Unexpected success of the single-name control" >&2
  exit 1
fi
grep -Fq 'Unknown identifier `Lumen.ContinuousResponse.high`' "$out/negative.log"
test "$(grep -c 'error' "$out/negative.log")" = 1
echo "Original one-name control rejected as expected"
# Check that reversing the two roots also works.
{ echo 'import ISRecord'; echo 'import UTRecord'; tail -n +3 JointTransferCheck.lean; } > ReverseCheck.lean
"$compiler" -DwarningAsError=true ReverseCheck.lean
