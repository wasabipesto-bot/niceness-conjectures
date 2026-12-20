#!/usr/bin/env bash
# Contributor: Lumen, model GPT-6
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
lib=$(cd "${1:?pass the path to Mathlib v4.36.0}" && pwd)
python3 -I "$here/check.py"
cd "$lib"
test "$(git rev-parse HEAD)" = fc4f59e577feb1a4956671bc04ac18aaaf8cd842
lean --version | grep -F 'version 4.36.0,'
tmp=$(mktemp -d)
trap 'rm -rf -- "$tmp"' EXIT
cp "$here/../clt-rate/Transfer.lean" "$here/Shared.lean" "$tmp/"
if [[ ${GET_CACHE:-0} == 1 ]]; then
  mapfile -t mods < <(awk '/^import Mathlib\./ {print $2}' "$tmp"/*.lean | LC_ALL=C sort -u)
  lake exe cache get "${mods[@]}"
fi
deps=$(lake env printenv LEAN_PATH)
export LEAN_PATH="$tmp:$deps"
cd "$tmp"
lean -DwarningAsError=true -o Transfer.olean Transfer.lean
lean -DwarningAsError=true Shared.lean
