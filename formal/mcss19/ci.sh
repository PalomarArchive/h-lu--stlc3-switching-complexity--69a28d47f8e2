#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
here=$PWD
packages=$(cd ../.lake/packages && pwd)
pin=fc4f59e577feb1a4956671bc04ac18aaaf8cd842
test "$(git -C "$packages/mathlib" rev-parse HEAD)" = "$pin"
test -z "$(git -C "$packages/mathlib" status --porcelain --untracked-files=no)"
lean --version | grep -F 'version 4.36.0'
export LEAN_NUM_THREADS=2
ulimit -s 65536
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
python3 -B audit/snapshot.py "$work"
export LEAN_PATH="$work"
for d in "$packages"/*; do
  if [[ -d "$d/.lake/build/lib/lean" ]]; then
    export LEAN_PATH="$LEAN_PATH:$d/.lake/build/lib/lean"
  fi
done
(
  cd "$work/src"
  mapfile -t modules < "$work/modules"
  test "${#modules[@]}" -eq 612
  for name in "${modules[@]}"; do
    lean -DwarningAsError=true -o "$work/$name.olean" "$name.lean"
  done
  lean -DwarningAsError=true Inspect.lean
)
lean -DwarningAsError=true audit/Statements.lean
sha256sum -c audit/replay.sha256
zstd -dc audit/all.ndjson.zst > "$work/proof.ndjson"
(
  cd "$work"
  sha256sum -c "$here/audit/export.sha256"
)
python3 -B ../audit/coverage.py audit/declarations.tsv "$work/proof.ndjson"
env -u LEAN_PATH leanchecker --from-export "$work/proof.ndjson"
echo "Clean source build, statement/dependency audit and archived Lean replay passed."
