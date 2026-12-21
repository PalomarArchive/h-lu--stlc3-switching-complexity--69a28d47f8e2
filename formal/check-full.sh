#!/usr/bin/env bash
# Fresh local elaboration, per-module replay, complete safe export and check.
# Usage: bash formal/check-full.sh [--kernel-only] [/absolute/path/to/.lake/packages]
set -euo pipefail
cd "$(dirname "$0")"
ulimit -s 65536
export LEAN_NUM_THREADS=2
use_nanoda=1
if [[ ${1:-} == --kernel-only ]]; then use_nanoda=0; shift; fi
if (( $# > 1 )); then echo "Expected at most one package directory." >&2; exit 2; fi
packages=$(cd "${1:-.lake/packages}" && pwd)
pin=fc4f59e577feb1a4956671bc04ac18aaaf8cd842
test -f "$packages/mathlib/.lake/build/lib/lean/Mathlib/Analysis/ODE/ExistUnique.olean"
if test -e "$packages/mathlib/.git"; then
  found=$(git -C "$packages/mathlib" rev-parse HEAD)
  test "$found" = "$pin"
  printf 'Mathlib %s\n' "$found"
fi
lean --version
lean --version | grep -Fq 'version 4.36.0'
tools=(lean leanexport leanchecker)
if (( use_nanoda )); then tools+=(nanoda_bin); fi
for tool in "${tools[@]}"; do
  sha256sum "$(command -v "$tool")" | sed "s|  .*|  $tool|"
done
mkdir -p .build
dir=$(mktemp -d "$PWD/.build/full.XXXXXXXX")
printf 'Fresh directory %s\n' "${dir##*/}"
export LEAN_PATH="$dir"
for d in "$packages"/*; do
  if test -d "$d/.lake/build/lib/lean"; then
    export LEAN_PATH="$LEAN_PATH:$d/.lake/build/lib/lean"
  fi
done
python3 -B audit-full.py "$dir"
here=$PWD
cd "$dir/src"
mapfile -t modules < "$dir/modules"
for name in "${modules[@]}"; do
  echo "Elaborating $name"
  lean -DwarningAsError=true -o "$dir/$name.olean" "$name.lean"
done
lean -DwarningAsError=true Inspect.lean | tee "$dir/inspection.log"
for name in "${modules[@]}"; do
  leanchecker --verbose "$name"
done
mapfile -t exports < "$dir/export"
leanexport Full -- "${exports[@]}" > "$dir/proof.ndjson"
wc -lc < "$dir/proof.ndjson"
cd "$here"
python3 -B audit/coverage.py "$dir/declarations.tsv" "$dir/proof.ndjson" | tee "$dir/coverage.log"
cmp audit/declarations.tsv "$dir/declarations.tsv"
zstd -dc audit/all.ndjson.zst | cmp - "$dir/proof.ndjson"
echo "Fresh inventory and proof export agree byte for byte with the archive."
leanchecker --from-export "$dir/proof.ndjson"
if (( use_nanoda )); then
  nanoda_bin "$dir/nanoda.json" < "$dir/proof.ndjson" > "$dir/nanoda.log"
  tail -8 "$dir/nanoda.log"
  count=$(awk '/^Exported declarations / {print $3}' "$dir/coverage.log")
  [[ $count =~ ^[1-9][0-9]*$ ]]
  grep -Fxq "Checked $count declarations with no errors" "$dir/nanoda.log"
  echo "Both checkers accepted the complete export."
else
  echo "Lean kernel accepted the complete export. Nanoda skipped by request."
fi
