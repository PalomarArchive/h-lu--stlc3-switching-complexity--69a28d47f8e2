#!/usr/bin/env bash
# Run the original and revised type checks against one fresh combined build.
# Usage: bash formal/mcss19/audit/statements.sh formal/.build/mcss.XXXXXXXX [packages]
set -euo pipefail
if (( $# < 1 || $# > 2 )); then
  echo "Expected combined build directory and optional packages directory." >&2
  exit 2
fi
here=$(cd "$(dirname "$0")/.." && pwd)
build=$(cd "$1" && pwd)
packages=$(cd "${2:-$here/../.lake/packages}" && pwd)
cd "$here"
ulimit -s 65536
export LEAN_NUM_THREADS=2
export LEAN_PATH="$build"
for d in "$packages"/*; do
  if [[ -d "$d/.lake/build/lib/lean" ]]; then
    export LEAN_PATH="$LEAN_PATH:$d/.lake/build/lib/lean"
  fi
done
test -s "$build/Full.olean"
test -s "$build/MCSS19.olean"
cmp audit/declarations.tsv "$build/declarations.tsv"
while read -r module; do
  path="$module.lean"
  if [[ -f "../$path" ]]; then path="../$path"; fi
  cmp "$path" "$build/src/$module.lean"
done < "$build/modules"
lean --version | grep -F 'version 4.36.0'
for source in ../audit/Statements.lean audit/Statements.lean; do
  sha256sum "$source"
  lean -DwarningAsError=true "$source"
  printf 'Checked %s definitional comparisons and %s statement queries in %s.\n' \
    "$(grep -c '^#guard_expr ' "$source")" "$(grep -c '^#check ' "$source")" "$source"
done
sha256sum audit/Library.lean audit/mathlib.tsv
lean -DwarningAsError=true audit/Library.lean
python3 -B audit/sensitivity.py

