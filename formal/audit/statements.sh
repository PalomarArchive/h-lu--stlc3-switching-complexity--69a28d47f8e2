#!/usr/bin/env bash
# Inspect the exact public statements against an existing full build.
# Usage: bash formal/audit/statements.sh formal/.build/full.xxxxxxxx [packages]
set -euo pipefail
if (( $# < 1 || $# > 2 )); then
  echo "Usage: bash formal/audit/statements.sh full-build-dir [packages-dir]" >&2
  exit 2
fi
formal=$(cd "$(dirname "$0")/.." && pwd)
build=$(cd "$1" && pwd)
packages=$(cd "${2:-$formal/.lake/packages}" && pwd)
cd "$formal"
ulimit -s 65536
export LEAN_NUM_THREADS=2
export LEAN_PATH="$build"
for d in "$packages"/*; do
  if test -d "$d/.lake/build/lib/lean"; then
    export LEAN_PATH="$LEAN_PATH:$d/.lake/build/lib/lean"
  fi
done
test -s "$build/Full.olean"
cmp audit/declarations.tsv "$build/declarations.tsv"
while read -r module; do
  cmp "$module.lean" "$build/src/$module.lean"
done < "$build/modules"
lean --version | grep -F 'version 4.36.0'
lean -DwarningAsError=true audit/Statements.lean
printf 'Checked %s definitional comparisons and %s statements.\n' \
  "$(grep -c '^#guard_expr ' audit/Statements.lean)" "$(grep -c '^#check ' audit/Statements.lean)"
