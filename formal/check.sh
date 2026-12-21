#!/bin/sh
# Point the optional first argument at a prebuilt .lake/packages directory.
# Only this project's .build is used for outputs.
set -eu
cd "$(dirname "$0")"
ulimit -s 65536
export LEAN_NUM_THREADS=1
packages=${1:-"$PWD/.lake/packages"}
packages=$(cd "$packages" && pwd)
pin=fc4f59e577feb1a4956671bc04ac18aaaf8cd842
test -f "$packages/mathlib/.lake/build/lib/lean/Mathlib/Analysis/Analytic/Constructions.olean"
if test -e "$packages/mathlib/.git"
then
  found=$(git -C "$packages/mathlib" rev-parse HEAD)
  test "$found" = "$pin"
  printf 'Mathlib %s\n' "$found"
fi
mkdir -p .build
dir=$(mktemp -d "$PWD/.build/check.XXXXXXXX")
export LEAN_PATH="$dir"
for d in "$packages"/*
do
  if test -d "$d/.lake/build/lib/lean"
  then
    export LEAN_PATH="$LEAN_PATH:$d/.lake/build/lib/lean"
  fi
done
lean --version
lean --version | grep -Fq 'version 4.36.0'
for name in SwitchFlows SwitchLower SwitchUpper Switching
do
  echo "Elaborating $name"
  lean -DwarningAsError=true -o "$dir/$name.olean" "$name.lean"
done
for name in SwitchFlows SwitchLower SwitchUpper Switching
do
  leanchecker --verbose "$name"
done
leanexport Switching -- Switching.counterexample Switching.matching Switching.odd_exact \
  Switching.negative_requires_many Switching.arc_iff > "$dir/proof.ndjson"
wc -lc < "$dir/proof.ndjson"
if test -f ../verification/proof.ndjson.zst
then
  zstd -dc ../verification/proof.ndjson.zst | cmp - "$dir/proof.ndjson"
  echo "Fresh export agrees byte for byte with the archived proof."
fi
leanchecker --from-export "$dir/proof.ndjson"
nanoda_bin nanoda.json < "$dir/proof.ndjson" > "$dir/nanoda.log"
cat "$dir/nanoda.log"
grep -Eiq 'Checked 22985 declarations with no errors' "$dir/nanoda.log"
printf 'Both checkers accepted the exported declarations.\n'
