#!/usr/bin/env bash
# Usage: bash formal/mcss19/check.sh [/absolute/path/to/.lake/packages]
# The baseline and additions are rebuilt from a single private source snapshot.
set -euo pipefail
cd "$(dirname "$0")"
if (( $# > 1 )); then echo "Expected at most one package directory." >&2; exit 2; fi
here=$PWD
packages=$(cd "${1:-../.lake/packages}" && pwd)
ulimit -s 65536
export LEAN_NUM_THREADS=2
pin=fc4f59e577feb1a4956671bc04ac18aaaf8cd842
test -f "$packages/mathlib/.lake/build/lib/lean/Mathlib/Analysis/ODE/ExistUnique.olean"
if [[ -e "$packages/mathlib/.git" ]]; then
  test "$(git --no-optional-locks -C "$packages/mathlib" rev-parse HEAD)" = "$pin"
  test -z "$(git --no-optional-locks -C "$packages/mathlib" status --porcelain --untracked-files=no)"
  printf 'Mathlib %s (clean tracked files)\n' "$pin"
else
  echo "Mathlib checkout has no .git metadata. Version not independently confirmed." >&2
fi
lean --version | grep -F 'version 4.36.0'
for tool in lean leanchecker leanexport nanoda_bin; do
  sha256sum "$(command -v "$tool")" | sed "s|  .*|  $tool|"
done
mkdir -p ../.build
dir=$(mktemp -d "$(cd ../.build && pwd)/mcss.XXXXXXXX")
printf 'Fresh directory %s\n' "${dir##*/}"
export LEAN_PATH="$dir"
for d in "$packages"/*; do
  if [[ -d "$d/.lake/build/lib/lean" ]]; then
    export LEAN_PATH="$LEAN_PATH:$d/.lake/build/lib/lean"
  fi
done
python3 -B audit/snapshot.py "$dir"
cp audit/export.sha256 "$dir/"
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
echo "Strict elaboration and per-module kernel replay passed for ${#modules[@]} modules."
source "$here/audit/prior.sh"
compare_prior "$here"
mapfile -t exports < "$dir/export"
leanexport MCSS19 -- "${exports[@]}" > "$dir/proof.ndjson"
wc -lc < "$dir/proof.ndjson"
cd "$here"
python3 -B ../audit/coverage.py "$dir/declarations.tsv" "$dir/proof.ndjson" | tee "$dir/coverage.log"
cmp audit/declarations.tsv "$dir/declarations.tsv"
zstd -dc audit/all.ndjson.zst | cmp - "$dir/proof.ndjson"
cmp nanoda.json "$dir/nanoda.json"
echo "Fresh inventory and proof export agree byte for byte with the archive."
source audit/kernel.sh
check_export "$dir" "$dir/nanoda.json"
