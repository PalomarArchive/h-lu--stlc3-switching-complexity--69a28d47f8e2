#!/usr/bin/env bash
# No .olean files, Lean sources, network access or Mathlib checkout are needed.
# Usage: bash formal/replay-full.sh [--kernel-only]
set -euo pipefail
cd "$(dirname "$0")"
ulimit -s 65536
export LEAN_NUM_THREADS=2
unset LEAN_PATH
use_nanoda=1
if [[ ${1:-} == --kernel-only ]]; then use_nanoda=0; shift; fi
if (( $# != 0 )); then echo "Expected [--kernel-only]." >&2; exit 2; fi
lean --version | grep 'version 4.36.0'
sha256sum -c audit/replay.sha256
mkdir -p .build
dir=$(mktemp -d "$PWD/.build/replay.XXXXXXXX")
printf 'Replay directory %s\n' "${dir##*/}"
zstd -dc audit/all.ndjson.zst > "$dir/proof.ndjson"
python3 -B audit/coverage.py audit/declarations.tsv "$dir/proof.ndjson" | tee "$dir/coverage.log"
grep -Fxq 'Export SHA-256 cf613b40e00d628506470e3328777a2e9449fa3bafe5b1c0b2670d2d2cbc2fa8' "$dir/coverage.log"
leanchecker --from-export "$dir/proof.ndjson"
if (( use_nanoda )); then
  nanoda_bin nanoda-full.json < "$dir/proof.ndjson" > "$dir/nanoda.log"
  tail -8 "$dir/nanoda.log"
  count=$(awk '/^Exported declarations / {print $3}' "$dir/coverage.log")
  [[ $count =~ ^[1-9][0-9]*$ ]]
  grep -Fxq "Checked $count declarations with no errors" "$dir/nanoda.log"
  echo "Standalone Lean kernel and Nanoda replay passed."
else
  echo "Standalone Lean kernel replay passed. Nanoda skipped by request."
fi
