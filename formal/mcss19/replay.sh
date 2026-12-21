#!/usr/bin/env bash
# Check the exported proof without local .olean files, Mathlib, or source elaboration.
# Usage: bash formal/mcss19/replay.sh
set -euo pipefail
cd "$(dirname "$0")"
if (( $# )); then echo "No arguments expected." >&2; exit 2; fi
ulimit -s 65536
export LEAN_NUM_THREADS=2
unset LEAN_PATH
lean --version | grep -F 'version 4.36.0'
for tool in leanchecker nanoda_bin; do
  sha256sum "$(command -v "$tool")" | sed "s|  .*|  $tool|"
done
sha256sum -c audit/replay.sha256
mkdir -p ../.build
dir=$(mktemp -d "$(cd ../.build && pwd)/mcss-replay.XXXXXXXX")
printf 'Replay directory %s\n' "${dir##*/}"
cp audit/export.sha256 "$dir/"
zstd -dc audit/all.ndjson.zst > "$dir/proof.ndjson"
python3 -B ../audit/coverage.py audit/declarations.tsv "$dir/proof.ndjson" | tee "$dir/coverage.log"
source audit/kernel.sh
check_export "$dir" "$PWD/nanoda.json"
echo "Standalone replay passed."
