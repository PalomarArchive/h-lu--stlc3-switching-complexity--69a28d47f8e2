#!/usr/bin/env bash
# Replay the standalone proof export. No .olean or Mathlib checkout is needed.
set -euo pipefail
cd "$(dirname "$0")"
ulimit -s 65536
export LEAN_NUM_THREADS=1
unset LEAN_PATH
archive=../verification/proof.ndjson.zst
expected=84cf51b4d4bfdab66c157402ed4764092d3dd01b58ae5be0f47f4233c3372d6a
found=$(zstd -dc "$archive" | sha256sum | cut -d' ' -f1)
test "$expected" = "$found"
printf 'SHA-256 of uncompressed declarations verified, %s\n' "$found"
lean --version | grep 'version 4.36.0'
zstd -dc "$archive" | leanchecker --from-export /dev/stdin
report=$(zstd -dc "$archive" | nanoda_bin nanoda.json)
printf '%s\n' "$report"
grep -Eq 'Checked 22985 declarations with no errors' <<< "$report"
printf 'Standalone kernel and Nanoda replay passed.\n'
