#!/usr/bin/env bash
# Comprehensive offline reproduction (see audit/VERIFY.md for smaller checks).
set -euo pipefail
if (( $# > 1 )); then echo "Expected at most one packages directory." >&2; exit 2; fi
if (( $# )); then packages=$(cd "$1" && pwd -P); fi
cd "$(dirname "$0")"
if (( $# == 0 )); then packages=$(cd ../.lake/packages && pwd -P); fi
mkdir -p ../.build
records=$(mktemp -d "$(cd ../.build && pwd -P)/records.XXXXXXXX")
echo "New records in $records"
python3 -B audit/pristine.py
python3 -B audit/inputs.py | tee "$records/inputs.log"
python3 -B audit/revision.py | tee "$records/revision.log"
bash check.sh "$packages" 2>&1 | tee "$records/build.log"
bash replay.sh 2>&1 | tee "$records/replay.log"
python3 -B audit/isolated.py 2>&1 | tee "$records/isolated.log"
bash audit/postcheck.sh "$records" "$packages"
python3 -B audit/resource.py "$packages" | tee "$records/resource.log"
python3 -B audit/samples.py | tee "$records/samples.log"
python3 -B audit/columns.py | tee "$records/columns.log"
for f in inputs revision resource samples columns; do
  cmp "audit/$f.log" "$records/$f.log"
done
echo "Complete offline reproduction passed."
