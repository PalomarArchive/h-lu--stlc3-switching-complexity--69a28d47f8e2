#!/usr/bin/env bash
# Compare new runs, then perform the independent statement, graph and paper checks.
set -euo pipefail
if (( $# != 2 )); then echo "Expected a records directory and prebuilt packages." >&2; exit 2; fi
records=$(cd "$1" && pwd -P)
packages=$(cd "$2" && pwd -P)
cd "$(dirname "$0")/.."
parent=$(cd ../.build && pwd -P)
[[ $records == "$parent"/records.* ]]
test -s "$records/isolated.log"
grep -Fxq "Standalone replay passed." "$records/replay.log"
grep -Fxq "Both checkers accepted all 65687 declarations." "$records/build.log"
name=$(awk '/^Fresh directory / {print $3}' "$records/build.log")
[[ $name =~ ^mcss\.[A-Za-z0-9]{8}$ ]]
build="$parent/$name"
cp "$build/nanoda.log" "$build/coverage.log" "$records/"
python3 -B audit/compare.py "$records" | tee "$records/agreement.log"
bash audit/statements.sh "$build" "$packages" > "$records/statements.log" 2>&1 || {
  tail -n 35 "$records/statements.log"; exit 1;
}
tail -n 1 "$records/statements.log"
python3 -B audit/dependencies.py --build-log "$records/build.log" | tee "$records/dependencies.log"
python3 -B audit/dependencies.py --proof "$build/proof.ndjson" --build-log "$records/build.log" \
  | cmp - "$records/dependencies.log"
echo "Independent proof graph reports agree for the archive and the fresh export."
python3 -B audit/evidence.py "$records" | tee "$records/evidence.log"
python3 -B audit/check_guide.py --mathlib "$packages/mathlib" --records "$records" | tee "$records/guide.log"
