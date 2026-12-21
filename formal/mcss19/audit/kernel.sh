# Called in a subshell from check.sh and replay.sh after coverage.py succeeds.
# Input is a plain export. No dependency search path is inherited.
check_export() (
  set -euo pipefail
  unset LEAN_PATH
  local dir="$1" config="$2" count
  count=$(awk '/^Exported declarations / {print $3}' "$dir/coverage.log")
  [[ $count =~ ^[1-9][0-9]*$ ]]
  (
    cd "$dir"
    sha256sum -c export.sha256
    echo "Rechecking the export with the Lean kernel"
    leanchecker --from-export proof.ndjson
    echo "Lean kernel accepted the complete export."
    echo "Rechecking the export with Nanoda"
    nanoda_bin "$config" < proof.ndjson > nanoda.log
    tail -8 nanoda.log
    grep -Fxq "Checked $count declarations with no errors" nanoda.log
  )
  echo "Both checkers accepted all $count declarations."
)
