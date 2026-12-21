# Re-export only the original roots from the *combined* Lean environment.
# Exports of earlier dependencies may otherwise be reordered in a larger file.
compare_prior() (
  set -euo pipefail
  local here="$1" expected=cf613b40e00d628506470e3328777a2e9449fa3bafe5b1c0b2670d2d2cbc2fa8
  local -a prior
  mapfile -t prior < <(awk -F '\t' 'NR>1 && $6!="compiler"{print $4}' "$here/../audit/declarations.tsv")
  [[ ${#prior[@]} == 11661 ]]
  local archive="$here/../audit/all.ndjson.zst"
  zstd -dc "$archive" | sha256sum | grep -Fx "$expected  -"
  leanexport MCSS19 -- "${prior[@]}" | cmp - <(zstd -dc "$archive")
  echo "The 11661 original local declarations from MCSS19 reproduce the baseline export byte for byte."
)
