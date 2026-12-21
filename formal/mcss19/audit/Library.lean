import MCSS19

/-! Only a reader of the imported environment. Run in formal/mcss19. -/
open Lean

run_cmd do
  let env ← getEnv
  let data ← IO.FS.readFile "audit/mathlib.tsv"
  let mut found := #[]
  for row in (data.trimAscii.toString.splitOn "\n").drop 1 do
    let [source,dep,_,_] := row.splitOn "\t" | throwError "Bad Mathlib row"
    let name := dep.toName
    let some moduleIdx := env.getModuleIdxFor? name | throwError "Missing {name}"
    let file := (toString env.header.moduleNames[moduleIdx.toNat]!).replace "." "/" ++ ".lean"
    let some r ← findDeclarationRanges? name | throwError "No range for {name}"
    let checked := s!"{source}\t{dep}\t{file}\t{r.selectionRange.pos.line}"
    unless checked == row do throwError "Expected {row}, found {checked}"
    found := found.push checked
  unless found.size == 24 do throwError "Unexpected row count"
  IO.println "Mathlib module paths and declaration lines agree for all 24 direct references."
