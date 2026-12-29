import DataRankedCombined

/-! Measure the equation scanner on canonical Core files. Function
    indices supply levels and the last parameter supplies the key.
    This fixed choice is separate from the general theorem. -/

open Makoto.S1 Schema Raw Full Goal
set_option autoImplicit false
set_option maxRecDepth 8192

private def plan (p : Program) : Ranked.Plan :=
  ⟨id,fun i => ((p.specFns[i]?).bind fun f => f.params.getLast?).getD 0⟩

def main (paths : List String) : IO Unit := do
  if paths.isEmpty then throw (IO.userError "expected canonical Core files")
  let mut declared := 0
  let mut covered := 0
  let mut accepted := 0
  let mut combined := 0
  for path in paths do
    let bytes := (← IO.FS.readBinFile path).data.toList
    let some tree := jsonAt (bytes.length+1) bytes | throw (IO.userError s!"invalid JSON in {path}")
    unless Windows.CoreBytes.encode (bytes.length+1) tree == some (packQuick bytes) do
      throw (IO.userError s!"noncanonical Core in {path}")
    let some p := Schema.decode tree | throw (IO.userError s!"invalid Core in {path}")
    let ok := Ranked.recognized p (plan p)
    let all := Ranked.Combined.accepts p (plan p)
    IO.println s!"{p.package} {p.specFns.length} declarations, ranked {ok}, combined {all}"
    if all then combined := combined + 1
    declared := declared + p.specFns.length
    if ok then
      accepted := accepted + 1
      covered := covered + p.specFns.length
  IO.println s!"Ranked {accepted}/{paths.length} tables covering {covered}/{declared} declarations."
  IO.println s!"Combined {combined}/{paths.length} tables."
