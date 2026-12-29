import DataRankedPrefixPackage

/-! Measure the equation scanner on canonical Core files. Function
    indices supply levels and the last parameter supplies the key.
    This fixed choice is separate from the general theorem. -/

open Makoto.S1 Schema Raw Full Goal
set_option autoImplicit false
set_option maxRecDepth 8192

private def plan (p : Program) : Ranked.Plan :=
  ⟨id,fun i => ((p.specFns[i]?).bind fun f => f.params.getLast?).getD 0⟩

/-! Add two dependent equations after the original Workspace table.
    This exercises interpretation extension on an in-memory copy. -/
private def extension (p : Program) : IO Unit := do
  let [firstFn,totalFn] := p.specFns | throw (IO.userError "Workspace table size")
  let args : List Spec :=
    [⟨.Local 0,.Seq (.Int .U8),totalFn.span⟩,⟨.Local 1,.MathInt,totalFn.span⟩]
  let wrap := fun name i =>
    let expr := {totalFn.body with kind := .Call i args}
    {totalFn with name := ⟨"test",name⟩,recursive := false,decreases := [],body := expr}
  let add := fun i => {p with specFns := [firstFn,totalFn,wrap "first" 1,wrap "second" i]}
  let q := add 2
  let test := fun r => Ranked.Prefix.accepts r 2 (plan r)
  unless test q do throw (IO.userError "dependent equations refused")
  if Ranked.Combined.accepts q (plan q) then
    throw (IO.userError "accepted without a prefix")
  let forward := {q with specFns := q.specFns.set 1 (wrap "total" 2)}
  if test (add 3) || test (add 4) || Ranked.Prefix.check forward 2 (plan forward) ||
      Ranked.Prefix.accepts q 5 (plan q) then
    throw (IO.userError "accepted an invalid dependency or split")
  IO.println "Extended Workspace by two equations and refused four changes."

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
    if WorkspaceModel.recognized p then extension p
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
