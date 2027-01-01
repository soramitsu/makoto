import HostProjectedOrdinaryBodiesPackage

/-! Recheck the body partition independently of the public-goal
    count from HostProjectedAllPostsProbe. Run the decoded unit tests
    and inspect the same entry with an exhausted fuel supply. -/
open Makoto.S1 Schema Raw Full HostReserve.Projected Goal.WindowsMeaning
open HostLive.StaticFlow.Dynamic.Declared.Split.Plan
set_option autoImplicit false
set_option maxRecDepth 8192

private def failed {α : Type} (why : String) : IO α := throw (IO.userError why)
private def obs : HostBox.Obs := fun _ _ => []

private def unitTest (p : Schema.Program) (i : Nat) : IO Unit := do
  let req : HostBox.Request obs :=
    ⟨i,[],⟨65536,64⟩,65536,fun _ => true,17,
      fun _ a => Host.fallback obs a.call a.initial,Effects.World.finite [],Calls.noInput⟩
  let .success ans := HostReserve.enter p req | failed s!"{p.package} test {i}"
  unless ans.value == Full.unit do failed s!"{p.package} unit {i}"
  let .rejected .limit _ _ := HostReserve.enter p {req with fuel := 0}
    | failed s!"{p.package} budget {i}"

private structure Counts where
  count : Nat := 0
  tasks : Nat := 0
  empty : Nat := 0
  units : Nat := 0
  tests : Nat := 0
  guards : Nat := 0
  clauses : Nat := 0

def main (args : List String) : IO Unit := do
  let [dir] := args | failed "inputs directory"
  let mut totals : Counts := {}
  for name in ["codec","crypto","divrem","files","fill","gate","ledger","mask",
      "octet","pair","search","tls","transfer","workspace","echo"] do
    let bs := (← IO.FS.readBinFile (dir ++ "/" ++ name ++ ".json")).data.toList
    let some p := Raw.decodeAll bs | failed s!"{name} decode"
    let some ids := Generated.remaining p | failed s!"{name} task discovery"
    let some model := Goal.WindowsMeaning.select p | failed s!"{name} interpretation"
    let ordinary := OrdinaryBodies.ordinary p ids
    unless p.package == name && ids == (if name == "echo" then [10] else []) &&
        ordinary.length + ids.length == (p.fns.filter (·.body.isSome)).length &&
        AllPosts.scan p ids && Specifications.scan p model ids do failed s!"{name} scope"
    totals := {totals with tasks := totals.tasks + ids.length, count := totals.count + ordinary.length}
    for (f,i) in ordinary do
      if ids.contains i || !f.body.isSome || !Ensure.supported f.ret then
        failed s!"{name} invalid ordinary row {i}"
      totals := {totals with
        empty := totals.empty + f.ensures.isEmpty.toNat
        units := totals.units + (f.ret == .Unit).toNat
        clauses := totals.clauses + f.ensures.length}
      for (c,j) in f.requires.zipIdx do
        let edit := {c with prop := {c.prop with kind := .Local (f.locals.length+1)}}
        let bad := {f with requires := f.requires.set j edit}
        let q := {p with fns := p.fns.set i bad}
        if Specifications.scan q model ids then failed s!"{name} invalid requires {i} {j}"
        totals := {totals with guards := totals.guards+1}
      if f.test then
        unless f.params.isEmpty && f.ret == .Unit && f.requires.isEmpty do
          failed s!"{name} test signature {i}"
        unitTest p i
        totals := {totals with tests := totals.tests+1}
    IO.println s!"{name} {ordinary.length} ordinary, {ids.length} scheduled."
    (← IO.getStdout).flush
  unless totals.count == 73 && totals.tasks == 1 && totals.empty == 43 && totals.units == 33 &&
      totals.guards == 13 && totals.clauses == 72 && totals.tests == 19 do failed "coverage"
  IO.println s!"{totals.count} ordinary, {totals.empty} without ensures, {totals.units} unit, {totals.tasks} scheduled."
  IO.println s!"Rejected {totals.guards} invalid preconditions. Passed {totals.tests} unit tests and fuel limits."
