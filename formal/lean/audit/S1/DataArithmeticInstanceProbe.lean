import DataArithmeticInstances
import DataCarrierSource
open Makoto.S1 Raw.Full Raw.Full.Goal Raw.Full.Goal.Erased.Interleaved.Table.Compound.Recursive
open HostLive.StaticFlow.Dynamic.Declared.Split.Plan
open HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels
open Coverage.Transcript.ServiceRows Discharged Binding QuestionText Ukehi
open Calls.Series.Control
set_option autoImplicit false
set_option maxRecDepth 8192


private def reject {α : Type} (why : String) : IO α := throw (IO.userError why)

open Arithmetic.Instances

private def altered : Term → Option Term
  | .bin .eq (.app f (.cons (.get ty s (.int 0)) more)) r =>
      some ((Term.app f (.cons (.get ty s (.int 1)) more)).eq r)
  | .bin .eq (.app f (.cons (.set false s i x) .nil)) r =>
      some ((Term.app f (.cons (.set true s i x) .nil)).eq r)
  | .bin .eq (.app f (.cons first (.cons (.int k) .nil))) r =>
      some ((Term.app f (.cons first (.cons (.int (k+1)) .nil))).eq r)
  | _ => none

private def controls (p : Schema.Program) (g : Obligation) : IO Unit := do
  let solve := fun q h => (method 6 3).solve q (Carriers.Live.weaken (.obligation h))
  if (Arithmetic.ReadAlias.method 6 3).solve p (Carriers.Live.weaken (.obligation g)) then
    reject "old method already accepts the law"
  unless solve p g && solve {p with package := "other"} g do reject "expected a call law"
  let some changed := altered g.claim | reject "unknown law shape"
  let missing := if p.package == "codec" then {g with binders := []} else {g with hyps := []}
  for mutation in [missing,{g with claim := changed},{g with cls := .assertion},
      {g with claim := .prop false}] do
    if solve p mutation then reject s!"{p.package} accepted changed law at {g.site}"
  let alteredBodies := p.specFns.map fun f => {f with body := {f.body with kind := .Int "0"}}
  if solve {p with specFns := alteredBodies} g || solve {p with specFns := []} g then
    reject s!"{p.package} accepted wrong definitions at {g.site}"

private def expectedInstances : List (String × Nat × List Nat × List Nat) :=
  [("codec",52,[4],[2,3,7,12,21,23,27,28,37,41,43,45,47]),
   ("ledger",77,[21,22],[8,14,15,26,66,67,70]),
   ("mask",11,[4,4],[1,2,6,8,10])]

def main (args : List String) : IO Unit := do
  let [dir] := args | reject "input directory"
  let mut total := 0
  for (name,size,sites,positions) in expectedInstances do
    let raw ← IO.FS.readBinFile (dir ++ "/" ++ name ++ ".json")
    let some (p,t,ids) := Carriers.Live.inspect raw.data.toList Generated.Recursive.Search.flat 2 64
      | reject s!"{name} generation or domain"
    let laws := Discharged.extra t
    unless p.package == name && ids.isEmpty && (published t).length == size &&
        laws.map (·.site) == sites.map some do reject s!"{name} changed positions"
    unless localLaws p t do reject s!"{name} missing local proof"
    if (published t).any (fun c => check p (Carriers.Live.weaken c)) then
      reject s!"{name} unexpected public law"
    total := total + size
    for g in laws do controls p g
    let before := (Carriers.Live.work (Arithmetic.ReadAlias.method 6 3) p t).map Prod.snd
    let after := (Carriers.Live.work (method 6 3) p t).map Prod.snd
    let localIds := List.range' size sites.length
    unless after == positions && before == positions ++ localIds do
      reject s!"{name} remaining work {before} -> {after}"
    IO.println s!"{name} proved {localIds}, six mutations per law refused, remaining {after}"
    (← IO.getStdout).flush
  for name in ["crypto","divrem","echo","files","fill","gate","octet","pair","search",
      "tls","transfer","workspace"] do
    let raw ← IO.FS.readBinFile (dir ++ "/" ++ name ++ ".json")
    let some (p,t,ids) := Carriers.Live.inspect raw.data.toList Generated.Recursive.Search.flat 2 64
      | reject s!"{name} generation or domain"
    unless p.package == name && ids == (if name == "echo" then [10] else []) &&
        (Discharged.extra t).isEmpty do reject s!"{name} changed entry or internal laws"
    if (published t).any (fun c => check p (Carriers.Live.weaken c)) then
      reject s!"{name} unexpected public law"
    total := total + (published t).length
  unless total == 847 do reject "public rows"
  IO.println "15 packages, 5/5 local laws, 30 mutations rejected, 847 public claims unchanged."
