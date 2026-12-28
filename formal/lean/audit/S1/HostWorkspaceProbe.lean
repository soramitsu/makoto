import HostWorkspaceRelease

open Makoto.S1 Raw Full Goal WorkspaceRows
open HostReserve.VC.Package.Workspace
set_option autoImplicit false

private def different : Recipe :=
  ⟨false,[],.prop true,by intros; simp⟩

private def additional (r : Recipe) : Recipe :=
  ⟨r.atIndex,.prop false :: r.hyps,r.claim,
   by intro _ p ρ eqs fits h; exact r.proof p ρ eqs fits fun a mem => h a (.tail _ mem)⟩

private def failCheck {α : Type} (why : String) : IO α :=
  throw (IO.userError ("workspace " ++ why))

def main (args : List String) : IO Unit := do
  let [path] := args | failCheck "expected core.json"
  let bs := (← IO.FS.readBinFile path).data.toList
  let some p := complete bs | failCheck "verification"
  unless p.fns.length == 8 && rows.map List.length == [0,0,0,0,0,2,52,1] do
    failCheck "shape"
  unless (verify (bs ++ [32]) rows).isNone do failCheck "trailing byte"
  let some worker := rows[6]? | failCheck "worker"
  let some post := worker[43]? | failCheck "recurrence"
  for (name,changed) in [
      ("missing body",rows.take 7),
      ("missing goal",rows.set 6 (worker.take 51)),
      ("changed order",rows.set 6 worker.reverse),
      ("other claim",rows.set 6 (worker.set 43 different)),
      ("extra premise",rows.set 6 (worker.set 43 (additional post)))] do
    unless !table p changed do failCheck name
  let some f := p.fns[6]? | failCheck "declaration"
  let some gs := goals p f | failCheck "goals"
  let some g := gs[37]? | failCheck "subtraction"
  unless check r6_37 g && !check r6_37 {g with binders := []} do failCheck "missing binder"
  unless !WorkspaceModel.recognized {p with specFns := p.specFns.reverse} do
    failCheck "swapped definitions"
  unless p.examples.length == 6 && p.specFns.length == 2 && p.lemmas.isEmpty do
    failCheck "declarations"
  let some qs := SpecQuestions.goals p 1 | failCheck "recursive definition"
  let some add := SpecQuestions.goals p 0 | failCheck "addition definition"
  unless qs.length == 8 && add.length == 1 do failCheck "specification count"
  let some previous := qs[4]? | failCheck "recursive precondition"
  unless !DeclarationRows.accepts recipes {previous.obligation with binders := []} do
    failCheck "missing specification binder"
  let unknown : Term := .app 2 (.cons (.int 0) (.cons (.int 1) .nil))
  unless !WorkspaceExamples.accepts (.not (.bin .eq (.int 0) unknown)) do
    failCheck "unsupported negation"
  IO.println "workspace functions=8 bodies=3 rows=55 specs=9 examples=6 controls=10"
