import HostFlowDynamicReduced

/-! Search for ordinary parts independently. The proof rechecks the
    complete part against the original package and first-choice rows.
    This probe tests the structural hypotheses, without assuming a
    service execution route or manufacturing answers to obligations. -/
open Makoto.S1 Raw Full Goal HostLive StaticFlow Dynamic Declared
set_option autoImplicit false
set_option maxRecDepth 8192

private def bad {α : Type} (msg : String) : IO α := throw (IO.userError msg)

private def shrink (p : Schema.Program) : Nat → List Nat → List Nat
  | 0,ids => ids
  | n+1,ids =>
    let q := Subset.program p ids.contains
    let left := ids.filter fun i => q.fns[i]?.any fun f =>
      Calls.function handed q f && equalRows p q f
    if ids == left then ids else shrink p n left

private def controls (p : Schema.Program) (i : Nat) : IO Unit := do
  let some f := p.fns[i]? | bad "no shared entry"
  let set (j : Nat) (count : Nat) :=
    let locals := f.locals.zipIdx.map fun (d,k) =>
      {d with ty := if k = j then .Shared .Bool else .Bool}
    {p with fns := p.fns.set i {f with locals,params := f.params.take count}}
  for j in [:f.params.length] do
    unless Split.shared (set j (j+1)) i && !Split.shared (set j j) i do
      bad "confused handle argument with a later local"
  let missing := {p with fns := p.fns.set i {f with body := none}}
  if Split.shared missing i then bad "bodyless slot classified as an entry"

def main (args : List String) : IO Unit := do
  let [dir] := args | bad "expected Windows Core directory"
  let mut ordinary := 0
  let mut questions := 0
  let mut selectedRest := 0
  for name in ["files","gate","crypto","tls","echo"] do
    let bs := (← IO.FS.readBinFile (dir ++ "/" ++ name ++ ".json")).data.toList
    let observer := (← IO.FS.readBinFile (dir ++ "/" ++ name ++ ".ukehi")).data.toList
    let some (_,p,t,_) := mixed bs observer | bad s!"{name} rules two"
    unless p.package == name do bad "wrong package"
    let ids := slotsOf p
    let selected := candidates p
    let kept := shrink p ids.length ids
    let parts := [kept]
    unless Split.valid p parts && Split.valid p (parts ++ parts) do bad "refused ordinary part"
    let raw := ids.filter (Split.shared p)
    let alloc := selected.filter (Split.openAt p parts)
    let task := (remaining p selected).filter (Split.openAt p parts)
    let echo := name == "echo"
    unless raw == (if echo then [7,14] else []) &&
        task == (if echo then [10] else []) do bad "unexpected entry classification"
    for i in raw do controls p i
    for i in ids do
      if kept.contains i then
        unless selected.contains i && Split.openAt p [] i &&
            !Split.openAt p parts i do bad "lost ordinary row"
      else if Split.valid p ((i::kept)::parts) then bad "accepted unsupported addition"
    unless kept.length + raw.length + alloc.length + task.length == ids.length do
      bad "wrong partition"
    let count := (t.functions.filterMap (fun (i,qs) => if kept.contains i then some qs.length else none)).sum
    questions := questions + count
    ordinary := ordinary + kept.length
    selectedRest := selectedRest + alloc.length
    IO.println s!"{name} ordinary {kept} ({count} goals), shared {raw}, allocation {alloc}, mixed {task}"
    (← IO.getStdout).flush
  unless ordinary == 10 && questions == 131 && selectedRest == 19 do bad "changed reduction"
