import HostFlowDynamicLoopRows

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

private def wrappers (p : Schema.Program) (i : Nat) : IO Unit := do
  let some f := p.fns[i]? | bad "no wrapper"
  let some [call,ret] := f.body | bad "wrong wrapper shape"
  let .Call dst target args gs := call.kind | bad "missing call"
  let some _ := dst | bad "missing result"
  let some c := f.ensures.head? | bad "missing contract"
  let outside := {c with prop := {c.prop with kind := .Call p.specFns.length []}}
  let changed := fun body => {f with body := some body}
  let badBodies := [
    {f with body := none},
    {f with ensures := outside::f.ensures},
    changed [call,{ret with kind := .Return (some (.Copy f.locals.length))}],
    changed [{call with kind := .Call dst (.Fn i) args gs},ret],
    changed [{call with kind := .Call dst target args.dropLast gs},ret],
    changed [ret,call,ret]]
  for edit in badBodies do
    let q := {p with fns := p.fns.set i edit}
    if (Split.Loops.inspect q i).isSome then bad "accepted changed status wrapper"
  -- Slot numbers and function names are deliberately outside this rule.
  let later := {p with fns := p.fns ++ [{f with name := ⟨"other","status"⟩}]}
  unless (Split.Loops.inspect later p.fns.length).isSome do bad "refused relocated wrapper"

private def countdown (p : Schema.Program) (i : Nat) : IO Unit := do
  let some f := p.fns[i]? | bad "missing loop body"
  let some [first,loop,ret] := f.body | bad "changed sender"
  let .While head test inv _ code label := loop.kind | bad "missing loop"
  let changed := {loop with kind := .While head test inv [] code label}
  let edits := [{f with mayDiverge := true},{f with body := some [first,changed,ret]}]
  for edit in edits do
    let q := {p with fns := p.fns.set i edit}
    if (Split.Loops.inspect q i).isSome then bad "unchecked loop bound"

def main (args : List String) : IO Unit := do
  let [dir] := args | bad "expected Windows Core directory"
  let mut ordinary := 0
  let mut questions := 0
  let mut selectedRest := 0
  let mut localGoals := 0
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
    let alloc := selected.filter (Split.Loops.pending p parts)
    let matched := selected.filter (fun i => Split.openAt p parts i && (Split.Loops.inspect p i).isSome)
    unless matched == (if name == "crypto" then [7] else if name == "echo" then [5] else []) do
      bad "changed local host rules"
    for i in matched do
      let some (_,gs) := Split.Loops.inspect p i | bad "lost host obligations"
      let some (_,published) := t.functions.find? (fun x => x.1 == i) | bad "no issued row"
      letI : DecidableEq Obligation := fun a b => by
        cases a
        cases b
        rw [Obligation.mk.injEq]
        infer_instance
      unless decide (gs = published) do bad "changed host questions"
      if name == "echo" then countdown p i else wrappers p i
      localGoals := localGoals + gs.length
    let task := (remaining p selected).filter (Split.Loops.pending p parts)
    let echo := name == "echo"
    unless raw == (if echo then [7,14] else []) &&
        task == (if echo then [10] else []) do bad "unexpected entry classification"
    for i in raw do controls p i
    for i in ids do
      if kept.contains i then
        unless selected.contains i && Split.openAt p [] i &&
            !Split.openAt p parts i do bad "lost ordinary row"
      else if Split.valid p ((i::kept)::parts) then bad "accepted unsupported addition"
    unless kept.length + raw.length + matched.length + alloc.length + task.length == ids.length do
      bad "wrong partition"
    let count := (t.functions.filterMap (fun (i,qs) => if kept.contains i then some qs.length else none)).sum
    questions := questions + count
    ordinary := ordinary + kept.length
    selectedRest := selectedRest + alloc.length
    IO.println s!"{name} ordinary {kept} ({count} goals), shared {raw}, local host {matched}, allocation {alloc}, mixed {task}"
    (← IO.getStdout).flush
  unless ordinary == 10 && questions == 131 && localGoals == 31 && selectedRest == 17 do bad "changed reduction"
