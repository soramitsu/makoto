import HostFlowDynamicPlan

/-! Search for ordinary parts independently. The proof rechecks the
    complete part against the original package and first-choice rows.
    This probe tests the structural hypotheses, without assuming a
    service execution route or manufacturing answers to obligations. -/
open Makoto.S1 Raw Full Goal HostLive StaticFlow Dynamic Declared
set_option autoImplicit false
set_option maxRecDepth 8192

private def bad {α : Type} (msg : String) : IO α := throw (IO.userError msg)

private def shrink (p : Schema.Program) (pairs : Bool) : Nat → List Nat → List Nat
  | 0,ids => ids
  | n+1,ids =>
    let q := Subset.program p ids.contains
    let left := ids.filter fun i => q.fns[i]?.any fun f =>
      Calls.function handed q f && (equalRows p q f || (pairs && Split.Pairs.pair p q f))
    if ids == left then ids else shrink p pairs n left

private def matchesRow (t : CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.ServiceRows.Packet)
    (i : Nat) (gs : List Obligation) : Bool :=
  letI : DecidableEq Obligation := fun a b => by
    cases a
    cases b
    rw [Obligation.mk.injEq]
    infer_instance
  (t.functions.find? (fun x => x.1 == i)).any fun x => decide (gs = x.2)

private def callControls (p : Schema.Program) (i j : Nat) : IO Unit := do
  let some f := p.fns[i]? | bad "missing caller"
  let some g := p.fns[j]? | bad "missing leaf"
  let some code := f.body | bad "missing body"
  let leafEdits := [{g with body := none},{g with mayDiverge := true},
    {g with params := g.params.dropLast},{g with body := some code}]
  for leaf in leafEdits do
    let q := {p with fns := p.fns.set j leaf}
    if Split.CallsToLeaf.found q i then bad "accepted changed leaf"
  let other := {p with fns := p.fns ++ [g,{f with name := ⟨"other","caller"⟩}]}
  if Split.CallsToLeaf.inspect other i p.fns.length then bad "accepted wrong callee index"
  unless Split.CallsToLeaf.inspect other (p.fns.length+1) j do bad "refused relocated caller"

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

private def forwarding (p : Schema.Program) (f : Schema.Func) : IO Unit := do
  let some [call,ret] := f.body | bad "expected one forwarded call"
  let .Call none target [loan,x,y] [] := call.kind | bad "unexpected loan"
  let badArgs := [[loan,y,x],[loan,x,x],[loan,y,y],[.Mut ⟨1,[]⟩,x,y]]
  for args in badArgs do
    let edit := {f with body := some [{call with kind := .Call none target args []},ret]}
    if Goal.Package.Counter.Forward.inspect p edit then bad "changed forwarded argument"

private def retries (p : Schema.Program) (i : Nat) (path : List Nat) : IO Unit := do
  let some f := p.fns[i]? | bad "missing retry function"
  unless Split.Chain.Retry.inspect p i path do bad "missing retry path"
  let renamed := {p with package := "renamed",fns := p.fns.set i {f with name := ⟨"other","retry"⟩}}
  unless Split.Chain.Retry.inspect renamed i path do bad "retry depended on declaration spelling"
  let total := {p with fns := p.fns.set i {f with mayDiverge := false}}
  if Split.Chain.supported total i path then bad "gave a finite bound for arbitrary retries"
  if Split.Chain.Retry.inspect p i path.dropLast then bad "incomplete retry selection"
  let noEntry := {p with entry := none}
  unless Split.Chain.Retry.inspect noEntry i path == (i == 5) do
    bad "confused a retry body with the entry"

private def readerControls (p : Schema.Program) : IO Unit := do
  let some g := p.fns[6]? | bad "reader missing"
  let some [call,copy,len,compare,ret] := g.body | bad "reader layout"
  let changed := {p with fns := p.fns.set 6 {g with body := some [call,len,copy,compare,ret]}}
  if Split.Chain.Borrowed.reader changed then bad "reordered reader"
  let renamed := {p with fns := p.fns.set 6 {g with name := ⟨"other","read"⟩}}
  unless Split.Chain.Borrowed.reader renamed do bad "reader depended on spelling"
  let some left := p.fns[7]? | bad "missing range target"
  let some right := p.fns[8]? | bad "missing value target"
  let swapped := {p with fns := (p.fns.set 7 right).set 8 left}
  if Split.Chain.Borrowed.one swapped || Split.Chain.Borrowed.range swapped then
    bad "interchanged value and range targets"

private def chainControls (p : Schema.Program) (i : Nat) (path : List Nat) : IO Unit := do
  let some f := p.fns[i]? | bad "missing root"
  let some j := path.getLast? | bad "missing leaf"
  let some g := p.fns[j]? | bad "missing leaf function"
  if Split.Chain.supported p i path.dropLast || Split.Chain.supported p i (path.set 0 i) then
    bad "truncated or cyclic chain"
  let changed := {p with fns := p.fns.set j {g with params := g.params.dropLast}}
  if Split.Chain.supported changed i path then bad "lost terminal parameter"
  let moved := {p with fns := p.fns ++ [{f with name := ⟨"other","start"⟩}]}
  unless Split.Chain.supported moved p.fns.length path do bad "refused moved root"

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
  let mut callGoals := 0
  let mut pairGoals := 0
  let mut chainGoals := 0
  for name in ["files","gate","crypto","tls","echo"] do
    let bs := (← IO.FS.readBinFile (dir ++ "/" ++ name ++ ".json")).data.toList
    let observer := (← IO.FS.readBinFile (dir ++ "/" ++ name ++ ".ukehi")).data.toList
    let some (_,p,t,_) := mixed bs observer | bad s!"{name} rules two"
    unless p.package == name do bad "wrong package"
    let ids := slotsOf p
    let selected := candidates p
    let kept := shrink p false ids.length ids
    let parts := [kept]
    unless Split.valid p parts && Split.valid p (parts ++ parts) do bad "refused ordinary part"
    let raw := ids.filter (Split.shared p)
    let matched := selected.filter (fun i => Split.openAt p parts i && (Split.Loops.inspect p i).isSome)
    unless matched == (if name == "crypto" then [7] else if name == "echo" then [5] else []) do
      bad "changed local host rules"
    for i in matched do
      let some (_,gs) := Split.Loops.inspect p i | bad "lost host obligations"
      unless matchesRow t i gs do bad "changed host questions"
      if name == "echo" then countdown p i else wrappers p i
      localGoals := localGoals + gs.length
    let callers := selected.filter fun i =>
      Split.Loops.pending p parts i && Split.CallsToLeaf.found p i
    unless callers == (if name == "tls" then [6] else if name == "echo" then [8,9] else []) do
      bad "unexpected caller list"
    for i in callers do
      let j := if name == "tls" then 5 else 17
      unless Split.CallsToLeaf.inspect p i j && kept.contains j do bad "wrong leaf"
      let some f := p.fns[i]? | bad "missing caller"
      let some g := p.fns[j]? | bad "missing leaf"
      let some qs := HostQuestions.walk p f none | bad "missing caller questions"
      let some gs := Goal.goals p g | bad "missing ordinary questions"
      unless matchesRow t i (qs.mergeSort Obligation.before) && matchesRow t j gs do
        bad "wrong caller or leaf questions"
      callGoals := callGoals + qs.length
      callControls p i j
    let group := shrink p true ids.length ids
    let extra := group.filter (fun i => !kept.contains i)
    unless extra == (if name == "echo" then [13,15,16,18] else []) &&
        Split.Pairs.checked p [group] do bad "changed pair closure"
    let joint := parts ++ [group]
    let q := Subset.program p group.contains
    for i in extra do
      let some f := q.fns[i]? | bad "missing pair function"
      let some code := f.body | bad "missing pair body"
      let some qs := PairQuestions.goals q f | bad "missing pair questions"
      unless Split.Pairs.pair p q f && matchesRow t i (Split.Pairs.issued qs) &&
          Split.CallsToLeaf.pending p parts i && !Split.CallsToLeaf.pending p joint i do
        bad "changed classification or questions"
      if i == 13 then
        unless Goal.Package.Counter.Forward.inspect q f do bad "missing forwarding rule"
        forwarding q f
      let changed := {p with fns := p.fns.set i {f with body := some code.tail}}
      if Split.Pairs.check changed group.contains then bad "dropped a pair instruction"
      if [15,16].contains i && Split.Pairs.check p (group.erase i).contains then bad "dropped a dependency"
      pairGoals := pairGoals + qs.length
    let paths : Split.Chain.Paths := match name with
      | "gate" => [(5,[8]),(6,[5,8])]
      | "tls" => [(7,[6,5]),(8,[6,5]),(9,[8,7,6,5])]
      | "files" => [(6,[5]),(7,[6,5])]
      | "crypto" => [(5,[6,7]),(6,[7]),(8,[5,6,7])]
      | _ => []
    if name == "tls" then readerControls p
    unless Split.Chain.checked p paths do bad "rejected call chain"
    let roots := Split.Chain.roots paths
    let all := joint ++ [roots]
    for (i,path) in paths do
      let some f := p.fns[i]? | bad "missing root"
      let some qs := HostQuestions.walk p f none | bad "missing questions"
      unless Split.CallsToLeaf.pending p joint i && !Split.CallsToLeaf.pending p all i &&
          matchesRow t i (qs.mergeSort Obligation.before) do bad "lost root questions"
      let justRoot := joint ++ [[i]]
      for j in path do
        if Split.CallsToLeaf.pending p joint j != Split.CallsToLeaf.pending p justRoot j then
          bad "root proof discharged a callee"
      chainGoals := chainGoals + qs.length
      if name == "gate" then retries p i path else chainControls p i path
    let alloc := selected.filter (Split.CallsToLeaf.pending p all)
    let task := (remaining p selected).filter (Split.CallsToLeaf.pending p all)
    unless alloc.isEmpty do bad "unexpected allocation duties"
    let plan : Split.Plan := ⟨parts,[group],paths⟩
    unless Split.Plan.accepts p plan task do bad "whole plan rejected"
    if Split.Plan.accepts p plan (10::task) then bad "wrong task list"
    let echo := name == "echo"
    if echo && !CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.entryShape p then
      bad "missing parent shape"
    unless raw == (if echo then [7,14] else []) &&
        task == (if echo then [10] else []) do bad "unexpected entry classification"
    for i in raw do controls p i
    for i in ids do
      if kept.contains i then
        unless selected.contains i && Split.openAt p [] i &&
            !Split.openAt p parts i do bad "lost ordinary row"
      else if Split.valid p ((i::kept)::parts) then bad "accepted unsupported addition"
    unless kept.length + raw.length + matched.length + callers.length + extra.length +
        roots.length + alloc.length + task.length == ids.length do
      bad "wrong partition"
    let count := (t.functions.filterMap (fun (i,qs) => if kept.contains i then some qs.length else none)).sum
    questions := questions + count
    ordinary := ordinary + kept.length
    selectedRest := selectedRest + alloc.length
    IO.println s!"{name} ordinary {kept} ({count} goals), shared {raw}, local host {matched}, callers {callers}, pairs {extra}, roots {roots}, allocation {alloc}, mixed {task}"
    (← IO.getStdout).flush
  unless ordinary == 10 && questions == 131 && localGoals == 31 &&
      callGoals == 8 && pairGoals == 23 && chainGoals == 116 && selectedRest == 0 do
    bad "changed reduction"
