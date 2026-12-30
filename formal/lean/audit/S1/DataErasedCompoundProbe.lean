import DataErasedCompoundCases

open Makoto.S1 Schema Raw Full Goal Erased Erased.Interleaved
open Table.Compound Table.Compound.Cases
open Quantified.Cases (span)
set_option autoImplicit false
set_option maxRecDepth 8192

private def failed {α : Type} (why : String) : IO α := throw (IO.userError why)

private def bytes (p : Schema.Program) : IO (List UInt8) := do
  let some (n,w) := Windows.CoreBytes.encode 512 (Schema.encode p) | failed "Core encoding"
  return (List.range n).map fun j => (w >>> (8*j)).toUInt8

private def observed (s : Calls.State) :=
  (s.live.fid,s.live.store.locals,s.live.store.retired,s.saved.map (·.fid),s.room)

private def run (p : Schema.Program) (start jump : Bool) : IO Unit := do
  let q := Table.table p
  let args := [bit start]
  let steps := if start then (if jump then 11 else 10) else 6
  let .success out := Calls.enter p 6 args ⟨steps,2⟩ 32 | failed "original call"
  let fuel := out.history.length
  let .success a := Calls.enter p 6 args ⟨steps,2⟩ fuel | failed "caller"
  let .success b := Calls.enter q 6 args ⟨steps,2⟩ fuel | failed "projection"
  unless a.value == bit true && a.value == b.value && a.state.ticks == steps &&
    b.state.ticks == steps && a.history.map observed == b.history.map observed do
      failed "runtime observations"
  for (budget,n) in [(⟨steps-1,2⟩,fuel),(⟨steps,1⟩,fuel),(⟨steps,2⟩,fuel-1)] do
    let .rejected .limit i j := Calls.enter p 6 args budget n | failed "resource limit"
    let .rejected .limit k l := Calls.enter q 6 args budget n | failed "projection limit"
    unless i == k && j == l do failed "changed limit"

private def good (v : Spec) (jump : Bool) : IO Unit := do
  let code := body v ++ if jump then [stmt 6 (.Continue 0)] else []
  let bs ← bytes (pkg (Table.Compound.Cases.loop code))
  let some (p,rows) := verifyAuto bs id id 64 8 | failed "automatic expression substitution"
  unless (← bytes p) == bs do failed "changed original"
  let some decls := LemmaQuestions.goals p 0 | failed "declaration"
  let some (5,gs) := rows[5]? | failed "generated function"
  let some (6,caller) := rows[6]? | failed "caller"
  let laws := gs.filter (·.cls == .lemmaLaw)
  let back := gs.filter (·.cls == .termination)
  let pres := gs.filter (·.cls == .precondition)
  unless decls.length == 3 && gs.length == 6 && caller.length == 1 && laws.length == 2 &&
    pres.length == 1 && back.length == 1 && back.all falling do failed "wrong goals"
  if Table.Transfer.discharged p (fun _ _ _ => Table.Transfer.Actual.slot) rows then
    failed "old identity map"
  if discharged p 0 (infer p rows) rows then failed "unfunded carrier check"
  if (verifyAuto bs (fun _ => 0) id 64 8).isSome then failed "invalid call graph"
  if (verifyFiles bs id id 64 8 ⟨[],[],[]⟩ (infer p rows)).isSome then failed "missing receipts"
  run p false jump
  run p true jump

private def bad (name : String) (p : Schema.Program) : IO Unit := do
  let bs ← bytes p
  if (verifyAuto bs id id 64 8).isSome then failed s!"accepted {name}"

private def maps : IO Unit := do
  let bs ← bytes examplePkg
  let some (p,rows) := Table.Compound.verify bs id id 64 8 hint | failed "explicit map"
  let some a := actual selected | failed "Boolean"
  let some b := actual (wrapped selected) | failed "option"
  let some v := actual .yes | failed "constant"
  let some w := actual (wrapped .no) | failed "wrong option"
  for candidate in [hintFor 0 a b,hintFor 99 a b,hintFor 2 b a,hintFor 2 v b,
      hintFor 2 a w,fun _ _ _ => Actual.slot] do
    if discharged p 8 candidate rows then failed "wrong map"
  let some (5,gs) := rows[5]? | failed "function"
  let some g := gs.find? (·.cls == .lemmaLaw) | failed "law"
  let only := gs.filter (·.cls != .precondition)
  if useAt p 8 hint 5 only {g with hyps := []} then failed "unjustified call"
  if useAt p 8 hint 5 gs {g with claim := .prop false} then failed "changed goal"
  if (verifyAuto (bs ++ [32]) id id 64 8).isSome then failed "noncanonical Core"

def main : IO Unit := do
  let negated : Spec := ⟨.Not (atLocal 0),.Bool,span⟩
  let combined := either (atLocal 0) negated
  let inner : Spec := ⟨.If (atLocal 1) negated combined,.Bool,span⟩
  for v in [decision,negated,combined,inner] do
    good v false
    good v true
  maps
  let base := body decision
  bad "stalled" (pkg (Table.Compound.Cases.loop (base.set 2 (update true))))
  bad "constant rank" (pkg (Table.Compound.Cases.loop base [Table.Compound.Cases.rank "1" "1"]))
  bad "reversed rank" (pkg (Table.Compound.Cases.loop base [Table.Compound.Cases.rank "0" "1"]))
  bad "missing rank" (pkg (Table.Compound.Cases.loop base []))
  bad "negative rank" (pkg (Table.Compound.Cases.loop base [Table.Compound.Cases.rank "-1" "-2"]))
  bad "missing lemma body" (pkg (Table.Compound.Cases.loop base) {law with body := none})
  bad "false lemma" (pkg (Table.Compound.Cases.loop base) {law with ensures := [clause (literal false)]})
  bad "false local proof" (pkg (Table.Compound.Cases.loop base)
    {law with body := some [⟨.Assert (literal false) .Auto,0,Quantified.Cases.span⟩]})
  bad "missing actual" (pkg (Table.Compound.Cases.loop (base.set 0
    (stmt 2 (.Ghost (.LemmaCall 0 [atLocal 1,decision]))))))
  bad "false precondition" (pkg (Table.Compound.Cases.loop (base.set 0
    (stmt 2 (.Ghost (.LemmaCall 0 [literal false,decision,note decision]))))))
  bad "wrong carrier" (pkg (Table.Compound.Cases.loop (base.set 0
    (stmt 2 (.Ghost (.LemmaCall 0 [atLocal 1,decision,decision]))))))
  bad "unbound name" (pkg (Table.Compound.Cases.loop (body ⟨.Bound 99,.Bool,Quantified.Cases.span⟩)))
  bad "bad loop depth" (pkg (Table.Compound.Cases.loop (base ++ [stmt 6 (.Continue 1)])))
  IO.println "8 packages, 24 declaration and 56 function goals, 16 call laws, 8 strict decreases"
  IO.println "16 matching returns and 48 limits, 13 source refusals, 6 rejected maps and 2 changed rows"
