import HostQuestionChecks
import DataBytes

/-! Mutation tests for the release inputs of the optional host
    comparison. The static package verdict is checked separately. -/
open Makoto.S1 Schema Raw Full
set_option autoImplicit false
set_option maxRecDepth 8192

private def failCase {α : Type} (s : String) : IO α := throw (IO.userError s)

private def program (path : String) : IO Schema.Program := do
  let bytes := (← IO.FS.readBinFile path).data.toList
  let some tree := Raw.jsonAt (bytes.length+1) bytes | failCase "Core JSON"
  unless Windows.CoreBytes.encode (bytes.length+1) tree == some (Raw.packQuick bytes) do
    failCase "noncanonical Core"
  let some p := Schema.decode tree | failCase "Core"
  return p

private def changed (p : Schema.Program) (caller : Func) (i : Nat) (edits : List Func) :
    IO Unit := do
  for g in edits do
    if (HostQuestions.goals {p with fns := p.fns.set i g} caller).isSome then
      failCase "changed declaration generated questions"

private def positive (p : Schema.Program) (i n : Nat) : IO Func := do
  let some f := p.fns[i]? | failCase "caller"
  if (Goal.goals p f).isSome then failCase "expected ordinary refusal"
  let some rows := HostQuestions.goals p f | failCase "missing host derivation"
  unless rows.length == n do failCase "incomplete questions"
  return f

private def borrowed (p : Schema.Program) (i expected : Nat) : IO Unit := do
  let f ← positive p i expected
  let some body := f.body | failCase "missing settings reader"
  let some (Schema.Stmt.mk (.RangeCheck q lo hi a b) site whereAt) := body[7]? | failCase "missing check"
  let some (Schema.Stmt.mk (.Call dst callee [.Shared (Schema.Place.mk l [.Range x y])] []) useSite sp) := body[8]? |
    failCase "missing range call"
  unless a == x && b == y && q.localId == l do failCase "unexpected range slots"
  let use := fun arg => body.set 8 ⟨.Call dst callee [arg] [],useSite,sp⟩
  let check := fun k => body.set 7 ⟨k,site,whereAt⟩
  let edit := fun (s : Schema.Stmt) => body.take 8 ++ s :: body.drop 8
  let edits := [use (.Shared ⟨l,[.Range y x]⟩), use (.Shared ⟨l,[.Range x x]⟩),
    use (.Shared ⟨l,[.Range x 6]⟩), use (.Mut ⟨l,[.Range x y]⟩),
    check (.RangeCheck q lo hi a a), check (.RangeCheck q lo (.Copy 2) a b),
    check (.RangeCheck ⟨2,[]⟩ lo hi a b), body.eraseIdx 7,
    edit ⟨.Assign ⟨b,[]⟩ hi,99,sp⟩, edit ⟨.Assign ⟨a,[]⟩ lo,99,sp⟩,
    edit ⟨.Assign q (.Copy l),99,sp⟩]
  for (code,j) in edits.zipIdx do
    if (HostQuestions.goals p {f with body := some code}).isSome then
      failCase s!"accepted altered reader {i}, edit {j}"
  IO.println s!"reader {i} matched {expected} questions and refused {edits.length} changed ranges"

private def fixed (p : Schema.Program) (i count j k : Nat) : IO Unit := do
  let f ← positive p i count
  let some g := p.fns[j]? | failCase "provider"
  let [range,frame,h4] := g.ensures | failCase "provider clauses"
  let some projection := p.specFns[k]? | failCase "projection"
  let .Binary .Implies test eq := h4.prop.kind | failCase "guard"
  let .Binary .Eq lhs rhs := eq.kind | failCase "determinism"
  let .Call idx args := rhs.kind | failCase "argument tuple"
  unless idx == k do failCase "different projection"
  let edit := fun a b c =>
    let body := {eq with kind := .Binary .Eq b c}
    let clause := {h4 with prop := {h4.prop with kind := .Binary .Implies a body}}
    {g with ensures := [range,frame,clause]}
  let some first := args.head? | failCase "empty input tuple"
  let alterations := [{g with ensures := [range,frame]}, {g with ensures := [frame,range,h4]},
    {g with ensures := [range,frame,h4,h4]}, {g with ensures := [range,range,h4]},
    {g with ensures := [frame,frame,h4]}, edit range.prop lhs rhs,
    edit test first rhs, edit test lhs {rhs with kind := .Call (idx+1) args},
    edit test lhs {rhs with kind := .Call idx (args ++ [first])},
    edit test lhs {rhs with kind := .Call idx (args.set 0 lhs)}]
  changed p f j alterations
  let edits := [{projection with isPublic := true},{projection with recursive := true},
    {projection with params := []},{projection with ret := .Int .U8},
    {projection with name := {projection.name with modName := "other"}},
    {projection with body := {projection.body with kind := .Local 1}}]
  for altered in edits do
    if (HostQuestions.goals {p with specFns := p.specFns.set k altered} f).isSome then
      failCase "accepted altered projection"
  IO.println s!"provider {j} refused {alterations.length} changed clauses and {edits.length} changed projections"

private def statuses (paths : List String) : IO Unit := do
  let mut total := 0
  let mut scalar := 0
  let names := ["gate","files","echo","crypto","tls"]
  unless paths.length == names.length do failCase "expected Gate, Files, Echo, Crypto and TLS"
  for path in paths, name in names do
    let p ← program path
    unless p.package == name do failCase "unexpected status input"
    for g in p.fns do
      let some (.Host op) := g.intrinsic | continue
      let some first := g.ensures.head? | failCase "no status"
      let ts := g.locals.zipIdx.map fun (d,i) => Goal.Term.var (.free i d.ty)
      let after := g.params.map fun x => if x.mode == .RefMut then
        some (Goal.Term.var (.free (ts.length+1) HostQuestions.byteSlice)) else ts[x.localId]?
      let out := Goal.Term.var (.free (ts.length+1) HostQuestions.byteSlice)
      let code := Goal.Term.var (.free ts.length g.ret)
      let some t := Goal.render p ⟨after,ts.map some,some code,[]⟩ true first.prop |
        failCase "cannot render status"
      unless HostQuestions.Status.expected op ts out code == some t do
        failCase s!"wrong status for {g.name.name}"
      if (HostDispatch.response op).2 == .absent then
        unless HostQuestions.scalarClause p op g ts code == some t do
          failCase s!"missing scalar clause for {g.name.name}"
        let edited := {first with prop := {first.prop with kind := .Bool false}}
        for clauses in [[],[edited],[first,first]] do
          if (HostQuestions.scalarClause p op {g with ensures := clauses} ts code).isSome then
            failCase "altered scalar clause"
        scalar := scalar + 1
      total := total + 1
  unless total == 36 && scalar == 22 do failCase "changed host declaration inventory"
  IO.println s!"{total} status clauses, {scalar} without a write window, {3*scalar} changes refused"

def main (args : List String) : IO Unit := do
  if let "--status" :: paths := args then
    return ← statuses paths
  let gate::files::extra := args | failCase "expected gate.json files.json [echo.json [crypto.json]]"
  let p ← program gate
  let draw ← positive p 5 2
  let some g := p.fns[9]? | failCase "random"
  let [status,frame] := g.ensures | failCase "missing frame"
  let changedStatus := fun b => {g with ensures := [{status with prop := {status.prop with kind := .Bool b}},frame]}
  changed p draw 9 [changedStatus true,changedStatus false,{g with effects := []},{g with intrinsic := none},{g with params := []},
    {g with requires := [status]},{g with ret := .Int .U64},{g with ensures := [status]},
    {g with ensures := [frame,status]},{g with ensures := [status,status]}]
  if (HostQuestions.goals p {draw with effects := []}).isSome then failCase "missing random effect"
  let q ← program files
  let entry ← positive q 7 3
  let some printer := q.fns[17]? | failCase "byte printer"
  let [d] := printer.locals | failCase "print input"
  changed q entry 17 [{printer with params := [⟨0,.RefMut⟩]},
    {printer with locals := [{d with ghost := true}]},
    {printer with locals := [{d with ty := .Slice (.Int .I8)}]},
    {printer with intrinsic := some .EprintBytes},{printer with effects := []},
    {printer with ret := .Int .I64},{printer with test := true}]
  if (HostQuestions.goals q {entry with effects := entry.effects.erase .Io}).isSome then
    failCase "missing console effect"
  IO.println "5 questions, 17 changed declarations and 2 missing caller effects refused"
  match extra with
  | [] => pure ()
  | echo::rest =>
    let e ← program echo
    borrowed e 8 3
    borrowed e 9 4
    match rest with
    | [] => pure ()
    | [crypto] =>
      let c ← program crypto
      fixed c 5 5 11 0
      fixed c 5 5 9 1
      fixed c 7 8 10 2
    | _ => failCase "expected at most one Crypto input"
