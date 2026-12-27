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

def main (args : List String) : IO Unit := do
  let gate::files::extra := args | failCase "expected gate.json files.json [echo.json]"
  let p ← program gate
  let draw ← positive p 5 2
  let some g := p.fns[9]? | failCase "random"
  let [status,frame] := g.ensures | failCase "missing frame"
  changed p draw 9 [{g with effects := []},{g with intrinsic := none},{g with params := []},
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
  IO.println "5 questions, 15 changed declarations and 2 missing caller effects refused"
  match extra with
  | [] => pure ()
  | [echo] =>
    let e ← program echo
    borrowed e 8 3
    borrowed e 9 4
  | _ => failCase "expected at most one Echo input"
