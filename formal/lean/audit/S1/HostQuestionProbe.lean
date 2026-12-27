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

def main (args : List String) : IO Unit := do
  let [gate,files] := args | failCase "expected gate.json and files.json"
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
