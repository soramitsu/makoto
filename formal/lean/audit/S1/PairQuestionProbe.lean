import PairQuestionFacts
import DataBytes

/-! The counter comparison must keep site tags, entry assumptions and
    both field checks. Mutations here are changes to decoded Core. -/
open Makoto.S1 Schema Raw Full
set_option autoImplicit false
set_option maxRecDepth 8192

private def issue {α : Type} (s : String) : IO α := throw (IO.userError s)

private def check (p : Program) (i : Nat) (expected : List Nat) : IO Func := do
  let some f := p.fns[i]? | issue "missing function"
  let some rows := PairQuestions.goals p f | issue "not recognized"
  let ids := rows.map fun r => (r.goal.site.getD 10000) * 2 + (if r.refined then 1 else 0)
  unless ids == expected do issue "different order or class"
  return f

private def reject (p : Program) (f : Func) (changes : List (List Stmt)) : IO Unit := do
  for changed in changes do
    if (PairQuestions.goals p {f with body := some changed}).isSome then issue "unexpected derivation"

def main (args : List String) : IO Unit := do
  let [path] := args | issue "expected echo.json"
  let bytes := (← IO.FS.readBinFile path).data.toList
  let some tree := jsonAt (bytes.length+1) bytes | issue "Core JSON"
  unless Windows.CoreBytes.encode (bytes.length+1) tree == some (packQuick bytes) do
    issue "noncanonical Core"
  let some p := Makoto.S1.Schema.decode tree | issue "Core"
  let callback ← check p 13 [1,3]
  let ctor ← check p 15 [3,5,4]
  let update ← check p 16 [2,10,18,26,43,45,47,46,46,46]
  let test ← check p 18 [5,6,9,10,13,14,17,18]
  let some code := update.body | issue "counter body"
  let some a := code[13]? | issue "field write"
  let change := fun j => code.set 13 {a with kind := .Assign ⟨0,[.Field j]⟩ (.Copy 8)}
  reject p update [code.eraseIdx 13,code.eraseIdx 14,change 2,code.dropLast]
  let some tests := test.body | issue "test body"
  reject p test [tests.eraseIdx 0,tests.eraseIdx 1,tests.eraseIdx 2,tests.eraseIdx 3,tests.dropLast]
  let some body := callback.body | issue "closure"
  reject p callback [body.dropLast,body.reverse]
  let some start := ctor.body | issue "constructor"
  reject p ctor [start.eraseIdx 1,start.reverse]
  let incomplete := {update with ensures := update.ensures.dropLast}
  let altered := {p with fns := p.fns.set 16 incomplete}
  for f in [callback,incomplete,test] do
    if (PairQuestions.goals altered f).isSome then issue "accepted incomplete contract"
  IO.println "4 ordered lists, 23 questions, 13 changed bodies and 3 uses of an incomplete contract refused"
