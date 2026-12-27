import HostQuestions
import ThreadQuestionFacts
import DataBytes

/-! Probe all three task callers. A closure with an empty list is
    counted only after validating its transfers and callee. -/
open Makoto.S1 Schema Raw Full
set_option autoImplicit false
set_option maxRecDepth 8192

private def issue {α : Type} (s : String) : IO α := throw (IO.userError s)

private def caller (p : Schema.Program) (i count : Nat) : IO Func := do
  let some f := p.fns[i]? | issue "caller"
  unless (HostQuestions.walk p f none).isNone do issue "unexpected non-task derivation"
  let some rows := HostQuestions.goals p f | issue "no derivation"
  unless rows.length == count do issue "omitted questions"
  unless (rows.filter ThreadQuestions.lockDemand).map (·.site) ==
      (if i == 7 then [some 47] else []) do issue "lock labels"
  if (HostQuestions.goals p {f with effects := f.effects.erase .Thread}).isSome then
    issue "no Thread effect"
  return f

private def changed (p : Schema.Program) (f : Func) (i : Nat) (what : String) : IO Unit := do
  let some g := p.fns[i]? | issue "declaration"
  let edit := {g with params := []}
  if (HostQuestions.goals {p with fns := p.fns.set i edit} f).isSome then
    issue s!"missing {what} parameters"

def main (args : List String) : IO Unit := do
  let [path] := args | issue "expected echo.json"
  let bytes := (← IO.FS.readBinFile path).data.toList
  let some tree := jsonAt (bytes.length+1) bytes | issue "Core JSON"
  unless Windows.CoreBytes.encode (bytes.length+1) tree == some (packQuick bytes) do
    issue "noncanonical Core"
  let some p := Schema.decode tree | issue "Core"
  let worker ← caller p 7 20
  let service ← caller p 10 1
  let closure ← caller p 14 0
  changed p worker 13 "lock"
  changed p worker 21 "atomic update"
  changed p service 14 "spawn"
  changed p service 33 "allocation"
  changed p service 36 "detach"
  changed p closure 7 "worker"
  let some [invoke,ret] := closure.body | issue "closure body"
  let .Call none callee [.Value x,.Value (.Move a),.Value (.Move b),.Value y] [] := invoke.kind |
    issue "closure call"
  let change := fun s t => {invoke with kind := .Call none callee [.Value x,.Value s,.Value t,.Value y] []}
  for body in [[change (.Copy a) (.Move b),ret],[change (.Move a) (.Move a),ret],
      [change (.Move b) (.Move a),ret],[invoke]] do
    if (HostQuestions.goals p {closure with body := some body}).isSome then issue "invalid transfer"
  IO.println "3 task bodies, 21 questions, 3 missing effects, 6 declaration edits and 4 transfer edits refused"
