import LoanMachineSuspend

/-! Executable stress test. These are separate VM runs in addition to
the kernel theorems. -/
open Makoto.S1
open Loans.Nested
open Loans.Nested.Borrow
open Loans.Nested.Borrow.Joint
open CoreVC.Native.Example.CheckedMixed

private def bytes : Value → Option (List Int)
  | .record 0 [.array xs,.scalar (.num .u8 flag)] => do
    let cells ← xs.mapM fun
      | .scalar (.num .u8 v) => some v
      | _ => none
    return cells ++ [flag]
  | _ => none

private def display : Option Value → Option (List Int)
  | some (.array [.record 1 [a,b],.record 1 [c,d]]) => do
    return (← bytes a) ++ (← bytes b) ++ (← bytes c) ++ (← bytes d)
  | _ => none

private def reversed : Choice := ⟨fun _ _ ls => ls.reverse,List.reverse⟩
private def first : Fixture.Row := ⟨11,12,13,14,15,16,17⟩
private def second : Fixture.Row := ⟨21,22,23,24,25,26,27⟩
private def third : Fixture.Row := ⟨31,32,33,34,35,36,37⟩
private def fourth : Fixture.Row := ⟨41,42,43,44,45,46,47⟩
private def expectedRows : List Int :=
  [11,12,13,14,15,16,17,21,22,23,24,25,26,27,27,32,8,34,35,36,9,27,8,43,44,45,46,9]

private def trial (order : Nat → Choice) : IO Unit := do
  let start := Dispatch.input first second third fourth
  let mut c := initial Dispatch.caller start
  let mut pushes := 0
  let mut pops := 0
  let mut steps := 0
  let mut peak := 0
  for _ in [:5000] do
    if c.scalar.stack.isEmpty then break
    let some (label,d) := step prog (Sequence.Demo.atIndex 1) Dispatch.route (order steps) c |
      throw (IO.userError "nonterminal failure")
    match label with
    | .silent => pure ()
    | .push _ _ =>
      pushes := pushes + 1
      peak := max peak d.memory.saved.length
    | .pop _ =>
      pops := pops + 1
      unless display (d.memory.current.frame 0) == some expectedRows do
        throw (IO.userError "incorrect mutable array or shared element")
    steps := steps + 1
    c := d
  let t := c.scalar.frame
  unless c.scalar.stack.isEmpty && c.memory.saved.isEmpty && c.memory.current.id == 8 &&
      [t 0,t 1,t 2,t 3] == [some 9,some 9,some 255,some 255] && pushes == 266 &&
      pops == 266 && peak == 2 && steps == 4785 do throw (IO.userError "wrong completion")
  IO.println s!"{steps} scalar transitions, {pops} dispatches, peak suspended frames {peak}."

private def controls : IO Unit := do
  let mem := Dispatch.wrap first second third fourth
  let d := Sequence.Demo.atIndex 1
  let go := act d Dispatch.route plain
  let reply : CoreVC.Native.Machine.Label := .pop ⟨6,[9],Bridge.initial [],8⟩
  let some staged := go mem (.push 6 [9]) | throw (IO.userError "push")
  let q := Dispatch.route 8 6 [9]
  let shared := {Dispatch.borrower with formals := [Example.param 0 false]}
  let failed := [
    (go mem reply).isNone,
    (go staged (.pop ⟨5,[9],Bridge.initial [],8⟩)).isNone,
    (go staged (.pop ⟨6,[8],Bridge.initial [],8⟩)).isNone,
    (go {staged with current := ⟨7,staged.current.frame⟩} reply).isNone,
    (act (Sequence.Demo.atIndex 6) Dispatch.route plain staged reply).isNone,
    !accepts d shared Dispatch.borrower q mem.current.frame,
    !accepts d Dispatch.borrower Dispatch.borrower {q with loans := q.loans ++ q.loans}
      mem.current.frame,
    !accepts d Dispatch.borrower Dispatch.borrower q (fun _ => none),
    (Combined.call Sequence.plain (Combined.actual (fun _ => none) 0
      (Combined.rows first second third fourth))).isNone,
    (Combined.call Sequence.plain (Combined.actual (fun _ => none) 256
      (Combined.rows first second third fourth))).isNone]
  unless failed.all id do throw (IO.userError s!"missed controls {failed}")
  IO.println s!"{failed.length} altered controls refused."

private def combined (p : Schema.Program) (n : Nat) : IO Unit := do
  let mem := Dispatch.input first second third fourth
  let mut c := initial (Dispatch.procedureStart n) mem
  let mut physical := Combined.bindArray (fun _ => none) (Combined.rows first second third fourth)
  let mut count := 0
  for i in [:5000] do
    if c.scalar.stack.isEmpty then break
    let o := if i % 2 == 0 then plain else reversed
    let some (l,b) := step prog (Sequence.Demo.atIndex 1) Dispatch.route o c |
      throw (IO.userError "stuck during private count")
    if let .pop e := l then
      let [arg] := e.args | throw (IO.userError "bad arguments")
      let some current := physical 1 | throw (IO.userError "empty parameter")
      let saved := Combined.retained physical arg current
      if count > 0 then
        let some (.scalar (.num .u8 previous)) := saved 5 | throw (IO.userError "lost copied slot")
        unless previous == arg && (Mixed.prepare saved Combined.loopCall).isNone do
          throw (IO.userError "wrong destination retention")
        if n == 2 && count == 1 then
          unless previous == 1 do throw (IO.userError "second call must retain one")
      let some t := Combined.suspendedStep p o.inner saved | throw (IO.userError "merged step")
      let some (.scalar (.num .u8 z)) := t 5 | throw (IO.userError "missing destination")
      unless e.target == 6 && arg == n - (count : Int) && z == e.value && z == arg - 1 &&
          display (t 1) == display (b.memory.current.frame 0) && display (t 1) == some expectedRows do
        throw (IO.userError "step disagreement")
      physical := Combined.copyResult t
      count := count + 1
    c := b
  let some result := Combined.suspendedExit p reversed.inner physical | throw (IO.userError "merged exit")
  unless c.scalar.stack.isEmpty && c.memory.saved.isEmpty && count == n &&
      c.scalar.frame 2 == some (n : Int) && display (result 1) == some expectedRows do
    throw (IO.userError "merged exit disagreement")
  IO.println s!"Private count({n}) reached {count} physical steps and one final dispatch."

def main (args : List String) : IO Unit := do
  let [raw] := args | throw (IO.userError "expected merged Core")
  let some tree := CoreVC.Native.Verify.parse 256 (← IO.FS.readBinFile raw).data.toList |
    throw (IO.userError "Core parse")
  let some p := Schema.decode tree | throw (IO.userError "Core decode")
  trial (fun _ => plain)
  trial (fun _ => reversed)
  trial (fun n => if n % 2 == 0 then reversed else plain)
  for n in [1:256] do
    let s := Combined.retained (fun _ => none) n (Combined.rows first second third fourth)
    let some t := Combined.suspendedStep p reversed.inner s | throw (IO.userError "combined loop step")
    unless display (t 1) == some expectedRows do throw (IO.userError "wrong array")
    let some (.scalar (.num .u8 z)) := t 5 | throw (IO.userError "missing byte")
    unless z == n - 1 do throw (IO.userError "wrong scalar")
  IO.println "255 positive bytes produced the exact array and predecessor."
  for n in [0,1,2,9,255] do combined p n
  controls
