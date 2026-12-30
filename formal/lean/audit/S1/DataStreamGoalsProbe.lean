import DataStreamContracts

/-! Exercise canonical bytes through packet generation and the
    sufficient check. In particular preserve later postconditions and
    the obligations of a second body never called from the entry. -/
open Makoto.S1 Schema Raw Full Calls Series
open HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels
open Coverage.Transcript.ServiceRows Discharged Ukehi
open Series.Demo (bytes reader program location)
open Series.Source (bound alwaysSome outOfScope tag integer cmp withPost)
set_option autoImplicit false
set_option maxRecDepth 65536

private def failCheck {α : Type} (msg : String) : IO α :=
  throw (IO.userError ("Read obligations " ++ msg))

private def row (p : Schema.Program) (slots : List Nat) (chosen n : Nat)
    (expected : Bool) : IO Unit := do
  let bs := bytes p 1024
  let some (_,q,t) := Source.inspect bs | failCheck s!"failed to generate {slots.length} reads"
  unless q.fid == 1 && q.slots == slots && q.result == chosen do failCheck "plan mismatch"
  let questions := published t
  unless questions.length == n do failCheck s!"got {questions.length} of {n} claims"
  for c in questions do
    let .obligation g := c | failCheck "not an obligation"
    unless g.cls == .postcondition do failCheck "not a postcondition"
  unless (Source.check bs).isSome == expected do failCheck s!"unexpected result, expected {expected}"
  if slots.length > 256 then
    unless (Raw.decode bs).isNone do failCheck "legacy decoder unexpectedly accepted"

private def edits : IO Unit := do
  let slots := [2,0,4]
  let f := reader 5 slots 0
  let low := cmp .Gt tag (integer "-1")
  let high := cmp .Lt tag (integer "2")
  let split := cmp .Or alwaysSome (cmp .Ge (integer "1") tag)
  for good in [bound,low,high,split,cmp .Eq tag tag] do
    row (withPost f good) slots 0 1 true
  for bad in [alwaysSome,cmp .Eq tag (integer "0"),cmp .Gt tag (integer "0"),
      cmp .Lt tag (integer "1"),cmp .Ge tag (integer "1")] do
    row (withPost f bad) slots 0 1 false
  for (last,expect) in [(split,true),(alwaysSome,false)] do
    let cs := [bound,low,high,last].map fun e => Clause.mk e .Inline location
    row (program { f with ensures := cs }) slots 0 4 expect
    let extra := { reader 1 [0] 0 with
      name := ⟨"main","other"⟩
      ensures := [⟨last,.Inline,location⟩] }
    let p := withPost f bound
    row { p with fns := p.fns ++ [extra] } slots 0 2 expect
  let broken : List Spec := [outOfScope,⟨.Bound 7,.Bool,location⟩,
    ⟨.Call 77 [],.Bool,location⟩,⟨.SelfValue,.Bool,location⟩]
  for e in broken do
    let bs := bytes (withPost f e)
    unless (Series.verify bs).isSome && (Source.inspect bs).isNone &&
      (Source.check bs).isNone do failCheck "ill-scoped clause"
  let bs := bytes (withPost f bound)
  for bad in [[],bs.drop 1,bs.dropLast,bs ++ [0],bs.take (bs.length / 2)] do
    unless (Source.inspect bad).isNone && (Source.check bad).isNone do failCheck "malformed Core"

def main : IO Unit := do
  edits
  for n in [1,8,31,257] do
    let slots := (List.range n).reverse
    row (withPost (reader n slots (n/2)) bound) slots (n/2) 1 true
  IO.println "Reader obligations proved 11 generated tables through 257 reads. Refused 7 false tables, 4 malformed clauses and 5 byte edits."
