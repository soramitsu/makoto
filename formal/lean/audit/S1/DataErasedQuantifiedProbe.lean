import DataErasedQuantifiedCases

open Makoto.S1 Schema Raw Full Goal Erased Erased.Interleaved Erased.Quantified
open Erased.Quantified.Cases
set_option autoImplicit false
set_option maxRecDepth 8192

private def failed {α : Type} (why : String) : IO α := throw (IO.userError why)

private def bytes (p : Schema.Program) : IO (List UInt8) := do
  let some (n,w) := Windows.CoreBytes.encode 512 (Schema.encode p) | failed "Core encoding"
  return (List.range n).map fun j => (w >>> (8*j)).toUInt8

private structure Compared where
  site : Option Nat
  cls : Class
  bindings : List Var
  hypotheses : List Term
  claim : Term
  deriving DecidableEq

private def observations (rows : Table.Rows) : List (Nat × List Compared) :=
  rows.map fun (i,gs) => (i,gs.map fun (g : Obligation) => ⟨g.site,g.cls,g.binders,g.hyps,g.claim⟩)

private def observed (s : Calls.State) :=
  (s.live.fid,s.live.store.locals,s.live.store.retired,s.saved.map (·.fid),s.room)

private def run (p : Schema.Program) (n : Int) : IO Unit := do
  let q := Table.table p
  let xs := [number n .U32]
  let .success a := Calls.enter p 6 xs ⟨4,2⟩ 4 | failed "caller"
  let .success b := Calls.enter q 6 xs ⟨4,2⟩ 4 | failed "projected caller"
  unless a.value == bit true && b.value == a.value && a.state.ticks == 4 && b.state.ticks == 4 &&
      a.history.length == 4 && a.history.map observed == b.history.map observed do
    failed "changed runtime observations"
  for (budget,fuel) in [(⟨3,2⟩,4),(⟨4,1⟩,4),(⟨4,2⟩,3)] do
    let .rejected .limit i j := Calls.enter p 6 xs budget fuel | failed "caller limit"
    let .rejected .limit k l := Calls.enter q 6 xs budget fuel | failed "projected limit"
    unless i == k && j == l do failed "changed resource limit"

private def valid (k : GhostKind) (reference : Table.Rows) : IO Unit := do
  let bs ← bytes (program k)
  if (Table.inspect (Calls.sureWith true) (program k) id 64).isSome then
    failed "baseline unexpectedly generated nested match"
  let some (p,rows) := Quantified.verify bs id id 64 | failed "quantified match"
  unless (← bytes p) == bs do failed "changed returned program"
  unless decide (observations rows = observations reference) do failed "changed question"
  if (Quantified.verify bs (fun _ => 0) id 64).isSome then failed "cyclic call levels"
  for x in [0,2,3,4,4294967295] do run p x

private def invalid (p : Schema.Program) (site : Nat) (kind : Class) : IO Unit := do
  let bs ← bytes p
  let some (_,rows) := Quantified.inspectAt bs id id 64 | failed s!"missing obligation at {site}"
  let some (_,row) := rows[5]? | failed "callee row"
  unless row.any (fun g => decide (g.site = some site ∧ g.cls = kind) && !Universal.admits g) do
    failed s!"no failing question at {site}"
  if (Quantified.verify bs id id 64).isSome then failed s!"accepted false claim at {site}"

private def malformedInput (k : GhostKind) : IO Unit := do
  let bs ← bytes (program k)
  if (Quantified.inspectAt bs id id 64).isSome then failed "accepted malformed match"

private def baseline (k : GhostKind) (n : Nat) : IO Table.Rows := do
  let bs ← bytes (program k)
  let some (_,rows) := Table.verifyAll bs id 64 | failed "baseline proof"
  unless rows.map (fun item => item.2.length) == [0,0,0,0,0,n,1] do failed "missing question"
  return rows

private def nested (k : GhostKind) : GhostKind :=
  let j : Spec := ⟨.Bound 1,.MathInt,span⟩
  let outer : Binder := {range with id := 1, name := "j"}
  let inner : Binder := {range with range := some (integer "0",j)}
  let goal : Spec := ⟨.Binary .Lt j upper,.Bool,span⟩
  let sub := GhostKind.AssertForall [inner] none conclusion [⟨k,1,span⟩]
  .AssertForall [outer] none goal [⟨sub,5,span⟩]

def main : IO Unit := do
  let direct := GhostKind.If test positive negative
  let one ← baseline (.AssertForall [range] none conclusion [⟨direct,1,span⟩]) 4
  let two ← baseline (nested direct) 5
  for reverse in [false,true] do
    for wildcard in [false,true] do
      let arms := cases reverse wildcard
      valid (proof arms) one
      valid (nested (.Match test arms)) two
      invalid (program (proof (choices reverse wildcard [claim 2 opposite] negative))) 2 .assertion
      invalid (program (proof (choices reverse wildcard positive [claim 3 test]))) 3 .assertion
      invalid (program (proof arms test test)) 0 .assertion
      invalid (program (proof arms) false) 4 .postcondition
  let arms := cases false false
  let div : Spec := ⟨.Binary .Div bound (integer "0"),.MathInt,span⟩
  let bad : Spec := ⟨.Binary .Lt div (integer "3"),.Bool,span⟩
  invalid (program (proof arms bad)) 1 .specWf
  let yes : GhostArm := ⟨.Bool true,positive⟩
  let no : GhostArm := ⟨.Bool false,negative⟩
  let other : GhostArm := ⟨.Wildcard,negative⟩
  for broken in [[],[yes],[yes,yes],[no,no],[other,yes],[yes,no,other],[⟨.Int "1",positive⟩,other],
      [⟨.Bool true,[⟨.Assume test,2,span⟩]⟩,no]] do
    malformedInput (proof broken)
  malformedInput (proof arms bound)
  let bs ← bytes (program (proof arms))
  if (Quantified.verify (bs ++ [32]) id id 64).isSome then failed "noncanonical bytes"
  IO.println "8 serialized packages, 44 matching goals, 40 matching returns, 120 matching limits"
  IO.println "17 failed claims, 9 malformed proofs, 8 invalid call levels, 1 changed encoding"
