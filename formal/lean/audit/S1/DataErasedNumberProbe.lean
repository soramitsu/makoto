import DataErasedReserved
import ErasedPrinter

/-! Check local arithmetic and Boolean definitions against compiled
    proof obligations. No binding may occupy an executable slot. -/
open Makoto.S1 Schema Raw Full Goal Erased.Interleaved
set_option autoImplicit false
set_option maxRecDepth 8192

private def failed {α : Type} (s : String) : IO α := throw (IO.userError s)

private def observed (s : Calls.State) :=
  (s.live.fid,s.live.store.locals,s.live.store.retired,s.saved.map (·.fid),s.room)

private def run (p : Schema.Program) (x : Int) : IO Unit := do
  let inputs := [number x .U32]
  let q := Table.table p
  let steps := 8
  let b : Budget := ⟨steps,1⟩
  let .success a := Calls.enter p 5 inputs b steps | failed "original"
  let .success r := Calls.enter q 5 inputs b steps | failed "projected"
  unless a.value == number x .U32 && r.value == a.value && a.state.ticks == steps &&
      r.state.ticks == steps && a.history.length == steps &&
      a.history.map observed == r.history.map observed &&
      a.history.all (fun t => t.live.store.locals.drop 1 == List.replicate 5 empty) do
    failed "ghost slots"
  for (budget,fuel) in [(⟨steps-1,1⟩,steps),(b,steps-1),(⟨steps,0⟩,steps)] do
    let .rejected .limit i j := Calls.enter p 5 inputs budget fuel | failed "limit"
    let .rejected .limit u v := Calls.enter q 5 inputs budget fuel | failed "projected limit"
    unless i == u && j == v do failed "projection limit"

private def reject (p : Schema.Program) (f : Func) : IO Unit := do
  let some [a,b,c,d,e,h,i,r] := f.body | failed "bindings"
  let .Ghost (.Let dst src) := a.kind | failed "machine copy"
  let .Ghost (.Let flagSlot predTerm) := b.kind | failed "predicate"
  let .Ghost (.Let slot rhs) := c.kind | failed "arithmetic"
  let .Binary _ lhs rhs' := rhs.kind | failed "sum"
  let .Ghost (.AssertBy prop [inner,y]) := e.kind | failed "scope"
  let .Let localSlot value := inner.kind | failed "local"
  let .Assert _ _ := y.kind | failed "local assertion"
  let some current := f.locals[slot]? | failed "declaration"
  let edit := fun (x : Stmt) j v => {x with kind := .Ghost (.Let j v)}
  let innerAt := fun j v =>
    {e with kind := .Ghost (.AssertBy prop [{inner with kind := .Let j v},y])}
  let escaped := {h with kind := .Ghost y.kind}
  let mutated := fun (atIndex : Nat) (x : Stmt) =>
    {f with body := some ([a,b,c,d,e,h,i,r].set atIndex x)}
  let declare := fun declaration => {f with locals := f.locals.set slot declaration}
  for bad in [mutated 0 (edit a 0 src),mutated 0 (edit a dst {src with ty := .Int .U64}),
      mutated 0 (edit a dst {src with kind := .Local dst}),mutated 1 (edit b flagSlot rhs),
      mutated 2 (edit c slot predTerm),mutated 2 (edit c slot {rhs with kind := .Bool true}),
      mutated 2 (edit c slot {rhs with kind := .Binary .Div lhs {rhs' with kind := .Local slot}}),
      mutated 3 (edit d slot rhs),mutated 4 (innerAt slot value),
      mutated 4 (innerAt localSlot {value with kind := .Local localSlot}),mutated 5 escaped,
      declare {current with ghost := false},declare {current with isMutable := true}] do
    let changed := {p with fns := p.fns.set 5 bad}
    if (Erased.goals changed bad 64).isSome then failed "accepted malformed binding"
  let some input := f.locals[0]? | failed "parameter"
  let pretended := Erased.Binding.reserve current
  let badParam := {f with locals := f.locals.set 0 {input with ghost := true}}
  for bad in [badParam,declare pretended,declare {current with isMutable := true}] do
    if Table.Reserved.slotsOK bad then failed "accepted malformed layout"

def main (args : List String) : IO Unit := do
  let [path] := args | failed "expected Core"
  let bs := (← IO.FS.readBinFile path).data.toList
  let some (p,rows) := Table.Reserved.assemble bs id 64
    | failed "binding package"
  let some f := p.fns[5]? | failed "function"
  if (Goal.goals p f).isSome then failed "ordinary generator changed"
  let some (_,gs) := rows[5]? | failed "entry"
  unless gs.length == 6 do failed "binding goals"
  IO.println "function 5"
  for row in erasedRows p f gs do IO.println row
  let some body := f.body | failed "body"
  let q := Erased.Binding.runtime p
  let some converted := q.fns[5]? | failed "projected function"
  unless body.length == 8 && converted.locals.length == f.locals.length do failed "layout"
  unless (Calls.prepare p f [number 0 .U32]).isNone do failed "raw slot admission changed"
  for x in [0,1,42,2147483647,4294967295] do run q x
  reject p f
  IO.println "6 binding goals, 5 matched returns, 15 matched limits and 16 rejected edits"
