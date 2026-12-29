import HostFilesExpected
import HostReadyInputs

/-! Exercise the comparison on every byte. Check both the claim reader
    and the ordinary single-row proof against independent changes. -/
open Makoto.S1 Schema Raw Full HostLive HostLive.Samples StaticFlow
set_option autoImplicit false
set_option maxRecDepth 8192

private def obs : Machine.Obs := fun _ _ => []
private def replies : Machine.Tape obs := fun _ a => Host.fallback obs a.call a.initial

private def runByte (p : Schema.Program) (f : Func) (z : Int) : IO Unit := do
  let some s := Calls.prepare p f [number z .U8] | failCase s!"byte input {z}"
  let some c := Raw.beginAt machine p 5 | failCase "entry"
  let run := fun (steps fuel : Nat) =>
    let b : Budget := ⟨steps,1⟩
    drive machine (Machine.engine obs) p f b fuel c
      ⟨Calls.boot f 5 s b,Effects.World.finite [],replies⟩
  let .success out := run 2 2 | failCase s!"exact budget at {z}"
  unless out.value == bit (z == 37) && out.state.ticks == 2 && out.history.length == 2 &&
      out.memory.world.history.isEmpty && Calls.finish p out.memory.calls out.value do
    failCase s!"comparison at {z}"
  let .rejected .limit _ _ := run 1 2 | failCase "short steps"
  let .rejected .limit _ _ := run 2 1 | failCase "short fuel"

private def controls (p : Schema.Program) (f : Func) : IO Unit := do
  let alter := fun g => {p with fns := p.fns.set 5 g}
  let some d := f.locals[0]? | failCase "parameter"
  let [c] := f.ensures | failCase "postcondition"
  let .Binary .Eq r cmp := c.prop.kind | failCase "result equality"
  let .Binary .Eq lhs rhs := cmp.kind | failCase "comparison"
  let change := fun prop => {f with ensures := [{c with prop}]}
  let test := fun kind => change {c.prop with kind := .Binary .Eq r {cmp with kind}}
  let edits := [
    {f with ret := .Unit},
    {f with locals := f.locals.set 0 {d with ty := .Int .U16}},
    {f with requires := [c]},
    {f with ensures := []},
    change {c.prop with kind := .Binary .Ne r cmp},
    test (.Binary .Ne lhs rhs),
    test (.Binary .Eq lhs {rhs with kind := .Int "38"}),
    test (.Binary .Eq {lhs with kind := .Local 1} rhs)]
  for (g,i) in edits.zipIdx do
    if FilesRows.Expected.check (alter g) then failCase s!"changed signature or post {i}"
  let some (x::rest) := f.body | failCase "comparison body"
  let wrong := {x with kind := .Let 1 (.Binary .Eq (.Copy 0) (.Const (.Int "38" .U8)))}
  let changed := alter {f with body := some (wrong::rest)}
  unless FilesRows.Expected.check changed && !FilesRows.verify changed do
    failCase "changed executable comparison"
  for args in [[],[bit false],[number 0 .U16],[number (-1) .U8],[number 256 .U8],
      [number 37 .U8,number 37 .U8]] do
    if (Calls.prepare p f args).isSome then failCase "malformed arguments"

def main (paths : List String) : IO Unit := do
  let [path] := paths | failCase "expected Files"
  let p ← program path
  let some f := p.fns[5]? | failCase "byte predicate"
  unless FilesRows.verify p && FilesRows.Expected.check p do failCase "predicate certificate"
  controls p f
  for z in [:256] do runByte p f z
  IO.println "Files expected 256 byte returns, 512 short budgets, 9 declaration or body edits, 6 argument controls"
