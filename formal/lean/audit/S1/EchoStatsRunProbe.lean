import EchoStatsRun
import HostReadyInputs

/-! Run the original mixed interpreter on boundary data. Independently
    vary the driver fuel and the number of charged instructions. -/
open Makoto.S1 Schema Raw Full HostLive HostLive.Samples StaticFlow
set_option autoImplicit false
set_option maxRecDepth 8192

private def obs : Machine.Obs := fun _ _ => []
private def tape : Machine.Tape obs := fun _ a => Host.fallback obs a.call a.initial

private def invoke (p : Schema.Program) (i : Nat) (args : List Full.Value)
    (v : Full.Value) (root : Option Full.Value) (steps fuel site : Nat) : IO Unit := do
  let some f := p.fns[i]? | failCase "declaration"
  let some s := Calls.prepare p f args | failCase "inputs"
  let some c := Raw.beginAt machine p i | failCase "entry"
  let run := fun (ticks n : Nat) =>
    let b : Budget := ⟨ticks,1⟩
    drive machine (Machine.engine obs) p f b n c
      ⟨Calls.boot f i s b (fun _ => some 11), Effects.World.finite [some 13],tape⟩
  let .success out := run steps fuel | failCase s!"entry {i}"
  let m := out.memory.calls
  unless out.value == v && out.choices.length == fuel && out.history.length == fuel &&
      out.state.ticks == steps && m.saved.isEmpty && m.live.fid == i &&
      m.live.store.tickets.isEmpty && m.input 0 == some 11 && Calls.finish p m v &&
      out.memory.world.input 0 == some 13 && out.memory.world.history.isEmpty do
    failCase s!"bad result {i} {out.state.ticks}/{out.history.length}"
  if let some pair := root then
    unless m.live.store.locals[0]? == some pair &&
        m.live.back.map Prod.fst == [0] do failCase "counter result"
  let .rejected .limit j k := run (steps-1) fuel | failCase "steps"
  let .rejected .limit h t := run steps (fuel-1) | failCase "fuel"
  unless j == site && h == site && k == steps && t + 1 == steps do
    failCase "wrong limit location"

private def mutations (p : Schema.Program) : IO Unit := do
  let some f := p.fns[15]? | failCase "constructor"
  let some (⟨.Let d (.Struct t [a,b]),i,sp⟩::rest) := f.body | failCase "initial pair"
  let one := Schema.Operand.Const (.Int "1" .U64)
  for xs in [[one,b],[a,one]] do
    let changed := {f with body := some (⟨.Let d (.Struct t xs),i,sp⟩::rest)}
    let bad := {p with fns := p.fns.set 15 changed}
    if StatsRun.construct bad changed || StatsRun.verify bad then failCase "wrong initial value"
  let some g := p.fns[16]? | failCase "counter"
  let some (a::tail) := g.body | failCase "first instruction"
  let shifted := {g with body := some ({a with site := 99}::tail)}
  let moved := {p with fns := p.fns.set 16 shifted}
  unless EchoStats.verify moved && !StatsRun.verify moved do failCase "untracked site"
  let wrong := {g with body := some ({a with kind := .Let 3 (.Load ⟨0,[.Field 1]⟩)}::tail)}
  let bad := {p with fns := p.fns.set 16 wrong}
  if StatsRun.verify bad || EchoLock.Record.accept bad wrong then failCase "swapped counter"
  for x in [-1,18446744073709551616] do
    if (Calls.prepare p g [EchoLock.stats 0 0,number x .U64,number 1 .U64]).isSome then
      failCase "out of range"

def main (paths : List String) : IO Unit := do
  let [path] := paths | failCase "expected Echo"
  let bytes := (← IO.FS.readBinFile path).data.toList
  unless StatsRun.verifyBytes bytes do failCase "counter run certificate"
  let some p := WindowRows.decode bytes | failCase "Echo decode"
  mutations p
  invoke p 15 [] (EchoLock.stats 0 0) none 3 3 2
  let bound : Int := 18446744073709551615
  let points := [0,1,bound-1,bound]
  let mut runs := 0
  for r in points do
    for s in points do
      for x in points do
        for y in points do
          let received := min (r+x) bound
          let sent := min (s+y) received
          let ticks := 19 + (if r+x ≤ bound then 1 else 0) + (if s+y ≤ bound then 1 else 0)
          let args := [EchoLock.stats r s,number x .U64,number y .U64]
          invoke p 16 args Full.unit (some (EchoLock.stats received sent)) ticks (ticks+3) 23
          runs := runs+1
  unless runs == 256 do failCase "boundary coverage"
  IO.println "Echo Stats entry 1 constructor, 256 updates, 514 budget limits, 4 edits, 2 invalid inputs"
