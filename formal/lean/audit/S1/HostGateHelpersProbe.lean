import HostGateHelpers
import HostReadyInputs

/-! The released Gate assertion and every byte of the comparison's input
    domain at one frame of depth. No host operation is expected. -/
open Makoto.S1 Schema Raw Full HostLive HostLive.Samples StaticFlow
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

private def obs : Machine.Obs := fun _ _ => []
private def tape : Machine.Tape obs := fun _ a => Host.fallback obs a.call a.initial

private def trial (p : Schema.Program) (i : Nat) (args : List Full.Value) (expected : Full.Value) :
    IO Unit := do
  let some f := p.fns[i]? | failCase "helper"
  let some s := Calls.prepare p f args | failCase "arguments"
  let some c := Raw.beginAt machine p i | failCase "control"
  let run := fun (steps fuel : Nat) =>
    let b : Budget := ⟨steps,1⟩
    drive machine (Machine.engine obs) p f b fuel c
      ⟨Calls.boot f i s b,Effects.World.finite [],tape⟩
  let .success out := run 2 2 | failCase s!"helper {i} at exact budget"
  let m := out.memory.calls
  unless out.value == expected && out.state.ticks == 2 && out.history.length == 2 &&
      out.choices.length == 2 && out.memory.world.history.isEmpty &&
      out.memory.world.stdout.isEmpty && out.memory.world.stderr.isEmpty &&
      m.live.fid == i && m.saved.isEmpty && m.room == 0 && Calls.finish p m out.value do
    failCase s!"helper {i} result"
  let .rejected .limit 1 2 := run 1 2 | failCase "short steps"
  let .rejected .limit 1 1 := run 2 1 | failCase "short fuel"

private def controls (p : Schema.Program) : IO Unit := do
  let some f := p.fns[7]? | failCase "test"
  let some g := p.fns[8]? | failCase "comparison"
  let some (⟨.Ghost (.Assert ⟨.Binary .Eq lhs rhs,ty,z⟩ hint),site,sp⟩::tail) := f.body
    | failCase "test assertion"
  let wrong := StmtKind.Ghost (.Assert ⟨.Binary .Ne lhs rhs,ty,z⟩ hint)
  let invalid := {f with body := some (⟨wrong,site,sp⟩::tail)}
  let some (⟨.Let dst (.Binary .Ne a b),k,span⟩::more) := g.body | failCase "byte test"
  let swapped := {g with body := some (⟨.Let dst (.Binary .Eq a b),k,span⟩::more)}
  let some [q] := HostQuestions.goals p g | failCase "postcondition row"
  let some [r] := HostQuestions.goals p f | failCase "assertion row"
  let replace := fun j h => GateHelpers.verify {p with fns := p.fns.set j h}
  if replace 7 invalid || replace 8 swapped || replace 8 {g with ensures := []} ||
     GateHelpers.question 8 [{q with hyps := []}] ||
     GateHelpers.question 7 [{r with claim := .prop false}] ||
     GateHelpers.question 8 [q,q] then failCase "accepted changed body, clause or row"

def main (paths : List String) : IO Unit := do
  let [path] := paths | failCase "expected gate.json"
  let bs := (← IO.FS.readBinFile path).data.toList
  let some p := WindowRows.decode bs | failCase "Core"
  unless p.package == "gate" && GateHelpers.verifyBytes bs && !GateHelpers.verifyBytes (bs ++ [0]) do
    failCase "Gate helper checks or trailing byte"
  controls p
  trial p 7 [] unit
  for n in [:256] do trial p 8 [number n .U8] (bit (n != 0))
  IO.println ("Gate helpers, 2 generated rows, 1 assertion return, 256 byte comparisons, " ++
    "514 short budgets and 7 mutations rejected")
