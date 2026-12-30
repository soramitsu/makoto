import HostFlowDynamicTight
import HostFlowDynamicPackage

/-! Change the first call in Gate to an unconditional self-call in memory.
    Compare the independent control trace and host interpreter at the
    adjacent frame budgets. The changed program cannot be total. -/
open Makoto.S1 Schema Raw Full HostLive StaticFlow
set_option autoImplicit false
set_option maxRecDepth 8192

private def failCase {α : Type} (s : String) : IO α := throw (IO.userError s)
private def obs : Machine.Obs := fun _ _ => []
private def tape : Machine.Tape obs := fun _ a => Host.fallback obs a.call a.initial

private def verify (p : Schema.Program) (f : Func) (code : Block) (steps depth : Nat)
    (why : Raw.Trap) (ticks : Nat) : IO Unit := do
  let b : Budget := ⟨steps,depth⟩
  let some s := Calls.prepare p f [] | failCase "recursive arguments"
  let some c := Raw.beginAt machine p 6 | failCase "recursive control"
  let fuel := Raw.rank b c + 1
  let some z := Dynamic.descend p b 6 code (ticks-1) | failCase "short trace"
  let event := Raw.step machine p b {} z
  unless z.saved.length == ticks-1 && z.ticks == ticks-1 && event.status == .abort why &&
      event.state.ticks == ticks && (Dynamic.descend p b 6 code ticks).isNone do
    failCase s!"control at steps {steps} depth {depth}"
  let .rejected .limit 0 atTick := drive machine (Machine.engine obs) p f b fuel c
    ⟨Calls.boot f 6 s b,Effects.World.finite [],tape⟩
    | failCase s!"host at steps {steps} depth {depth}"
  unless atTick == ticks do failCase s!"host ticks {atTick}, expected {ticks}"

def main (paths : List String) : IO Unit := do
  let [gate] := paths | failCase "expected Gate Core"
  let bytes := (← IO.FS.readBinFile gate).data.toList
  let some p := Raw.decodeAll bytes | failCase "Gate canonical bytes"
  let some f := p.fns[6]? | failCase "missing Gate main"
  let some (⟨.Call (some 0) (.Fn 5) [] [],0,sp⟩::tail) := f.body | failCase "Gate call"
  let code : Block := ⟨.Call (some 0) (.Fn 6) [] [],0,sp⟩::tail
  let g := {f with body := some code}
  let q := {p with fns := p.fns.set 6 g}
  unless selection q [5,6,7,8] && !selection q [5,7,8,6,99] && !Ceiling.scan q 96 96 code do
    failCase "recursive selection and ceiling"
  for n in List.range 32 do
    verify q g code (n+1) (n+1) .depth (n+1)
    verify q g code (n+1) (n+2) .steps (n+2)
  IO.println "Recursive Gate control and host matched at 32 depth and 32 step limits."
