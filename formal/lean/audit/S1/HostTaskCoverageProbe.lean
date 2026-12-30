import HostTaskCoverageGate

/-! Reuse both retry paths and the original byte verifier. Exercise
    the mixed dispatch on the checked windows with distinct allocation
    cursors. No call in this program should transfer to a scheduler. -/
open Makoto.S1 Schema Raw Full HostLive StaticFlow
open CellStep.Constructor.Entry
set_option autoImplicit false

private def obs : Machine.Obs := fun _ _ => []
private def reply (hit : Bool) (i : Nat) : Host.Reply :=
  if i == 0 then ⟨-22,[173]⟩
  else if !hit || i == 1 then ⟨0,[0]⟩
  else ⟨0,[251]⟩

private def tape (hit : Bool) : Machine.Tape obs := fun i a =>
  let r := reply hit i
  if ok : Host.Admitted obs a.call a.initial r then ⟨r,ok⟩ else Host.fallback obs a.call a.initial

private def bad {α : Type} (msg : String) : IO α :=
  throw (IO.userError ("Mixed Gate " ++ msg))

private def trial (p : Schema.Program) (i cursor : Nat) : IO Unit := do
  let draw := i == 5
  let (steps,fuel,last) := if draw then (37,52,15) else (45,61,8)
  let run := fun steps depth fuel hit =>
    let a : HostBox.Request obs := ⟨i,[],⟨steps,depth⟩,fuel,(fun _ => cursor == 0),cursor,
      tape hit,Effects.World.finite [some 29],Calls.noInput⟩
    Dispatch.start p a
  let limit := fun steps depth fuel hit site tick => do
    let .ordinary (.rejected .limit j t) := run steps depth fuel hit | bad "missing limit"
    unless site == j && tick == t do bad "wrong site or tick"
  let .ordinary (.success out) := run steps 3 fuel true | bad "missing return"
  unless out.value == number (if draw then 251 else 0) .U8 && out.memory.next == cursor &&
      out.state.ticks == steps && out.history.length == fuel do bad "return history"
  limit (steps-1) 3 fuel true last steps
  limit steps 3 (fuel-1) true last (steps-1)
  limit 64 3 200 false (if draw then 8 else 7) 65
  if draw then limit 128 1 160 true 8 17 else limit 128 1 160 true 0 1

def main (files : List String) : IO Unit := do
  let [file] := files.filter (·.endsWith "gate.json") | bad "Gate input"
  let bs := (← IO.FS.readBinFile file).data.toList
  unless GateRun.verify bs && !GateRun.verify (bs ++ [0]) do bad "byte check"
  let some p := EchoLock.decode bs | bad "decode"
  unless p.package == "gate" && p.entry == some 6 do bad "wrong program"
  for i in [5,6] do
    for j in [0,197] do trial p i j
    let a : HostBox.Request obs := ⟨i,[number 1 .U8],⟨100,5⟩,300,(fun _ => true),0,tape true,
      Effects.World.finite [],Calls.noInput⟩
    let .ordinary (.rejected .invalid ..) := Dispatch.start p a | bad "wrong arguments"
  IO.println "Gate mixed driver checked 4 returns, 16 limits, 2 invalid requests and 1 changed packet."
