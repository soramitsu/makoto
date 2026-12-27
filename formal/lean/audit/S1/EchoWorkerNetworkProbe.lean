import EchoWorkerNetwork
import HostReadyInputs

/-! The second send uses the first call's returned world and tape. -/
open Makoto.S1 Schema Raw Full Goal HostLive HostLive.StaticFlow
open HostLive.Samples (failCase)
set_option autoImplicit false
set_option maxRecDepth 8192

private def observe : Machine.Obs := fun _ _ => []

private def script (statuses : List Int) : Machine.Tape observe := fun n a =>
  let r : Host.Reply := ⟨statuses[n]?.getD (-75),[]⟩
  if h : Host.Admitted observe a.call a.initial r then ⟨r,h⟩
  else Host.fallback observe a.call a.initial

private def writeOne (p : Schema.Program) (w : Worker.IOState observe)
    (buf : List Int) (used k sent : Nat) : IO (Worker.IOState observe) := do
  let prefixData := EchoParse.input (buf.take used)
  let .success framed := Calls.enter p 20 [prefixData,number 4096 .Usize] ⟨1024,2⟩ 2048
    | failCase "frame"
  unless framed.value == number k .Usize do failCase "frame boundary"
  let some f := p.fns[5]? | failCase "send_all"
  let args := EchoSend.args 7 buf k
  let some s := Calls.prepare p f args | failCase "sender inputs"
  let some c := Raw.beginAt machine p 5 | failCase "sender entry"
  let b : Raw.Budget := ⟨1024,1⟩
  let m : Machine.Memory observe := ⟨Calls.boot f 5 s b,w.world,w.tape⟩
  let .success out := drive machine (Machine.engine observe) p f b 16384 c m
    | failCase "sender execution"
  unless out.value == number sent .Usize do failCase "acknowledged count"
  return ⟨out.memory.world,out.memory.tape⟩

private def shifted (p : Schema.Program) (buf : List Int) (used k : Nat) : IO (List Int) := do
  let .success out := Calls.enter p 6 (EchoShiftInput.args buf k used) ⟨1024,2⟩ 2048
    | failCase "shift"
  let expect := ((buf.take used).drop k) ++ buf.drop (used-k)
  unless out.memory.live.store.locals[0]? == some (EchoParse.input expect) do failCase "changed suffix"
  return expect

def main (paths : List String) : IO Unit := do
  let [path] := paths | failCase "expected echo.json"
  let bytes := (← IO.FS.readBinFile path).data.toList
  let some p := WindowRows.decode bytes | failCase "canonical Core"
  let some f := p.fns[7]? | failCase "missing service"
  let some body := Worker.instructions f | failCase "missing loop"
  unless Worker.recognized body && Worker.rounds f do failCase "changed worker"
  for (row,i) in body.zipIdx do
    if Worker.recognized (body.set i {row with kind := .Break 0}) then
      failCase s!"changed worker site {row.site}"
  if Worker.recognized body.reverse || Worker.recognized body.tail then failCase "wrong order or missing loan"
  let some code := f.body | failCase "missing worker body"
  let some first := code[0]? | failCase "missing buffer"
  let smaller := {first with kind := .Let 4 (.Repeat (.Const (.Int "0" .U8)) 4095)}
  if Worker.rounds {f with body := some (code.set 0 smaller)} then failCase "accepted short buffer"
  let buf : List Int := [97,10,98,99,10,100] ++ List.replicate 4090 33
  let w ← writeOne p ⟨Effects.World.finite [],script [1,1,3]⟩ buf 6 2 2
  let next ← shifted p buf 6 2
  let v ← writeOne p w next 4 3 3
  let rest ← shifted p next 4 3
  unless v.world.history == List.replicate 3 Effect.net && rest.take 1 == [100] do failCase "tape or tail"
  let .success waiting := Calls.enter p 20 [EchoParse.input (rest.take 1),number 4096 .Usize] ⟨1024,2⟩ 2048
    | failCase "waiting"
  unless waiting.value == number 0 .Usize do failCase "incomplete line"
  let short ← writeOne p ⟨Effects.World.finite [],script [1,-75]⟩ buf 6 2 1
  unless short.world.history == List.replicate 2 Effect.net do failCase "short send"
  unless Worker.verify bytes do failCase "combined worker certificate"
  IO.println s!"Echo network, 2 frames and 1 pending byte, short write, {body.length} edited sites and 3 bad layouts rejected"
