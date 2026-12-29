import HostEngine
import HostReadyInputs

/-! Drive Echo's two unchanged environment readers with admitted synthetic
    replies. Check both the host request and the actual nested parser call. -/
open Makoto.S1 Schema Raw Full HostLive HostLive.Samples
set_option autoImplicit false
set_option maxRecDepth 8192

/-- EnvGet has a whole-buffer window and no fixed observation tuple.
    Give the fixed-operation observer an empty result on every input. -/
private def obs : Machine.Obs := fun _ _ => []

private def tape (r : Host.Reply) : Machine.Tape obs := fun i a =>
  if i = 0 then
    if ok : Host.Admitted obs a.call a.initial r then ⟨r,ok⟩
    else Host.fallback obs a.call a.initial
  else Host.fallback obs a.call a.initial

private def ascii (s : String) : Host.Bytes :=
  s.toUTF8.data.toList.map (·.toFin)

private def tests : List (Int × Host.Bytes × Option Nat) := [
  (-4095,ascii "888",none),(-1,ascii "999",none),(0,ascii "80",none),
  (6,ascii "123456",none),(8,ascii "12345678",none),(9,ascii "888",none),
  (9223372036854775807,ascii "999",none),
  (1,ascii "0",none),(5,ascii "00000",none),(5,ascii "65536",none),
  (1,[255],none),(3,ascii "-12",none),(3,[49,0,50],none),
  (1,ascii "1",some 1),(2,ascii "8080",some 80),(4,ascii "7007",some 7007),
  (5,ascii "00080",some 80),(5,ascii "65535",some 65535)]

/-- Expected charged ticks and total transitions, in test order. -/
private def budgets : List (Nat × Nat) := [
  (8,9),(8,9),(8,9),(9,10),(9,10),(9,10),(9,10),
  (52,66),(120,158),(121,159),(43,51),(42,50),(59,73),
  (54,69),(71,92),(105,138),(122,161),(122,161)]

private def runCase (p : Schema.Program) (i : Nat) (name key : String)
    (ty : IntTy) (fallback : Nat) : IO Unit := do
  let some f := p.fns[i]? | failCase "missing caller"
  let some g := p.fns[17]? | failCase "missing parser"
  unless f.name.modName == "main" && f.name.name == name && f.params.isEmpty &&
      f.ret == .Int ty && g.name.modName == "echo" && g.name.name == "parse_port" &&
      g.ret == .Option (.Int .U16) do failCase "signature"
  let some s := Calls.prepare p f [] | failCase "initial store"
  let some c := Raw.beginAt machine p i | failCase "entry"
  let some (init::env::_) := f.body | failCase "missing setup"
  let .ok first := Full.perform f s init.kind | failCase "initialization"
  let some a := HostLive.prepare p f first.data env.kind | failCase "env request"
  unless a.op == .EnvGet && a.callee == 26 && a.dst == 1 && a.slot == some 0 &&
      a.old == List.replicate 8 0 && sharedAt a.actuals 0 == ascii key &&
      a.call.inputs.isEmpty && a.call.op == .envGet do failCase "wrong env request"
  let w := Effects.World.finite []
  for bad in [Host.Reply.mk (-4096) a.old,⟨9223372036854775808,a.old⟩,⟨1,[49]⟩] do
    if (HostLive.finish obs first.data w a bad).isSome then failCase "bad reply"
  unless tests.length == 18 && budgets.length == tests.length do failCase "test coverage"
  for ((status,raw,parsed),index) in tests.zipIdx do
    let written := raw ++ List.replicate (8 - raw.length) 255
    let reply := Host.Reply.mk status written
    let supplied := (tape reply 0 a).val
    unless supplied.status == status && supplied.written == written do failCase "unadmitted reply"
    let run := fun (steps fuel depth : Nat) =>
      let b : Raw.Budget := ⟨steps,depth⟩
      drive machine (Machine.engine obs) p f b fuel c
        ⟨Calls.boot f i s b,w,tape reply⟩
    let nested := decide (1 ≤ status ∧ status ≤ 5)
    let depth := if nested then 2 else 1
    let context := s!"{name} case {index}, status {status}"
    let .success out := run 512 1024 depth | failCase s!"{context} did not return"
    let some (steps,fuel) := budgets[index]? | failCase "missing budget"
    unless out.state.ticks == steps && out.choices.length == fuel && out.history.length == fuel do
      failCase s!"{context} execution length"
    let answer := number (parsed.getD fallback) ty
    let mem := out.memory.calls
    let slots := mem.live.store.locals
    let opt := match parsed with
      | some z => Full.Value.node .some [number z .U16]
      | none => .node .none []
    unless out.value == answer && out.memory.world.history == [.env] &&
        mem.live.fid == i && mem.saved.isEmpty && mem.room == depth-1 &&
        slots[0]? == some (encode written) && slots[1]? == some (number status .I64) &&
        slots[9]? == some (if nested then opt else empty) do failCase s!"{context} wrong result"
    let inside := out.history.find? fun m => m.calls.live.fid == 17
    if nested then
      let some child := inside | failCase s!"{context} missed parser"
      unless child.calls.live.store.locals[0]? == some (encode (written.take status.toNat)) &&
          child.calls.live.views == [0] && child.calls.saved.length == 1 &&
          child.calls.live.dst == some 9 do failCase s!"{context} wrong input"
      let .rejected .limit 12 11 := run 512 1024 1 | failCase s!"{context} depth"
    else if inside.isSome then failCase s!"{context} missed guard"
    let .success exactRun := run steps fuel depth | failCase s!"{context} exact budget"
    unless exactRun.value == answer do failCase s!"{context} exact value"
    let .rejected .limit _ _ := run (steps-1) fuel depth | failCase s!"{context} steps"
    let .rejected .limit _ _ := run steps (fuel-1) depth | failCase s!"{context} fuel"

def main (paths : List String) : IO Unit := do
  let [path] := paths | failCase "expected echo.json"
  let p ← program path
  runCase p 8 "listen_port" "ECHO_PORT" .U16 7007
  runCase p 9 "connection_limit" "ECHO_LIMIT" .U64 0
  IO.println "Echo environment readers, 36 cases, 72 returns, 94 limits, 6 invalid replies rejected"
