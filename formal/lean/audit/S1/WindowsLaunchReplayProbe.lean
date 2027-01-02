import WindowsLaunchObservedRuns
import WindowsLaunchCheck

/-! Use the original entry and test slots. Gate needs a specific
    host response to finish. Echo's service entry is scheduled. -/
open Makoto.S1 Schema Raw.Full Cooperative Network Typed WindowsSource.Launch
open HostLive.StaticFlow.Dynamic.Declared.Split.Plan
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

private def fail {α : Type} (msg : String) : IO α := throw (IO.userError msg)
private def codes : Codes Raw.Full.Value := ⟨unit,bit true,bit false⟩
private def obs : HostBox.Obs := fun _ _ => []

private def respond (v : Fin 256) (a : HostLive.Site) : {r : Host.Reply // Host.Admitted obs a.call a.initial r} :=
  if h : a.call.op = .random ∧ a.call.n = 1 ∧ a.initial.buf.length = 1 then
    ⟨⟨0,[v]⟩,by
      simp [Host.Admitted,Host.rangeOK,Host.bounds,h.1,h.2.1,h.2.2,Host.shape,Host.endpoints,
        Host.success,Host.Inside,Host.deterministic]
      decide⟩
  else Host.fallback obs a.call a.initial

private def trial (bs : List UInt8) (name : String) (f : Func) (i : Nat) : IO (Nat × Nat) := do
  let b : Raw.Budget := ⟨8192,64⟩
  let tape : HostLive.Machine.Tape obs :=
    if f.mayDiverge then fun j a => if j < 2 then respond 0 a else respond 29 a
    else fun _ a => Host.fallback obs a.call a.initial
  let req : HostBox.Request obs :=
    ⟨i,[],b,HostReserve.VC.Bound.threshold b,fun _ => true,17,
      tape,Effects.World.finite [],Calls.noInput⟩
  let some (p,out) := LaunchTape.check bs 64 codes req | fail s!"{name} {i} schedule"
  if f.test && out.value != unit then fail "test result"
  let xs := LaunchTape.answers out
  let check := fun fuel => Draws.tree Raw.machine p b codes fuel (LaunchTape.script xs)
    (Network.initial Raw.machine p i 0)
  if (check (xs.length-1)).isSome then fail "short schedule"
  let some [z] := check xs.length | fail "missing singleton"
  let left := fun _ => Draws.Script.step (xs.headD (encode unit {})) .done
  let late := {z with state := {z.state with pool := {z.state.pool with spent := out.state.ticks+1}}}
  for changed in [{z with bits := [false]},{z with order := z.order.tail},{z with rest := left},late] do
    if LaunchTape.observed out changed then fail "edited leaf"
  if f.mayDiverge then
    let repeatZero := {req with tape := fun _ a => respond 0 a,budget := ⟨160,64⟩}
    let .rejected .limit _ _ := HostReserve.enter p repeatZero | fail "expected retry limit"
    if (LaunchTape.check bs 64 codes repeatZero).isSome then fail "retry did not finish"
  return (xs.length,out.state.ticks)

def main (args : List String) : IO Unit := do
  let packages := ["codec","crypto","divrem","echo","files","fill","gate","ledger",
    "mask","octet","pair","search","tls","transfer","workspace"]
  let mut count := 0
  let mut tests := 0
  let mut retry := 0
  let mut steps := 0
  let mut ticks := 0
  for name in packages do
    let [file] := args.filter (fun file => (System.FilePath.mk file).fileName == some (name ++ ".json")) |
      fail s!"expected one input for {name}"
    let bs := (← IO.FS.readBinFile file).data.toList
    let some p := Raw.decodeAll bs | fail "decode"
    let some fid := p.entry | fail "entry"
    let some ids := Generated.remaining p | fail "task set"
    unless p.package == name && ready p ids fid && Typed.noTimers p == (name != "files") do
      fail "launch table or timer scan"
    for (f,i) in entries p ids fid do
      unless f.mayDiverge == (name == "gate" && fid == i) do fail "retry mode"
      let (len,spent) ← trial bs p.package f i
      steps := steps+len
      ticks := ticks+spent
      if f.test then tests := tests+1
      else if f.mayDiverge then retry := retry+1
      else count := count+1
  unless count == 13 && retry == 1 && tests == 19 && steps == 3315 && ticks == 2666 do
    fail "schedule coverage"
  IO.println "13 total entries, 19 tests and one Gate retry consumed 3,315 answers in 2,666 ticks."
  IO.println "Rejected 33 short schedules, 132 changed observations and a Gate run without a usable byte."
