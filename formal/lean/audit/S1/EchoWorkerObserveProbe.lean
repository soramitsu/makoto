import EchoWorkerObserve

/-! Two workers file updates, including one which sends a line split
    across receives. Only the selected worker and its actual argument
    slots may be used to justify the report. -/
open Makoto.S1 Schema Raw Full HostLive HostLive.StaticFlow.Worker
set_option autoImplicit false
set_option maxRecDepth 8192

private def failCase {α : Type} (s : String) : IO α := throw (IO.userError s)

private def observed (task a b : Nat) : Capture.Event :=
  let s := Goal.EchoStart.initialized 8 1
  let s := Goal.EchoReceive.put s 16 (number a .U64)
  let s := Goal.EchoReceive.put s 17 (number b .U64)
  ⟨task,s,⟨List.replicate a 65,List.replicate b 65,1⟩⟩

def main (paths : List String) : IO Unit := do
  let [path] := paths | failCase "expected echo.json"
  let some p := Goal.EchoReceive.decode (← IO.FS.readBinFile path).data.toList | failCase "Core"
  let some f := p.fns[7]? | failCase "worker"
  let some pos := EchoLockStep.position f | failCase "loop"
  let some (stmt,_) := machine.fetch pos.cur | failCase "lock"
  let events := [observed 5 4095 0,observed 7 3 2,observed 5 1 4096,observed 7 1 2]
  let mut calls := []
  for e in events do
    let check := Capture.agrees p stmt 4 9 2 e.task
    unless check e do failCase "worker capture"
    if Capture.agrees p stmt 4 9 2 (e.task+1) e || Capture.agrees p stmt 0 9 2 e.task e then
      failCase "misdirected worker or invalid mutex"
    for i in [16,17] do
      let s := Goal.EchoReceive.put e.store i Full.empty
      if check {e with store := s} then failCase "missing count"
    if check {e with record := {e.record with received := 0::e.record.received}} ||
       check {e with record := {e.record with acknowledged := 0::e.record.acknowledged}} then
      failCase "changed count"
    let some q := EchoLock.capture p stmt (EchoLockStep.worker 4 9 2 e.store) | failCase "request"
    calls := q::calls
  let .ok value := EchoLock.replay p ⟨26,2⟩ 26 (EchoLock.stats 0 0) calls.reverse | failCase "replay"
  unless value == EchoLock.stats 4100 4100 do failCase "totals"
  IO.println "Echo worker stores, 4 captures, 4100 received and sent, 24 identity and count changes rejected"
