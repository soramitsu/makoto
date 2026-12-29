import HostCellContinuousPlay

open Makoto.S1 Raw Full Goal HostLive StaticFlow CellStep Mutex Accept
open HostReserve.VC.Package.Echo.Parent (emptyObs root)
open WorkerTurn (Mem Config)
set_option autoImplicit false
set_option maxRecDepth 8192

private def failTest {α : Type} (msg : String) : IO α :=
  throw (IO.userError ("Echo complete " ++ msg))

private def step (m : Mutex.Machine) (r : Mutex.Table) (i : Nat) : IO Mutex.Table := do
  let some u := Tasks.Selection.select m r i {grant := true} | failTest s!"stalled task {i}"
  return u

private def thread (r : Mutex.Table) : IO Mutex.Start := do
  let some (.live 14 q) := r.tasks.read 2 | failTest "lost worker"
  return q

private def payload (lf : Nat) : Host.Bytes :=
  List.replicate (lf-1) 70 ++ [10] ++ List.replicate (4096-lf) 10

private def input (n lf : Nat) (ack : Int) : HostLive.Machine.Tape emptyObs := fun i a =>
  let r : Host.Reply := match i with
    | 0 => ⟨n,payload lf⟩
    | 1 => ⟨ack,[]⟩
    | _ => ⟨-1,[]⟩
  if ok : Host.Admitted emptyObs a.call a.initial r then ⟨r,ok⟩
  else Host.fallback emptyObs a.call a.initial

open Continuous

private def stream : HostLive.Machine.Tape emptyObs := fun i a =>
  let r : Host.Reply := match i with
    | 0 => ⟨1,List.replicate 4096 65⟩
    | 1 => ⟨1,List.replicate 4095 10⟩
    | 2 => ⟨2,[]⟩
    | 3 => ⟨1,List.replicate 4096 10⟩
    | 4 => ⟨0,[]⟩
    | _ => ⟨-1,[]⟩
  if ok : Host.Admitted emptyObs a.call a.initial r then ⟨r,ok⟩
  else Host.fallback emptyObs a.call a.initial

private def trial (p : Schema.Program) (table : Mutex.Table)
    (tape : HostLive.Machine.Tape emptyObs) (locks received sent : Nat) (old : Int)
    (expected : Nat) : IO Unit := do
  let w ← thread table
  let b : Raw.Budget := ⟨700,4⟩
  let a := (table.resume 2 14 (beginWorker b w tape)).replaceCell 2
    (some ⟨.atomic,3,EchoCounter.word old⟩)
  let some ready := Rounds.trace p b locks a | failTest "receive"
  unless Tasks.Selection.readCell ready 1 .mutex 2 == some (EchoLock.stats received sent) &&
      Tasks.Selection.readCell ready 2 .atomic 3 == some (EchoCounter.word old) do
    failTest s!"recorded {received}/{sent}"
  let some counted := Rounds.next p b ready | failTest "counter"
  let q ← thread counted
  unless (store q).locals[35]? == some (EchoCounter.word old) &&
      Tasks.Selection.readCell counted 2 .atomic 3 == some (EchoCounter.word ((old+1) % (2:Int)^64)) do
    failTest "counter writeback"
  let some z := endAt p b q | failTest "return"
  unless z.ticks == expected do failTest "total time"
  let some result := Rounds.next p b counted | failTest "worker exit"
  let some (.done 14 v) := result.tasks.read 2 | failTest "missing completion"
  unless v == Raw.Full.unit && (Rounds.next p b result).isNone do failTest "second exit"
  for cell in [none,some ⟨.mutex,3,EchoCounter.word 0⟩,some ⟨.atomic,3,EchoCounter.word (-1)⟩] do
    if (Rounds.next p b (ready.replaceCell 2 cell)).isSome then failTest "invalid atomic"
  if (Rounds.next p ⟨z.ticks-1,4⟩ counted).isSome then failTest "missing final tick"
  if (Rounds.next p b (counted.resume 2 14 {q with aux := fun _ => none})).isSome then
    failTest "missing drops"

def main (args : List String) : IO Unit := do
  let [file] := args | failTest "expected reviewed Core"
  let bs := (← IO.FS.readBinFile file).data.toList
  let some (p,s) := Decision.inspect bs | failTest "reviewed input"
  unless Nested.check p do failTest "program checks"
  let m := Nested.After.PostCount.machine p
  let mut a := s.firstPool
  for _ in [:8] do a ← step m a 1
  let left ← step m a 2
  let right ← step m (← step m a 1) 2
  for order in [left,right] do
    trial p order (input 1 1 0) 1 1 0 0 106
    trial p order stream 3 3 2 0 300
    trial p order (input 0 1 0) 0 0 0 ((2:Int)^64-1) 27
  IO.println "Echo rounds completed at ticks 27, 106 and 300 in both orders."
  IO.println "Echo rounds checked split input, wraparound and 36 refused continuations."
