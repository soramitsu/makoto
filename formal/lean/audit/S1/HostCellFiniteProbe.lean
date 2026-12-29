import HostCellFiniteProgram

/-! Replay the finite limit from the admitted second answer without
    editing any reached local. Check the older tape independently. -/
open Makoto.S1 Raw Full Goal HostLive StaticFlow CellStep Mutex Accept
open HostReserve.VC.Package.Echo.Parent (root grant)
set_option autoImplicit false
set_option maxRecDepth 8192

private def failTest {α : Type} (msg : String) : IO α :=
  throw (IO.userError ("Echo finite " ++ msg))

private def run (p : Schema.Program) (f : Schema.Func) (t : Store) (c : Raw.Config Raw.Window)
    (steps : Nat) :=
  let b : Raw.Budget := ⟨steps,3⟩
  Finite.walk p f b 91 c (HostBox.start (Finite.input b 256 grant) f t)

def main (args : List String) : IO Unit := do
  let [file] := args | failTest "expected reviewed Core"
  let bs := (← IO.FS.readBinFile file).data.toList
  let some (p,f,s,q) := Finite.inspect bs | failTest "finite input"
  let some c := Raw.beginAt Raw.machine p 10 | failTest "control"
  let some t := Calls.prepare p f [] | failTest "arguments"
  let some original := Mutex.locate p | failTest "original tape"
  unless original.ctrl.ticks == 28 && (store original).locals[3]? == some (number 0 .U64) do
    failTest "changed original setup"
  let .rejected .limit 16 53 := HostReserve.enter p (Finite.input root.budget 64 grant)
    | failTest "small driver"
  let .rejected .invalid 12 75 := HostReserve.enter p (Finite.input Finite.budget 256 grant)
    | failTest "ordinary dispatcher"
  for steps in [:74] do
    unless (run p f t c steps).isNone do failTest s!"short clock {steps}"
  let some atFirst := run p f t c 74 | failTest "exact clock"
  unless Finite.atFirst atFirst && atFirst.ctrl.ticks == 74 &&
      (store atFirst).locals[3]? == some (number 1 .U64) do failTest "constructor"
  let m := Finite.machine p (fun _ => .fault .invalid)
  let mut a := s.firstPool
  for tick in [75,76,79,80,81,84] do
    let some next := Tasks.Selection.select m a 1 {} | failTest "shared setup"
    let some (.live 10 current) := next.tasks.read 1 | failTest "parent"
    unless current.ctrl.ticks == tick do failTest s!"constructor tick {tick}"
    a := next
  unless Tasks.Selection.readCell a 1 .mutex 2 == some (EchoLock.stats 0 0) &&
      Tasks.Selection.readCell a 2 .atomic 3 == some (EchoCounter.word 0) do failTest "registry"
  let some (.live 10 before) := a.tasks.read 1 | failTest "task"
  let some z := runPathAt Finite.budget p f [25,26] before | failTest "branch"
  unless Finite.observe z && Finite.observe q && (store z).locals == (store q).locals &&
      (store z).locals[18]? == some (bit false) && (store z).locals[20]? == some Full.empty do
    failTest "task identity site"
  for r in [⟨-2,List.replicate 8 0⟩,⟨1,[48,0,0,0,0,0,0,0]⟩,⟨1,[50,0,0,0,0,0,0,0]⟩,
      ⟨1,[49]⟩] do
    unless (Finite.begin p r).isNone do failTest "accepted missing, changed or malformed limit"
  IO.println "Echo finite: cap 1 at site 12 after 91 transitions, 74 ticks. Original cap 0 at 28."
  IO.println "Echo finite: 6 cell steps, task_current at tick 86. Rejected 74 short clocks and 4 changed replies."
