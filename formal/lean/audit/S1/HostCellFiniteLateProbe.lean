import HostCellFiniteLate

/-! Interleave the load between the increment and worker return.
    The separate cooperative action deposits a permit. Compare with
    the worker-first route to the same released task table. -/
open Makoto.S1 Raw Full Goal HostLive StaticFlow CellStep Mutex Accept
open Mutex.Accept.Finite
set_option autoImplicit false
set_option maxRecDepth 8192

private def failTest {α : Type} (why : String) : IO α :=
  throw (IO.userError ("finite late poll " ++ why))

private def select (m : Mutex.Machine) (r : Mutex.Table) (i : Nat) : IO Mutex.Table := do
  let some t := Tasks.Selection.select m r i {grant := true} | failTest s!"task {i}"
  return t

private def checkLoaded (r : Mutex.Table) : IO Mutex.Start := do
  let some (.live 10 q) := r.tasks.read 1 | failTest "parent"
  unless q.ctrl.ticks == 126 && (store q).locals[46]? == some (EchoCounter.word 1) &&
      Tasks.Selection.readCell r 2 .atomic 3 == some (EchoCounter.word 1) do
    failTest "stale result or lost increment"
  return q

def main (args : List String) : IO Unit := do
  let [path] := args | failTest "expected Echo Core"
  let bytes := (← IO.FS.readBinFile path).data.toList
  let some (p,f,s,_,_,_) := Detach.check bytes | failTest "parent check"
  unless (Finite.serviceCheck bytes).isSome do failTest "worker check"
  let m := Finite.full p f
  let mut r := s.firstPool
  for _ in [:7] do r ← select m r 1
  let entered ← select m r 2
  let inc ← select m entered 2
  let pending ← select m inc 1
  let parent ← checkLoaded pending
  let some (.live 14 q) := pending.tasks.read 2 | failTest "worker already finished"
  unless (store q).locals[35]? == some (EchoCounter.word 0) &&
      (Retire.project id pending).isNone do failTest "wrong old word or premature cleanup"
  let some (1,_) := Wake.exit p q | failTest "wrong wake target"
  let codes := Park.codes (-125) (-110)
  let some posted := Wake.deliver p q codes Park.initial | failTest "missing permit"
  unless posted.id == 1 && posted.permit && posted.wake.isNone && posted.wait == .ready &&
      (Wake.deliver p q codes {Park.initial with id := 2}).isNone do failTest "misrouted notification"
  let closed ← select m pending 2
  let first ← select m (← select m inc 2) 1
  for result in [closed,first] do
    let held ← checkLoaded result
    let some (.done 14 status) := result.tasks.read 2 | failTest "unfinished worker"
    let some vacant := Retire.project id result | failTest "cleanup"
    unless status == Raw.Full.unit && (store held).locals == (store parent).locals &&
        vacant.next == 3 && (vacant.read 1).isNone && (vacant.read 2).isNone &&
        (Tasks.Selection.select m result 2 {}).isNone do failTest "altered state or repeated return"
  IO.println "Echo late poll loaded 1 before worker return, deposited a permit and cleared both cells."
  IO.println "Both late orders preserved the parent and refused a repeat worker turn."
