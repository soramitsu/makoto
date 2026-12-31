import HostGrantedListenerReturns

/-! Check both launch continuations and the charge on a single
    original service, observing live wrappers at every transition. -/
open Makoto.S1 Raw Full HostLive StaticFlow CellStep Constructor
open HostReserve.VC.Package.Echo.Parent (root emptyObs grant)
open Entry.Dispatch.Rules.Levels.Coverage
open Projected.Grant
open Transcript.Startup
open Reader.Limit.Decision.FirstWrap.Counter.Capacity.Polling.Shutdown.Joint
set_option autoImplicit false
set_option maxRecDepth 8192

private def bad {α : Type} (why : String) : IO α := throw (IO.userError why)

private def listener (t : Mutex.Table) : IO Mutex.Start := do
  let some (.live 10 v) := t.tasks.read 1 | bad "lost listener"
  unless policy.view.stack v == [101,102] && v.data.next == 2 && (v.aux 14).isNone do
    bad "listener inventory"
  return v

private def turn (m : Mutex.Machine) (t : Mutex.Table) (offer charge yes : Bool) :
    IO Mutex.Table := do
  let v ← listener t
  let matchesStep := match m.dispatch v with
  | .spawn 14 _ _ => offer && !charge
  | .atomic 2 3 (.fetchAddWrap _ _) => !offer && charge
  | .next _ => !offer && !charge
  | _ => false
  unless matchesStep do bad s!"unexpected listener action at tick {v.ctrl.ticks}"
  let some u := Family.play m t [(1,yes)] | bad "listener step"
  return u

def main (args : List String) : IO Unit := do
  let [file] := args | bad "expected Echo Core"
  let bs := (← IO.FS.readBinFile file).data.toList
  let pick := fun (_ : HostReserve.VC.Input) => grant
  let some (p,_,r) := Family.startup bs pick 57 19 | bad "setup"
  unless ListenerFrames.check p && Observation.accepts p do bad "word or observation check"
  let m := Family.system p pick 57 19 (fun i => decide (i < 2))
  let mut t ← turn m r false false false
  for yes in [true,false,false,true,true,false,false,true] do
    let next := t.tasks.next
    t ← turn m t true false yes
    unless t.tasks.next == next + yes.toNat do bad "wrong issue count"
    t ← turn m t false false false
    if !yes then
      t ← turn m t false true false
      t ← turn m t false false false
    t ← turn m t false false false
  let a ← listener t
  unless Family.workers t == [5,4,3,2] do bad "worker roster"
  let some cell := t.cells.read 2 | bad "counter cell"
  unless (match cell.kind with | .atomic => true | _ => false) && cell.tag == 3 && cell.value == EchoCounter.word 4 do bad "failure charge count"
  let missing := {a with aux := setSlot a.aux 12 none}
  let extra := {a with aux := setSlot a.aux 31 (a.aux 17)}
  let spent := {a with data := {a.data with next := 3}}
  for altered in [missing,extra,spent] do
    if Family.scan (t.resume 1 10 altered) then bad "altered listener accepted"
  IO.println "Echo listener retained two wrappers across four grants and four charged refusals. Rejected a missing mutex, extra alias and advanced allocation cursor."
