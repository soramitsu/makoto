import HostWorkerCount
import HostTaskRoundWorkerCut
import HostMixedSchedules

/-! Replay the compiled Echo parent and workers through the retry
    listener, including the callback charge and a sibling dispatch. -/
open Makoto.S1 Raw Full HostLive StaticFlow CellStep Constructor
open Constructor.Entry.Dispatch.Rules.Levels Coverage
open HostReserve.VC.Package.Echo.Parent (root grant)
open Coverage.Transcript.Startup
open Mutex.Accept.Continuous.Duration
set_option autoImplicit false
set_option maxRecDepth 8192

private def bad {α : Type} (msg : String) : IO α :=
  throw (IO.userError ("Echo worker duration " ++ msg))

private def completed (r : Mutex.Table) (i : Nat) : Bool :=
  match r.tasks.read i with
  | some (.done 14 x) => x == Raw.Full.unit
  | _ => false

private def oneByte (bs : List UInt8) : IO Unit := do
  let a := Offset.packet (fun _ => grant) 64 Rounds.oneByte
  let b : Raw.Budget := ⟨106,4⟩
  let some (p,s,_) := Clock.delivery bs a b | bad "delivery"
  let m := service p a 83 32 b 38 grant
  let some (.running r) := execute m (.running s.before) [(1,true),(2,false)] | bad "grant"
  let read := replay p 3 b m 2
  let some t := read [(2,false),(1,false)] r | bad "pay callback"
  let some (.live 14 v) := t.tasks.read 2 | bad "no worker"
  unless v.ctrl.ticks == 94 && Tasks.Selection.readCell t 1 .mutex 2 ==
      some (EchoLock.stats 1 0) do bad "callback clock"
  let some u := read [(2,false)] t | bad "increment"
  let some (.live 14 w) := u.tasks.read 2 | bad "no continuation"
  unless w.ctrl.ticks == 99 && Tasks.Selection.readCell u 2 .atomic 3 ==
      some (EchoCounter.word 1) do bad "counter clock"
  let some endAt := read [(2,false)] u | bad "106 steps"
  unless completed endAt 2 do bad "not retired"
  let short : Raw.Budget := ⟨105,4⟩
  let longer := service p a 100000 100000 short 100000 grant
  unless (replay p 3 short longer 2 [(2,false)] u).isNone do bad "borrowed listener clock"
  unless (read [(2,false)] (r.replaceCell 1 none)).isNone &&
    (read [(2,false)] (t.replaceCell 2 none)).isNone &&
    (read [(2,false)] endAt).isNone do bad "missing resource"
  let stale := {w with aux := setSlot w.aux 1 none}
  if site p 3 stale || (read [(2,false)] (u.resume 2 14 stale)).isSome then bad "stale handle"

private def siblings (bs : List UInt8) : IO Unit := do
  let a := Offset.packet (fun _ => grant) 64 Growth.input.tape
  let b := root.budget
  let some (p,s,_) := Clock.delivery bs a b | bad "sibling delivery"
  let m := service p a 83 32 b 38 grant
  let some (.running r) := execute m (.running s.before) [(1,true),(2,false)] | bad "worker 2"
  let parent := List.replicate 3 (1,true) ++ [(3,false)]
  let some t := replay p 3 b m 2 ([(2,false)] ++ parent ++ [(3,false),(2,false),(3,false)]) r |
    bad "worker 2 interleaving"
  let some (.running z) := execute m (.running r) parent | bad "worker 3"
  let some u := replay p 3 b m 3 [(3,false),(2,false),(1,false),(3,false),(2,false)] z |
    bad "worker 3 interleaving"
  for pool in [t,u] do
    unless completed pool 2 && completed pool 3 && pool.tasks.next == 4 &&
      Tasks.Selection.readCell pool 2 .atomic 3 == some (EchoCounter.word 2) do bad "lost sibling"
  unless (replay p 3 b m 3 [(3,false)] r).isNone do bad "unissued worker"

def main (paths : List String) : IO Unit := do
  let [path] := paths.filter (·.endsWith "echo.json") | bad "input"
  let bs := (← IO.FS.readBinFile path).data.toList
  oneByte bs
  siblings bs
  IO.println ("Echo checked worker ticks 94, 99 and 106, two schedules with live siblings " ++
    "and six refusals including a 105-step worker with a 100000-step listener.")
