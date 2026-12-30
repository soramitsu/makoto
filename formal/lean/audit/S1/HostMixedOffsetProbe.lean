import HostMixedListenerOffset

/-! Start at an absolute allocation index. Check two launches,
    both parent choices, shared updates and the actual worker frames.
    The same relative scheduler is used on both sides of the replay. -/
open Makoto.S1 Raw Full HostLive StaticFlow CellStep Constructor
open Constructor.Entry.Dispatch.Rules.Levels Coverage
open HostReserve.VC.Package.Echo.Parent (root emptyObs inputsAt)
open Coverage.Transcript.Startup
set_option autoImplicit false
set_option maxRecDepth 8192

private def bad {α : Type} (msg : String) : IO α :=
  throw (IO.userError ("Echo offset " ++ msg))

private def live (r : Mutex.Table) (i tag index : Nat) : IO Mutex.Start := do
  let some (.live t q) := r.tasks.read i | bad s!"missing task {i}"
  unless t == tag && q.data.next == index do bad s!"task {i} tag {t} index {q.data.next}"
  return q

private def steps (m : Mutex.Machine) (r : Mutex.Table)
    (ds : List (Nat × Bool)) (label : String) : IO Mutex.Table := do
  let some (.running u) := execute m (.running r) ds | bad label
  return u

private def absolute (p : Schema.Program) (a : HostBox.Request emptyObs) :=
  Constructor.machine p a.budget a.oracle (Offset.shift a.next (Clock.checkedTail p (Offset.origin a) root.budget))

def main (paths : List String) : IO Unit := do
  let [file] := paths.filter (·.endsWith "echo.json") | bad "input"
  let bs := (← IO.FS.readBinFile file).data.toList
  let a := HostReserve.VC.actual {root with next := 17,fuel := 41,input := fun _ => some 7}
    (fun i => i == 17 || i == 18) (fun n site => inputsAt (if n == 2 then 1 else 123) n site)
  let some (p,s) := Clock.setup bs a | bad "shifted setup"
  unless s.initial.data.next == 17 && s.launch.data.next == 19 do bad "setup indices"
  let relative := Offset.origin a
  unless relative.oracle 0 && relative.oracle 1 && !relative.oracle 2 do bad "oracle indices"
  let wide := Entry.recap a 128
  let m := absolute p wide
  let start ← steps m (Clock.pool s.initial) (List.replicate 7 (1,false)) "constructors"
  let q ← live start 1 10 19
  unless q.ctrl.ticks == 57 do bad "first clock"
  let .fault .invalid := (Clock.checkedMachine p wide root.budget).dispatch q |
    bad "unshifted dispatch"
  let .fault .invalid := (Offset.shift 20 m).dispatch q | bad "out of domain"
  for n in [57,58,59,60,61] do
    for yes in [true,false] do
      let some (.fault .limit) := execute (absolute p (Entry.recap a n)) (.running start) [(1,yes)] |
        bad s!"short clock {n}"
  let denied ← steps m start [(1,false),(1,false)] "refusal conversion"
  let _ ← live denied 1 10 19
  unless denied.tasks.next == 2 do bad "refused worker"
  let accepted ← steps m start [(1,true),(1,false),(1,false),(1,true)] "repeat"
  let parent ← live accepted 1 10 19
  unless parent.ctrl.ticks == 84 && accepted.tasks.next == 4 do bad "second clock"
  let _ ← live accepted 2 14 19
  let _ ← live accepted 3 14 19
  let counted ← steps m accepted [(2,false),(3,false),(2,false),(3,false)] "worker turns"
  let _ ← live counted 2 14 19
  let _ ← live counted 3 14 19
  unless Tasks.Selection.readCell counted 2 .atomic 3 == some (EchoCounter.word 2) &&
    Tasks.Selection.readCell counted 1 .mutex 2 == some (EchoLock.stats 0 0) do bad "shared values"
  IO.println ("Echo offset 17 checked two launches and two counter increments at index 19. " ++
    "Retained 10 clock faults, two invalid dispatches and a refused spawn.")
