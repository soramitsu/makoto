import HostTaskSegmentInspect

/-! The family of finite tests is exact for unbounded safety.
    The invariant pairs successful tests at every depth with a path
    from the original table. No single depth replaces that premise. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Listener.Segments
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192

variable {p : Schema.Program} {f g : Func} {i j n : Nat}
    {bs : List UInt8} {b : Raw.Budget} {obs : Machine.Obs}


open Mutex (Start generic)
open Mutex.Accept
open Mutex.Accept.Continuous.Duration
open Constructor.Entry.Dispatch.Rules.Levels
open HostReserve.VC.Package.Echo.Parent (emptyObs root grant)
open Rounds (Log freshPool)
open Coverage.Transcript.Startup.Offset.Alone (Safe)
variable {q v : Start} {r t u : Mutex.Table} {xs ys : Events}
    {tag : Nat} {act : Mutex.Act}
    {m : Mutex.Machine} {o : Heap.Oracle}

open Mutex.Accept.Continuous.Signal (Origins select selected)
open Tasks.Selection (readCell_iff resultAt_iff)
open Rounds (lockAnswer)

variable {good : Mutex.Table → Bool}

def Checked (p : Schema.Program) (b : Raw.Budget) (m : Mutex.Machine)
    (good : Mutex.Table → Bool) (r : Mutex.Table) :=
  ∀ depth, inspect p b m good depth r = true

theorem lifted (origin : Origins p b m) (law : ListenerRules p b m)
    (model : Inspects m good) (one : Single u) (prior : Log m u xs r)
    (all : Checked p b m good r) (hit : t ∈ tables p b m (room b r) r) :
    Ready m (fun s => (∃ es, Log m u es s) ∧ Checked p b m good s) t := by
  obtain ⟨_,run,rows⟩ := toTables origin law one prior hit
  rw [renewAll origin]
  have now := all 0
  rw [inspect] at now
  refine ⟨(model t rows).mp (List.all_eq_true.mp now t hit),?_⟩
  intro s chosen
  obtain ⟨g,q,live,fire⟩ := (parentChosen origin).mp chosen
  refine ⟨⟨_,run.record live fire⟩,?_⟩
  intro n
  have later := all (n+1)
  rw [inspect] at later
  have sub := (Bool.and_eq_true_iff.mp (List.all_eq_true.mp later t hit)).2
  exact List.all_eq_true.mp sub s chosen

theorem everyDepth (origin : Origins p b m) (law : ListenerRules p b m)
    (model : Inspects m good) (one : Single r) :
    Coverage.Transcript.Startup.Offset.Alone.Safe m (.running r) ↔ Checked p b m good r := by
  rw [listRule origin law one]
  constructor
  · rintro ⟨keep,start,inv⟩
    exact testEach origin law model one .start inv start
  intro all
  refine ⟨fun t => (∃ es, Log m r es t) ∧ Checked p b m good t,⟨⟨[],.start⟩,all⟩,?_⟩
  rintro u ⟨⟨_,path⟩,tests⟩ t hit
  exact lifted origin law model one path tests hit


#print axioms lifted
#print axioms everyDepth
end Makoto.S1.HostLive.StaticFlow.CellStep.Listener.Segments
