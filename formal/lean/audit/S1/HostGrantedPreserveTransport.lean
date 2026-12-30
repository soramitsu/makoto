import HostGrantedPreserveLocal
import HostGrantedFamilySource
import HostIssuedPairSystem

/-! Remove the allocation offset at the original handoff. Retaping
    may change host answers, so transport dispatch on the retaped
    frame instead of asserting equality of the two drivers. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Projected.Grant.Family
open Schema Raw.Full Raw.Full.Goal Raw.Full.SharedHeap.Schedule.Lifetime
open HostReserve.VC.Package.Echo.Parent (emptyObs root grant)
open Raw.Full.SharedHeap.Schedule
set_option autoImplicit false
set_option maxHeartbeats 4900000
set_option maxRecDepth 8192

variable {i j h k extra : Nat} {side : Bool} {jobs : List Nat} {r t u : Mutex.Table}
    {q w : Mutex.Start} {m : Mutex.Machine} {o : Heap.Oracle}

open Coverage.Transcript.Startup
open HostLive.StaticFlow.Dynamic.Declared.Split.Plan
open Reader.Limit.Decision.FirstWrap.Counter.Capacity.Polling
open Shutdown.Joint

variable {p : Schema.Program} {service : HostBox.Request emptyObs} {worker caller : Raw.Budget}
    {minimum slice level : Nat} {pick : Profiles.Policy}


theorem zero (m : Mutex.Machine) : Offset.shift 0 m = m := by
  have same (x : Mutex.Start) : Offset.add 0 x = x := by simp [Offset.add]
  have id : Offset.add (obs := emptyObs) 0 = fun q => q := funext same
  have act (op : Mutex.Act) : Tasks.Transport.action (Offset.add 0) op = op := by
    rw [id]
    cases op <;> first | rfl | skip
    rename_i z
    cases z <;> rfl
  have dispatch : (Offset.shift 0 m).dispatch = m.dispatch := by
    funext q
    simp only [Offset.shift,Nat.zero_le,if_true,act]
    rfl
  exact congrArg (fun d => Tasks.Machine.mk d m.wrap) dispatch

def Valid (p : Schema.Program) (q : Mutex.Start) (act : Mutex.Act) :=
  Rounds.BirthAction p q act ∧ Mutex.Accept.Continuous.Duration.IssuedPair.Supplies act

theorem observed (m : Mutex.Machine) (q : Mutex.Start)
    (before : Valid p (Observation.node emptyObs q)
      ((Constructor.machine p caller o m).dispatch (Observation.node emptyObs q))) :
    Valid p q ((Constructor.machine p caller o (Observation.lift emptyObs m)).dispatch q) := by
  have mk : make p caller (Observation.node emptyObs q) = make p caller q := rfl
  have wr : wrapper p caller (Observation.node emptyObs q) = wrapper p caller q := rfl
  simp only [Constructor.machine,Constructor.driver,Constructor.fallback,mk,wr,
    Observation.lift] at before ⊢
  split
  · exact ⟨trivial,trivial⟩
  rename_i no
  split
  · exact ⟨trivial,trivial⟩
  rename_i noWrap
  simp only [no,noWrap] at before
  generalize m.dispatch (Observation.node emptyObs q) = op at before ⊢
  cases op <;> exact before

abbrev raw (p : Schema.Program) (pick : Profiles.Policy) (minimum slice : Nat) (o : Heap.Oracle) :=
  Workers.Frames.system p (Reader.Limit.Decision.FirstWrap.Counter.Both.fromPolicy pick root) root.budget.depth minimum slice
    Raw.EchoBudget.worker root.budget o

theorem original (q : Mutex.Start) :
    Valid p q ((raw p pick minimum slice o).dispatch q) :=
  ⟨(Workers.Frames.birth (Shutdown.Joint.issued q)).2,Wrappers.system q⟩

theorem action (q : Mutex.Start) :
    Valid p q ((system p pick minimum slice o).dispatch q) := by
  change Valid p q ((Constructor.machine p root.budget o (Offset.shift 0
    (Observation.lift emptyObs (Interrupt.serviceAt p (Reader.Limit.Decision.FirstWrap.Counter.Both.fromPolicy pick root)
      root.budget.depth minimum slice Raw.EchoBudget.worker)))).dispatch q)
  rw [zero]
  apply observed
  simp only [Interrupt.serviceAt,Interrupt.through]
  exact original _

theorem issues : Issues p (system p pick minimum slice o) := fun q => (action q).1

theorem launched : Launched (system p pick minimum slice o) := by
  intro q tag c k h
  have ok := (action (p := p) (pick := pick) (minimum := minimum) (slice := slice) (o := o) q).2
  rw [h] at ok
  exact ok

#print axioms zero
#print axioms observed
#print axioms original
#print axioms action
#print axioms issues
#print axioms launched
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Projected.Grant.Family
