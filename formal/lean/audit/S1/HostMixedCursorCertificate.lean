import HostMixedCursorRuntime
import HostMixedPending

/-! No initial cursor is exceptional. This includes callers outside
    the listener transcript. Keep every previously required tape,
    allocation stream and post-fork obligation at the common origin. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup.Offset
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192

variable {p : Schema.Program} {f g : Func} {i j n : Nat} {edge : Link}
    {bs : List UInt8} {b : Raw.Budget} {obs : Machine.Obs}


variable {k : Nat} {o : Heap.Oracle} {s : HostBox.Memory obs}
  {stmt : StmtKind} {c : Raw.Config Raw.Window}

open HostReserve.VC (actual)
variable {base : Drivers} {x : HostReserve.VC.Input} {rs : Machine.Tape obs}
    {worker : Raw.Budget} {minimum extra : Nat} {pick : Profiles.Policy}

theorem recordAt (hit : Recorded bs p obs x rs) (k : Nat) :
    Recorded bs p obs {x with next := k} rs := by
  cases hit with
  | matchTape _ n i read same => exact .matchTape k n i read same

def OutsideAtZero (bs : List UInt8) (p : Schema.Program) (base : Drivers) : Prop :=
  ∀ a, Awake a → a.next = 0 → ∀ obs tape, ¬ Recorded bs p obs a tape → ∀ o,
    let req := actual a o tape
    Runtime p req (base obs a) (Dispatch.read bs req)

theorem unmatchedAt : Unmatched bs p (relative base) ↔ OutsideAtZero bs p base := by
  constructor
  · intro all x active zero obs rs missed o
    have h := (runtimeAt bs p (actual x o rs) (base obs {x with next := 0})).mp
      (all x active obs rs missed o)
    have same : origin (actual x o rs) = actual x o rs := by simp [origin,actual,zero]
    have orig : {x with next := 0} = x := by rw [← zero]
    rw [same,orig] at h
    exact h
  intro outside x active obs rs missed o
  have again : ¬ Recorded bs p obs {x with next := 0} rs :=
    fun present => missed (recordAt present x.next)
  apply (runtimeAt bs p (actual x o rs) (base obs {x with next := 0})).mpr
  exact outside {x with next := 0} active rfl obs rs again (rebaseOracle x.next o)

theorem scheduleAtZero (ok : echo bs = some p) (ready : check p = true)
    (valid : HostReserve.VC.Package.Echo.Entrants.check p = true) (room : 57 ≤ minimum)
    (size : 5 ≤ extra+1) (prior : Drivers) (steps : Nat) :
    let base := Profiles.install pick p minimum worker (.renewable extra) prior
    Certified bs p (relative base) ↔
      (Renewed pick bs p minimum (extra+1) worker ∧ Pending pick bs p base steps) ∧
      OutsideAtZero bs p base :=
  (schedule ok ready valid room size prior steps).trans (and_congr Iff.rfl unmatchedAt)

theorem existence (ok : echo bs = some p) (ready : check p = true) :
    (∃ drivers, Certified bs p drivers) ↔ ∃ base, AtZero bs p base := by
  constructor
  · rintro ⟨drivers,cert⟩
    obtain ⟨m,eqs⟩ := cert.2.1
    obtain ⟨dec,_,entry⟩ := Transcript.checked ok
    refine ⟨drivers,?_⟩
    intro a active _ obs rs o
    cases slot : p.fns[10]? with
    | none => simp [entryShape,slot] at entry
    | some fn =>
      obtain ⟨_,_,_,out,_⟩ := shape entry slot
      exact (dispatch (M := m) dec ready slot out active _).mp
        (requests entry (cert.2.2 m eqs).2 fn slot a active obs rs o)
  rintro ⟨base,zero⟩
  exact ⟨relative base,(absolute ok ready base).mpr zero⟩


#print axioms recordAt
#print axioms unmatchedAt
#print axioms scheduleAtZero
#print axioms existence
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup.Offset
