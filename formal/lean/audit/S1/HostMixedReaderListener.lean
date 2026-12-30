import HostMixedReaderEntry
import HostMixedPrefixAdaptive

/-! Keep the existing recording and limit tests on unrecorded
    listener requests. If neither test recognizes a run, the dispatcher
    starts after the first environment reader for every depth above two.
    At depth two, an unrecognized run retains the original entry check. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192

namespace Reader
variable {p : Schema.Program} {obs : Machine.Obs} {f g : Schema.Func}
    {b u : Raw.Budget} {c z : Raw.Config Raw.Window}
    {s : Machine.Memory obs} {o : Heap.Oracle} {n k : Nat}
    {up : Calls.Nest.Parent} {m : Calls.State}
    {d : Machine.Change obs} {out : Machine.Nest.AnswerOf Raw.Window obs}

open HostReserve.VC (actual)
open Offset Offset.Ceiling

variable {bs : List UInt8} {req : HostBox.Request obs} {base : Drivers}
    {a : HostReserve.VC.Input} {tape : Machine.Tape obs}

def fallback (bs : List UInt8) (p : Schema.Program) (req : HostBox.Request obs)
    (driver : Driver obs) : Prop :=
  if req.budget.depth = 2 then Runtime p req driver (Dispatch.read bs req)
  else ∀ r, Ran p req r → remaining p req driver r

def casesAt (bs : List UInt8) (p : Schema.Program) (base : Drivers)
    (a : HostReserve.VC.Input) (tape : Machine.Tape obs) (o : Heap.Oracle) : Prop :=
  let z := reference a tape a.fuel
  match Entry.Transcript.capture p z with
  | some r =>
    ∀ f c t, Boot p z f c t → jobsAt p a base tape r o a.fuel a.budget.steps f t
  | none =>
    Front.inspect p z = .unknown → fallback bs p (actual a o tape) (base obs a)

theorem exactRequest (source : echo bs = some p) (ready : checks p = true)
    (active : Awake a) :
    Runtime p (actual a o tape) (base obs a) (Dispatch.read bs (actual a o tape)) ↔
      casesAt bs p base a tape o := by
  have dec := (Transcript.checked source).1
  unfold casesAt
  dsimp only
  split
  · rename_i r hit
    simp only [Dispatch.read,EchoLock.decodeExact,dec]
    exact exactJobs (base := base) hit o a.fuel a.budget.steps
  have eq : Runtime p (actual a o tape) (base obs a) (Dispatch.read bs (actual a o tape)) ↔
      fallback bs p (actual a o tape) (base obs a) := by
    unfold fallback
    split
    · exact Iff.rfl
    · rename_i deeper
      have low : 1 < (actual a o tape).budget.depth := active.2.2.1
      exact entry source ready active.1 active.2.1 (by omega) _
  constructor
  · exact fun h _ => eq.mp h
  intro h
  by_cases miss : Front.inspect p (reference a tape a.fuel) = .unknown
  · exact eq.mpr (h miss)
  have limit : (Front.inspect p (reference a tape a.fuel)).covers a.fuel a.fuel :=
    Classical.byContradiction fun cost => miss (Front.unknown.mp cost)
  obtain ⟨site,ticks,run⟩ := Front.entry limit o a.next a.budget.steps
  change Dispatch.start p (actual a o tape) = .ordinary (.rejected .limit site ticks) at run
  simp only [Dispatch.read,EchoLock.decodeExact,dec,run]
  rfl

def Cases (bs : List UInt8) (p : Schema.Program) (base : Drivers) : Prop :=
  ∀ a, Awake a → a.next = 0 → ∀ obs tape, ¬ Recorded bs p obs a tape → ∀ o,
    casesAt bs p base a tape o

theorem outside (source : echo bs = some p) (ready : checks p = true) :
    OutsideAtZero bs p base ↔ Cases bs p base :=
  ⟨fun h a active zero obs tape miss o =>
    (exactRequest source ready active).mp (h a active zero obs tape miss o),
   fun h a active zero obs tape miss o =>
    (exactRequest source ready active).mpr (h a active zero obs tape miss o)⟩

open Answers.Prefix ServiceRows ServiceRows.Discharged.Binding
open QuestionText

theorem listener {observer bytes : List UInt8} {doc : Document} {packet : Packet}
    {ls : List Ukehi.Line} {profile : String} {rows : List (List UInt8)}
    (ok : Receipts.Listener.verify bs observer profile bytes rows = some (doc,p,packet,ls))
    (ready : checks p = true) {minimum extra : Nat} (room : 57 ≤ minimum)
    (paid : 13 ≤ extra+1) (pick : Profiles.Policy) (worker : Raw.Budget) (prior : Drivers) :
    let base := serviceAt pick p minimum extra worker prior
    Certified bs p (relative base) ↔
      (LaterCases pick bs p minimum extra worker ∧ Fallback pick bs p base) ∧
        Cases bs p base := by
  obtain ⟨_,_,seen,_⟩ := Receipts.Listener.checked ok
  have checked := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ready).1).2
  exact (retryCertificate seen checked room paid pick worker prior).trans
    (and_congr Iff.rfl (outside seen ready))

#print axioms exactRequest
#print axioms outside
#print axioms listener
end Reader
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
