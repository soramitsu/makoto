import HostMixedReaderPrepared
import HostMixedReaderListener

/-! Retain the receipt checks, all previously recognized recordings
    and the independent prefix guard. At depth three and above each
    remaining ordinary check starts at the actual listener statement. -/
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

namespace Limit
variable {bs : List UInt8} {req : HostBox.Request obs} {r : Sample obs}

open HostReserve.VC (actual)
open Offset Offset.Ceiling

variable {base : Drivers} {a : HostReserve.VC.Input} {tape : Machine.Tape obs}

def casesAt (bs : List UInt8) (p : Schema.Program) (base : Drivers)
    (a : HostReserve.VC.Input) (tape : Machine.Tape obs) (o : Heap.Oracle) : Prop :=
  let z := reference a tape a.fuel
  let req := actual a o tape
  match Entry.Transcript.capture p z with
  | some r =>
    ∀ f c t, Boot p z f c t → jobsAt p a base tape r o a.fuel a.budget.steps f t
  | none =>
    Front.inspect p z = .unknown →
      if req.budget.depth = 2 then Runtime p req (base obs a) (Dispatch.read bs req)
      else ∀ r, Ran p req r → ∀ x, Parsed p r x → remaining p req (base obs a) r x

def Cases (bs : List UInt8) (p : Schema.Program) (base : Drivers) : Prop :=
  ∀ a, Awake a → a.next = 0 → ∀ obs tape, ¬ Recorded bs p obs a tape → ∀ o,
    casesAt bs p base a tape o

theorem refineRequest (source : echo bs = some p) (ok : checks p = true) :
    Reader.casesAt bs p base a tape o ↔ casesAt bs p base a tape o := by
  unfold Reader.casesAt casesAt
  dsimp only
  cases Entry.Transcript.capture p (reference a tape a.fuel)
  case some => exact Iff.rfl
  dsimp only [Reader.fallback]
  by_cases shallow : (actual a o tape).budget.depth = 2
  · simp only [shallow,if_true]
  simp only [shallow,if_false]
  constructor
  · exact fun good miss r h x parsed => (advance h ok parsed _).mp (good miss r h)
  intro later miss r h
  obtain ⟨x,parsed⟩ := total source ok h
  exact (advance h ok parsed _).mpr (later miss r h x parsed)

theorem refineCases (source : echo bs = some p) (ok : checks p = true) :
    Reader.Cases bs p base ↔ Cases bs p base :=
  ⟨fun h a active zero obs tape miss o =>
    (refineRequest source ok).mp (h a active zero obs tape miss o),
   fun h a active zero obs tape miss o =>
    (refineRequest source ok).mpr (h a active zero obs tape miss o)⟩

open Answers.Prefix ServiceRows ServiceRows.Discharged.Binding
open QuestionText

theorem certified {observer bytes : List UInt8} {doc : Document} {packet : Packet}
    {ls : List Ukehi.Line} {profile : String} {rows : List (List UInt8)}
    (ok : Receipts.Listener.verify bs observer profile bytes rows = some (doc,p,packet,ls))
    (accepted : ready p = true) {minimum extra : Nat} (room : 57 ≤ minimum)
    (paid : 13 ≤ extra+1) (pick : Profiles.Policy) (worker : Raw.Budget) (prior : Drivers) :
    let base := serviceAt pick p minimum extra worker prior
    Certified bs p (relative base) ↔
      (LaterCases pick bs p minimum extra worker ∧ Fallback pick bs p base) ∧
        Cases bs p base := by
  obtain ⟨_,_,source,_⟩ := Receipts.Listener.checked ok
  have tested := (Bool.and_eq_true_iff.mp accepted).1
  have first := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp
    (Bool.and_eq_true_iff.mp tested).1).1).1
  exact (Reader.listener ok first room paid pick worker prior).trans
    (and_congr Iff.rfl (refineCases source tested))

#print axioms refineRequest
#print axioms refineCases
#print axioms certified
end Limit
end Reader
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
