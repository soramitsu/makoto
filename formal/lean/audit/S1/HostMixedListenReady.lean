import HostMixedListenCases

/-! Preserve the depth-two recording and limit checks. For every
    deeper unrecorded tape a funded run starts after the mutex.
    Separate scheduler and retry obligations remain explicit. -/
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

namespace Decision
open EchoParent (FailureSpans listenSite status)
open EchoReceive (putOther numberLive numberFree bitLive bitFree)
variable {x : Second obs} {s₀ : Store} {fd : Int} {i : Nat} {t : Schema.Ty}
    {v : Raw.Full.Value}
variable {q : Plan} {addr : Int} {cap : Nat}
variable {y : Trial obs}

open HostReserve.VC (actual)
open Offset Offset.Ceiling

variable {base : Drivers} {a : HostReserve.VC.Input} {tape : Machine.Tape obs}

def casesAt (bs : List UInt8) (p : Schema.Program) (base : Drivers)
    (a : HostReserve.VC.Input) (tape : Machine.Tape obs) (o : Heap.Oracle) : Prop :=
  let req := actual a o tape
  if req.budget.depth = 2 then Limit.casesAt bs p base a tape o
  else ∀ r, Ran p req r → ∀ x, Parsed p r x → jobs p req (base obs a) r x

def Cases (bs : List UInt8) (p : Schema.Program) (base : Drivers) : Prop :=
  ∀ a, Awake a → a.next = 0 → ∀ obs tape, ¬ Recorded bs p obs a tape → ∀ o,
    casesAt bs p base a tape o

theorem refineRequest (source : echo bs = some p) (ok : verified p = true)
    (active : Awake a) :
    Limit.casesAt bs p base a tape o ↔ casesAt bs p base a tape o := by
  unfold casesAt
  dsimp only
  split
  · exact Iff.rfl
  rename_i other
  have test := (Bool.and_eq_true_iff.mp (required ok).2.2).1
  have first := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp
    (Bool.and_eq_true_iff.mp test).1).1).1
  have low : 1 < (actual a o tape).budget.depth := active.2.2.1
  exact ((Reader.exactRequest source first active).trans
    (Limit.refineRequest source test)).symm.trans
      (deep source ok active.1 active.2.1 (by omega) _)

theorem refineCases (source : echo bs = some p) (ok : verified p = true) :
    Limit.Cases bs p base ↔ Cases bs p base :=
  ⟨fun h a active zero obs tape miss o =>
    (refineRequest source ok active).mp (h a active zero obs tape miss o),
   fun h a active zero obs tape miss o =>
    (refineRequest source ok active).mpr (h a active zero obs tape miss o)⟩

open Answers.Prefix ServiceRows ServiceRows.Discharged.Binding
open QuestionText

theorem certified {observer bytes : List UInt8} {doc : Document} {packet : Packet}
    {ls : List Ukehi.Line} {profile : String} {rows : List (List UInt8)}
    (ok : Receipts.Listener.verify bs observer profile bytes rows = some (doc,p,packet,ls))
    (accepted : verified p = true) {minimum extra : Nat} (room : 57 ≤ minimum)
    (paid : 13 ≤ extra+1) (pick : Profiles.Policy) (worker : Raw.Budget) (prior : Drivers) :
    let base := serviceAt pick p minimum extra worker prior
    Certified bs p (relative base) ↔
      (LaterCases pick bs p minimum extra worker ∧ Fallback pick bs p base) ∧
        Cases bs p base := by
  obtain ⟨_,_,source,_⟩ := Receipts.Listener.checked ok
  exact (Limit.certified ok (required accepted).2.2 room paid pick worker prior).trans
    (and_congr Iff.rfl (refineCases source accepted))

#print axioms refineRequest
#print axioms refineCases
#print axioms certified
end Decision
end Limit
end Reader
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
