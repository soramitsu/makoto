import HostMixedWrapAdvance
import HostMixedListenReady

/-! Apply the allocation step to the receipt rule. Retain depth two
    and all previously outstanding recorded or alternative cases. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 5400000
set_option maxRecDepth 8192

namespace Reader.Limit.Decision.FirstWrap
open Offset.Alone
variable {p : Schema.Program} {obs : Machine.Obs} {g : Schema.Func}
    {req : HostBox.Request obs} {r : Sample obs} {x : Second obs}
    {q : Plan} {addr : Int} {cap : Nat} {y : Trial obs} {j : Constructor.Request}

open HostReserve.VC (actual)
open Offset Offset.Ceiling
variable {bs : List UInt8} {base : Drivers} {a : HostReserve.VC.Input}
    {o : Heap.Oracle} {tape : Machine.Tape obs}

theorem deep (source : echo bs = some p) (ok : checked p = true)
    (id : req.fid = 10) (args : req.args = []) (depth : 3 ≤ req.budget.depth)
    (d : Driver obs) :
    Runtime p req d (Dispatch.read bs req) ↔
      ∀ r, Ran p req r → ∀ x, Parsed p r x → jobs p req d r x := by
  rw [Decision.deep source (Bool.and_eq_true_iff.mp ok).1 id args depth]
  exact ⟨fun safe r h x ran => (jobsIff ok id d).mp (safe r h x ran),
    fun safe r h x ran => (jobsIff ok id d).mpr (safe r h x ran)⟩

def casesAt (bs : List UInt8) (p : Schema.Program) (base : Drivers)
    (a : HostReserve.VC.Input) (tape : Machine.Tape obs) (o : Heap.Oracle) : Prop :=
  let req := actual a o tape
  if req.budget.depth = 2 then Limit.casesAt bs p base a tape o
  else ∀ r, Ran p req r → ∀ x, Parsed p r x → jobs p req (base obs a) r x

def Cases (bs : List UInt8) (p : Schema.Program) (base : Drivers) : Prop :=
  ∀ a, Awake a → a.next = 0 → ∀ obs tape, ¬ Recorded bs p obs a tape → ∀ o,
    casesAt bs p base a tape o

theorem refineRequest (ok : checked p = true) (active : Awake a) :
    Decision.casesAt bs p base a tape o ↔ casesAt bs p base a tape o := by
  unfold Decision.casesAt casesAt
  dsimp only
  split
  · exact Iff.rfl
  have id : (actual a o tape).fid = 10 := active.1
  exact ⟨fun safe r h x ran => (jobsIff ok id _).mp (safe r h x ran),
    fun safe r h x ran => (jobsIff ok id _).mpr (safe r h x ran)⟩

theorem refineCases (ok : checked p = true) :
    Decision.Cases bs p base ↔ Cases bs p base :=
  ⟨fun h a active zero obs tape miss o =>
    (refineRequest ok active).mp (h a active zero obs tape miss o),
   fun h a active zero obs tape miss o =>
    (refineRequest ok active).mpr (h a active zero obs tape miss o)⟩

open Answers.Prefix ServiceRows ServiceRows.Discharged.Binding
open QuestionText

theorem certified {observer bytes : List UInt8} {doc : Document} {packet : Packet}
    {ls : List Ukehi.Line} {profile : String} {rows : List (List UInt8)}
    (ok : Receipts.Listener.verify bs observer profile bytes rows = some (doc,p,packet,ls))
    (accepted : checked p = true) {minimum extra : Nat} (room : 57 ≤ minimum)
    (funded : 13 ≤ extra+1) (pick : Profiles.Policy) (worker : Raw.Budget) (prior : Drivers) :
    let base := serviceAt pick p minimum extra worker prior
    Certified bs p (relative base) ↔
      (LaterCases pick bs p minimum extra worker ∧ Fallback pick bs p base) ∧
        Cases bs p base := by
  exact (Decision.certified ok (Bool.and_eq_true_iff.mp accepted).1 room funded pick worker prior).trans
    (and_congr Iff.rfl (refineCases accepted))

#print axioms deep
#print axioms refineRequest
#print axioms refineCases
#print axioms certified
end Reader.Limit.Decision.FirstWrap
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
