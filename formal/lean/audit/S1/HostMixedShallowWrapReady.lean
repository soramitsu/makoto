import HostMixedShallowWrapAdvance

/-! Every active unrecorded run can use the same scheduler resumption
    function after the first allocation. The depth-two frame check,
    scheduler obligations and retry obligations stay explicit. -/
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

namespace Shallow
open HostReserve.VC.Depth (boost)
variable {l t : HostBox.Memory obs} {a : HostBox.Change obs}
    {j : Constructor.Request} {rest : Driver obs}

namespace Wrap
open Offset.Alone
variable {a₀ : Node obs}

def checked (p : Schema.Program) :=
  FirstWrap.checked p && HostReserve.Bridge.declarations p && GateRaw.Drive.bodyless p

theorem facts (ok : checked p = true) :
    Shallow.checked p = true ∧ FirstWrap.checked p = true := by
  simp only [checked,Bool.and_eq_true] at ok
  simp only [Shallow.checked,Bool.and_eq_true]
  exact ⟨⟨⟨(Bool.and_eq_true_iff.mp ok.1.1).1,ok.1.2⟩,ok.2⟩,ok.1.1⟩

theorem active (source : echo bs = some p) (ok : checked p = true)
    (id : req.fid = 10) (args : req.args = []) (depth : 1 < req.budget.depth)
    (d : Driver obs) : Runtime p req d (Dispatch.read bs req) ↔ tasks p req d :=
  (Shallow.active source (facts ok).1 id args depth d).trans (tasksIff (facts ok).2 id d)

open HostReserve.VC (actual)
open Offset Offset.Ceiling
variable {base : Drivers}

def Cases (bs : List UInt8) (p : Schema.Program) (base : Drivers) : Prop :=
  ∀ a, Awake a → a.next = 0 → ∀ obs tape, ¬ Recorded bs p obs a tape → ∀ o,
    tasks p (actual a o tape) (base obs a)

theorem refineCases (ok : FirstWrap.checked p = true) :
    Shallow.Cases bs p base ↔ Cases bs p base :=
  ⟨fun h a live zero obs tape miss o =>
    (tasksIff ok live.1 _).mp (h a live zero obs tape miss o),
   fun h a live zero obs tape miss o =>
    (tasksIff ok live.1 _).mpr (h a live zero obs tape miss o)⟩

open Answers.Prefix ServiceRows ServiceRows.Discharged.Binding
open QuestionText

theorem certified {observer bytes : List UInt8} {doc : Document} {packet : Packet}
    {ls : List Ukehi.Line} {profile : String} {rows : List (List UInt8)}
    (ok : Receipts.Listener.verify bs observer profile bytes rows = some (doc,p,packet,ls))
    (accepted : checked p = true) {minimum extra : Nat} (room : 57 ≤ minimum)
    (paid : 13 ≤ extra+1) (pick : Profiles.Policy) (worker : Raw.Budget) (prior : Drivers) :
    let base := serviceAt pick p minimum extra worker prior
    Certified bs p (relative base) ↔
      (LaterCases pick bs p minimum extra worker ∧ Fallback pick bs p base) ∧
        Cases bs p base := by
  exact (Shallow.certified ok (facts accepted).1 room paid pick worker prior).trans
    (and_congr Iff.rfl (refineCases (facts accepted).2))

#print axioms facts
#print axioms active
#print axioms refineCases
#print axioms certified
end Wrap
end Shallow
end Decision
end Limit
end Reader
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
