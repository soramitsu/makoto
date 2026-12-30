import HostMixedShallowCases

/-! All active unrecorded entries now reduce to obligations after
    issuing the first mutex, with an explicit depth-two frame test.
    The retry and later scheduler obligations are retained. -/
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

open HostReserve.VC (actual)
open Offset Offset.Ceiling
variable {base : Drivers}

def Cases (bs : List UInt8) (p : Schema.Program) (base : Drivers) : Prop :=
  ∀ a, Awake a → a.next = 0 → ∀ obs tape, ¬ Recorded bs p obs a tape → ∀ o,
    tasks p (actual a o tape) (base obs a)

theorem outside (source : echo bs = some p) (ok : checked p = true) :
    OutsideAtZero bs p base ↔ Cases bs p base :=
  ⟨fun h a live zero obs tape miss o =>
    (active source ok live.1 live.2.1 live.2.2.1 _).mp (h a live zero obs tape miss o),
   fun h a live zero obs tape miss o =>
    (active source ok live.1 live.2.1 live.2.2.1 _).mpr (h a live zero obs tape miss o)⟩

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
  obtain ⟨_,_,seen,_⟩ := Receipts.Listener.checked ok
  have test := (Bool.and_eq_true_iff.mp (required (facts accepted).1).2.2).1
  have first := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp
    (Bool.and_eq_true_iff.mp test).1).1).1
  have start := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp first).1).2
  exact (retryCertificate seen start room paid pick worker prior).trans
    (and_congr Iff.rfl (outside seen accepted))

#print axioms outside
#print axioms certified
end Shallow
end Decision
end Limit
end Reader
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
