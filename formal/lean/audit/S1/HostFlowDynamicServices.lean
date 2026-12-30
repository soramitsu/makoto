import HostFlowDynamicRecover
import HostFlowDynamicSelection
import HostMixedReceiptServiceSource

/-! The four host execution checks supply the same local obligations
    as the ordinary package proofs. They run independently of the
    published question answers. Reject allocator declarations before
    projecting execution back to the host machine. -/
namespace Makoto.S1.HostLive.StaticFlow.Dynamic
open Schema Raw Full Raw.Full.Goal Machine.VC
open CellStep.Constructor.Entry.Dispatch.Rules.Levels
open Coverage.Transcript.ServiceRows.Discharged.Binding.QuestionText
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 8192

variable {p : Schema.Program} {bs : List UInt8} {route : WindowsContracts.Route}

def service (bs : List UInt8) (route : WindowsContracts.Route) : Option Schema.Program := do
  let p ← GateRaw.Release.decode bs
  guard (Receipts.Services.supported route && HostReserve.Bridge.absent p &&
    Receipts.Services.inspect route p)
  return p

theorem recognises (ok : service bs route = some p) :
    Raw.decodeAll bs = some p ∧ Receipts.Services.supported route = true ∧
      HostReserve.Bridge.absent p = true ∧ Receipts.Services.inspect route p = true := by
  simp only [service,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
    Option.some.injEq,Calls.guarded,Bool.and_eq_true] at ok
  obtain ⟨_,read,_,⟨⟨kind,free⟩,pass⟩,rfl⟩ := ok
  exact ⟨by simpa only [GateRaw.Release.decode,Raw.decodeAll,Raw.decodeAt,Raw.packQuickEq]
    using read,kind,free,pass⟩

theorem serviceExecution (ok : service bs route = some p) :
    (∀ q, Raw.Represents bs q ↔ q = p) ∧ (∃ m, Raw.Full.Goal.Follows p m) ∧
    ∀ m, Raw.Full.Goal.Follows p m →
      @Execution m (slotsOf p) p ∧ @Uniform m (slotsOf p) p ∧
      whole satisfies p (@source m) := by
  obtain ⟨read,kind,free,pass⟩ := recognises ok
  have modeled := (Bool.and_eq_true_iff.mp pass).2
  refine ⟨uniqueAt read,Laws.existsMeaning modeled,?_⟩
  intro m eqs
  letI : Meaning := m
  have proved := Receipts.ServiceSource.execution read kind pass eqs 0
  have run : Execution (slotsOf p) p := recover free proved.2.1
  exact ⟨run,extract run,fun i f code idx body =>
    selectExecution run i (bodyIndex idx body) f code idx body⟩

#print axioms recognises
#print axioms serviceExecution
end Makoto.S1.HostLive.StaticFlow.Dynamic
