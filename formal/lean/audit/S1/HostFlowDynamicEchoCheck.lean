import HostFlowDynamicEcho

/-! Replay Echo's thirteen admitted ordinary functions on the exact
    decoded package. Each counted slot has actual admissible arguments.
    The parent and its two shared-handle bodies remain out of scope. -/
namespace Makoto.S1.HostLive.StaticFlow.Dynamic.Echo
open Schema Raw Full Raw.Full.Goal
open CellStep.Constructor.Entry.Dispatch.Rules.Levels
open Coverage.Transcript.ServiceRows.Discharged.Binding.QuestionText
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 8192

variable {p : Schema.Program} {bs : List UInt8}

def inspect (bs : List UInt8) : Option Schema.Program := do
  let p ← GateRaw.Release.decode bs
  guard (selection p slots && HostReserve.Bridge.declarations p &&
    HostReserve.Bridge.absent p && HostReserve.VC.Package.Echo.Entrants.check p &&
    Receipts.Listener.onProgram p)
  return p

theorem accepted (ok : inspect bs = some p) :
    Raw.decodeAll bs = some p ∧ selection p slots = true ∧
      HostReserve.Bridge.declarations p = true ∧ HostReserve.Bridge.absent p = true ∧
      HostReserve.VC.Package.Echo.Entrants.check p = true ∧
      HostReserve.VC.Package.Echo.inspect bs = some p := by
  simp only [inspect,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
    Option.some.injEq,Calls.guarded,Bool.and_eq_true] at ok
  obtain ⟨_,read,_,⟨⟨⟨⟨tested,decl⟩,free⟩,samples⟩,rest⟩,rfl⟩ := ok
  simp only [GateRaw.Release.decode,Raw.packQuickEq] at read
  exact ⟨read,tested,decl,free,samples,
    (Coverage.Transcript.checked ((Receipts.Listener.exactEcho read).mp rest)).2.1⟩

theorem proved (ok : inspect bs = some p) :
    (∀ q, Raw.Represents bs q ↔ q = p) ∧ (∃ m, Raw.Full.Goal.Follows p m) ∧
    ∀ m, Raw.Full.Goal.Follows p m →
      @Execution m slots p ∧ @Uniform m slots p ∧
      (∀ i, @InhabitedEntry m p i ∧ @Execution m [i] p ↔ i ∈ slots) ∧
        ¬@Execution m [10] p := by
  obtain ⟨_,_,decl,free,samples,seen⟩ := accepted ok
  obtain ⟨same,_,_,existsModel,verify⟩ := HostReserve.VC.Package.Echo.inspected seen
  refine ⟨same,existsModel,?_⟩
  intro m eqs
  letI : Meaning := m
  have boundary := (verify m eqs).2
  have done := execute free boundary
  exact ⟨done,extract done,fun _ => exactSlots boundary decl free samples,listener boundary decl⟩

#print axioms accepted
#print axioms proved
end Makoto.S1.HostLive.StaticFlow.Dynamic.Echo
