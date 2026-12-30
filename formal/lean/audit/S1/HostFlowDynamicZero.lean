import HostFlowDynamicSelected
import HostMixedCursorRuntime

/-! Directly relate the decoded listener task to the zero-based
    runtime. No separate package inspection or observer is needed. -/
namespace Makoto.S1.HostLive.StaticFlow.Dynamic.Declared.Split.Plan.Generated
open Schema Raw.Full Raw.Full.Goal
open CellStep.Constructor.Entry.Dispatch.Rules.Levels
open Coverage Coverage.Transcript Startup Startup.Offset
open Coverage.Transcript.ServiceRows Discharged Binding QuestionText
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 8192

variable {p : Schema.Program} {drivers : Drivers} {bs base : List UInt8} {t : Packet}
    {profile : String} {rows : List (List UInt8)}

theorem zeroBased (ok : Generated.check bs = some (p,t,[10])) (goals : Generated.AllGoals p t)
    (entry : entryShape p = true) (ready : Startup.check p = true) :
    AtZero bs p drivers ↔ Transcript.Certified bs p (relative drivers) := by
  have read := (accepted.mp ok).1
  rw [← everyCursor]
  constructor
  · intro clean
    apply (selected ok goals).mp
    intro m _ next i pending f code slot _ args legal _ input
    cases List.mem_singleton.mp pending
    obtain ⟨_,params,_,_,_,partialFn⟩ := shape entry slot
    have none : args = [] := List.length_eq_zero_iff.mp (by rw [legal.count,params]; rfl)
    subst args
    have tested : @Requests m bs p (relative drivers) := by
      intro g hit a active obs rs o
      obtain ⟨_,_,_,out,_⟩ := shape entry hit
      exact (Startup.dispatch read ready hit out active _).mpr (clean a active obs rs o)
    refine ⟨?_, fun no => by simp [partialFn] at no⟩
    intro b depth obs w fuel
    exact Startup.valid read ready slot rfl rfl depth tested
  intro cert a active obs rs o
  obtain ⟨m,eqs⟩ := cert.2.1
  cases slot : p.fns[10]? with
  | none => simp [entryShape,slot] at entry
  | some f =>
    obtain ⟨_,_,_,out,_⟩ := shape entry slot
    exact (Startup.dispatch (M := m) read ready slot out active _).mp
      (requests entry (cert.2.2 m eqs).2 f slot a active obs rs o)

theorem replayZero (yes : Generated.replay bs profile base rows = some (p,t,[10]))
    (entry : entryShape p = true) (ready : Startup.check p = true) :
    AtZero bs p drivers ↔ Transcript.Certified bs p (relative drivers) :=
  zeroBased (rechecked yes).1 (independent yes).2.2.2.1 entry ready

#print axioms zeroBased
#print axioms replayZero
end Makoto.S1.HostLive.StaticFlow.Dynamic.Declared.Split.Plan.Generated
