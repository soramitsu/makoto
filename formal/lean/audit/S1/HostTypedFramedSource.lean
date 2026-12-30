import HostTypedCarrierControl
import HostTypedExecutableSource
import HostTypedParent

/-! Source-only checking for the parent and worker stores. The same
    program that supplies the task declarations determines the carrier
    table. All hardware-independent bounds on the driver are quantified
    after the program and its entry have been fixed. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 5600000
set_option maxRecDepth 8192

namespace Reader.Limit.Decision.FirstWrap.Counter.Capacity.Polling.Shutdown.Joint
open Mutex.Accept.Continuous
namespace Passage.Frontier.ListenerSteps.Balance
open Offset ServiceRows ServiceRows.Discharged.Binding QuestionText
open HostLive.StaticFlow.Dynamic.Declared.Split.Plan
open Generated
open NativeProof EvidenceReplay Ukehi
open Makoto.S1.Cooperative Makoto.S1.Cooperative.Network

namespace WindowsPair
variable {bs xf yf prelude : Bytes} {xs ys : List Bytes} {p : Schema.Program}
    {depth budget slice n fid : Nat} {t : Packet} {ids : List Nat} {x y : Ofuda.Files.Ledger}

def frames (p : Schema.Program) (t : Packet) (ids : List Nat) : Bool :=
  Carriers.audit p 64 t && (ids.isEmpty || ListenerFrames.check p)

theorem frameInputs (ok : frames p t ids = true) :
    (∀ c ∈ Carriers.rows t, Carriers.Supplied p (Carriers.variables c)) ∧
    (ids = [10] → ListenerFrames.check p = true) := by
  obtain ⟨audit,word⟩ := Bool.and_eq_true_iff.mp ok
  refine ⟨fun c mem => Carriers.supplies (List.all_eq_true.mp audit c mem),?_⟩
  rintro rfl
  simpa using word

def framed (bs : Bytes) (depth budget n : Nat) :
    Option (Schema.Program × Packet × List Nat × Nat) := do
  let (p,t,ids,fid) ← executable bs depth budget n
  guard (frames p t ids)
  return (p,t,ids,fid)

theorem framedIff :
    framed bs depth budget n = some (p,t,ids,fid) ↔
    executable bs depth budget n = some (p,t,ids,fid) ∧ frames p t ids = true := by
  simp only [framed,Option.bind_eq_bind,Option.bind_eq_some_iff,Prod.exists,Static.guarded,
    Option.pure_def,Option.some.injEq,Prod.mk.injEq]
  constructor
  · rintro ⟨_,_,_,_,found,_,extra,rfl,rfl,rfl,rfl⟩
    exact ⟨found,extra⟩
  exact fun ⟨ok,check⟩ => ⟨_,_,_,_,ok,(),check,rfl,rfl,rfl,rfl⟩

def FramesCorrect (bs : Bytes) (p : Schema.Program) (ids : List Nat) (fid : Nat) : Prop :=
  (ids = [] ∧ ∀ drivers, WithFrames bs p [] drivers fid) ∨
  (ids = [10] ∧ fid = 10 ∧ (∃ s, Typed.Detach.Opening p s) ∧
    ∀ size, 19 ≤ size → ∀ policy floor, WithFrames bs p ids
      (relative (Observation.family (reference p policy floor size Raw.EchoBudget.worker))) fid)

theorem framedSource (read : framed bs depth budget n = some (p,t,ids,fid)) :
    (∀ q, Raw.Represents bs q ↔ q = p) ∧ ServiceRows.generate p = some t ∧
    (∃ m, Goal.Follows p m) ∧ p.entry = some fid ∧
    (∀ c ∈ Carriers.rows t, Carriers.Supplied p (Carriers.variables c)) ∧
    (Generated.AllGoals p t → FramesCorrect bs p ids fid) := by
  obtain ⟨entry,ready⟩ := framedIff.mp read
  obtain ⟨supply,words⟩ := frameInputs ready
  obtain ⟨same,made,model,index,prove⟩ := executableSource entry
  refine ⟨same,made,model,index,supply,?_⟩
  intro goals
  rcases prove goals with ⟨none,all⟩ | ⟨only,root,opening,service⟩
  · exact .inl ⟨none,fun d => ⟨⟨all d,Workers.Frames.ordinary (all d)⟩,
      ListenerFrames.noHandoff (all d)⟩⟩
  obtain ⟨safe,code,clear⟩ := serviceFacts (executableIff.mp entry).1 only
  subst fid
  refine .inr ⟨only,rfl,opening,?_⟩
  intro size wide policy floor
  have main := service size wide policy floor
  exact ⟨⟨main,Workers.Frames.mixed code clear safe main⟩,ListenerFrames.mixed (words only) safe main⟩

#print axioms frameInputs
#print axioms framedIff
#print axioms framedSource
end WindowsPair
end Passage.Frontier.ListenerSteps.Balance
end Reader.Limit.Decision.FirstWrap.Counter.Capacity.Polling.Shutdown.Joint
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
