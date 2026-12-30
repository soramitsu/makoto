import HostTypedExecutable

/-! The statement uses the decoded executable and its regenerated
    public claims. It quantifies over reference schedulers after the
    proof search is finished. Neither a pending task proof nor an
    interpretation of the specification functions is a premise. -/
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

/-- Ordinary entries work with every driver. The service case has a
    real launch and admits every supported slice, policy and floor. -/
def EntryCorrect (bs : Bytes) (p : Schema.Program) (ids : List Nat) (fid : Nat) : Prop :=
  (ids = [] ∧ ∀ drivers, Typed.Clock.Package.Main bs p [] drivers fid) ∨
  (ids = [10] ∧ fid = 10 ∧ (∃ s, Typed.Detach.Opening p s) ∧
    ∀ size, 19 ≤ size → ∀ policy floor, Typed.Clock.Package.Main bs p ids
      (relative (Observation.family (reference p policy floor size Raw.EchoBudget.worker))) fid)

theorem executableSource (read : executable bs depth budget n = some (p,t,ids,fid)) :
    (∀ q, Raw.Represents bs q ↔ q = p) ∧ ServiceRows.generate p = some t ∧
    (∃ m, Goal.Follows p m) ∧ p.entry = some fid ∧
    (Generated.AllGoals p t → EntryCorrect bs p ids fid) := by
  obtain ⟨checked,entry,valid,start⟩ := executableIff.mp read
  obtain ⟨same,made,model,_⟩ := correct checked
  have index := (entryChecked checked entry).1
  refine ⟨same,made,model,index,?_⟩
  intro goals
  by_cases empty : ids = []
  · subst ids
    refine .inl ⟨rfl,?_⟩
    intro drivers
    exact Typed.Clock.Package.main
      (Typed.Clock.Package.ordinary (inspected.mp checked).1 goals drivers) index valid
  obtain ⟨only,i,s,_,opening⟩ := launchesChecked checked entry start empty
  refine .inr ⟨only,i,⟨s,opening⟩,?_⟩
  intro size wide policy floor
  have resized : inspect bs depth budget size = some (p,t,ids) :=
    exactSlice.mpr ⟨checked,.inr wide⟩
  exact Typed.Clock.Package.main (serviceTable resized goals policy floor) index valid

/-- A release using other search bounds proves the same obligations
    on the independent read. Only the original Core bytes are shared. -/
theorem independentEntry {q : Schema.Program} {u : Packet} {js : List Nat} {d b k i : Nat}
    (read : executable bs d b k = some (p,t,ids,fid))
    (proof : release bs xf xs yf ys prelude depth budget slice n = some (q,u,js,x,y,i)) :
    q = p ∧ u = t ∧ js = ids ∧ i = fid ∧ Generated.AllGoals p t ∧ EntryCorrect bs p ids fid := by
  obtain ⟨other,goals⟩ := releaseExecutable proof
  obtain ⟨rfl,rfl,rfl,rfl⟩ := determined read other
  exact ⟨rfl,rfl,rfl,rfl,goals,(executableSource read).2.2.2.2 goals⟩

#print axioms executableSource
#print axioms independentEntry
end WindowsPair
end Passage.Frontier.ListenerSteps.Balance
end Reader.Limit.Decision.FirstWrap.Counter.Capacity.Polling.Shutdown.Joint
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
