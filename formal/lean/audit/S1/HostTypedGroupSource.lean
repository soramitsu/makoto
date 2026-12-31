import HostTypedGroupScan
import HostFlowDynamicGenerated
import HostTypedContracts
import DataRankedPackage

/-! Run the unmodified generator over the complete original table.
    Ordering hints contribute no claims or proof assumptions. Every
    public goal and outstanding task duty retains its former meaning. -/
namespace Makoto.S1.HostLive.StaticFlow.Dynamic.Declared.Split.Plan
open Schema Raw Full Raw.Full.Goal
open CellStep.Constructor.Entry.Dispatch.Rules.Levels
open Coverage (Drivers)
open Coverage.Transcript.ServiceRows Discharged Binding QuestionText
open Ukehi
set_option autoImplicit false
set_option maxHeartbeats 5800000
set_option maxRecDepth 8192

namespace Generated.Groups

variable {p : Schema.Program} {t : Packet} {bs : List UInt8} {u : Ranked.LexRank.Groups.Scheme}
    {ids : List Nat} {drivers : Drivers}

def check (bs : List UInt8) (u : Ranked.LexRank.Groups.Scheme) :
    Option (Schema.Program × Packet × List Nat) := do
  let p ← Goal.Subset.readCore bs
  guard (Ranked.LexRank.Groups.check p u)
  let t ← generate p
  guard ((extra t).all (Laws.accepts p))
  let ids ← remaining p
  return (p,t,ids)

theorem accepted : check bs u = some (p,t,ids) ↔
    decodeAll bs = some p ∧ Ranked.LexRank.Groups.check p u = true ∧ generate p = some t ∧
    (extra t).all (Laws.accepts p) = true ∧ remaining p = some ids := by
  simp only [check,Goal.Subset.readExact,Option.bind_eq_bind,Option.bind_eq_some_iff,
    Option.pure_def,Option.some.injEq,Prod.mk.injEq,Static.guarded]
  constructor
  · rintro ⟨_,dec,_,order,_,gen,_,laws,_,left,rfl,rfl,rfl⟩
    exact ⟨dec,order,gen,laws,left⟩
  exact fun ⟨dec,order,gen,laws,left⟩ => ⟨_,dec,(),order,_,gen,(),laws,_,left,rfl,rfl,rfl⟩

theorem source (ok : check bs u = some (p,t,ids)) :
    (∀ q, Raw.Represents bs q ↔ q = p) ∧ generate p = some t ∧
    Goal.Follows p (Ranked.LexRank.Groups.model p u) ∧
    (AllGoals p t ↔ Discharged.Valid p t) ∧
    (AllGoals p t → ∀ drivers, Pending p ids drivers ↔
      Coverage.Transcript.Obligations p drivers ∧ Coverage.Transcript.Certified bs p drivers) := by
  obtain ⟨dec,ranked,gen,laws,left⟩ := accepted.mp ok
  have model := (Ranked.LexRank.Groups.interpreted ranked).1
  have exactGoals : AllGoals p t ↔ Discharged.Valid p t := by
    constructor
    · intro all m eqs
      letI : Meaning := m
      exact Discharged.restore gen (all m eqs) fun g mem =>
        Laws.valid eqs (List.all_eq_true.mp laws g mem)
    intro ordered m eqs g mem
    letI : Meaning := m
    exact publicValid (ordered m eqs) mem
  refine ⟨Raw.uniqueAt dec,gen,model,exactGoals,?_⟩
  intro goals drivers
  rw [routes dec ⟨_,model⟩ (exactGoals.mp goals) left]
  exact ⟨fun all => ⟨all,Coverage.Transcript.correct dec all⟩,And.left⟩

theorem correct (ok : check bs u = some (p,t,[])) (goals : AllGoals p t) (drivers : Drivers) :
    Coverage.Transcript.Certified bs p drivers :=
  (((source ok).2.2.2.2 goals drivers).mp (empty p drivers)).2

theorem ordinary (ok : check bs u = some (p,t,ids)) (regular : Receipts.Regular.permits p = true)
    (goals : AllGoals p t) : Ranked.Correct p ∧ ∀ m, Goal.Follows p m →
      @Cooperative.Network.Typed.Contracts.Correct m p := by
  obtain ⟨_,_,model,valid,_⟩ := source ok
  have proof := valid.mp goals
  have ready := (Receipts.Regular.ready regular).1
  have execution : ∀ m, Goal.Follows p m → @Goal.Package.Correct m p :=
    fun m eqs => by
      letI : Meaning := m
      exact Discharged.rawCorrect ready (proof m eqs)
  exact ⟨⟨⟨_,model⟩,(Ranked.LexRank.Groups.interpreted (accepted.mp ok).2.1).2,
    fun {m} eqs => execution m eqs⟩,fun m eqs =>
      @Cooperative.Network.Typed.Contracts.lift m _ (execution m eqs)⟩

#print axioms accepted
#print axioms source
#print axioms correct
#print axioms ordinary
end Generated.Groups
end Makoto.S1.HostLive.StaticFlow.Dynamic.Declared.Split.Plan
