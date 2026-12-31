import HostTypedBridgeRows
import HostFlowDynamicAutomaticReplay

/-! Run the original generator first, including its static checks and
    all pre-existing execution routes. Keep the exact packet. Filter
    only the remaining indices that pass the additional call rule. -/
namespace Makoto.S1.HostLive.StaticFlow.Dynamic.Declared.Split.Plan.Fanout
open Schema Raw Full Raw.Full.Goal Machine.VC Sequence
open CellStep.Constructor.Entry.Dispatch.Rules.Levels
open Coverage (Drivers)
open Coverage.Transcript (Row)
open Coverage.Transcript.ServiceRows Discharged Binding QuestionText
set_option autoImplicit false
set_option maxHeartbeats 6200000
set_option maxRecDepth 8192

def candidates (p : Schema.Program) := (slotsOf p).filter (leaf p)

def left (p : Schema.Program) (fuel : Nat) :=
  residual p (fun _ => candidates p) fuel

def check (bs : List UInt8) (depth budget fuel : Nat) := do
  let (p,t,ids) ← Generated.Automatic.check bs depth budget
  return (p,t,left p fuel ids)

variable {p : Schema.Program} {t : Packet} {bs base : List UInt8}
    {ids openIds : List Nat} {depth budget fuel : Nat}
    {profile : String} {rows : List (List UInt8)}

theorem accepted : check bs depth budget fuel = some (p,t,openIds) ↔
    ∃ ids, Generated.Automatic.check bs depth budget = some (p,t,ids) ∧
      left p fuel ids = openIds := by
  simp only [check,Option.bind_eq_bind,Option.bind_eq_some_iff,Prod.exists,
    Option.pure_def,Option.some.injEq,Prod.mk.injEq]
  constructor
  · rintro ⟨_,_,ids,hit,rfl,rfl,rfl⟩
    exact ⟨_,hit,rfl⟩
  rintro ⟨ids,hit,rfl⟩
  exact ⟨_,_,_,hit,rfl,rfl,rfl⟩

theorem preserved (ok : Generated.Automatic.check bs depth budget = some (p,t,[]))
    (fuel : Nat) : check bs depth budget fuel = some (p,t,[]) :=
  accepted.mpr ⟨_,ok,rfl⟩

theorem omitted {i : Nat} : i ∈ left p fuel ids ↔ i ∈ ids ∧ accepts p i (candidates p) fuel = false := by
  simp [left,residual]

theorem source (ok : check bs depth budget fuel = some (p,t,openIds)) :
    (∀ q, Raw.Represents bs q ↔ q = p) ∧ generate p = some t ∧
    (∃ m, Raw.Full.Goal.Follows p m) ∧
    (Generated.AllGoals p t ↔ Discharged.Valid p t) ∧
    (Generated.AllGoals p t → ∀ drivers, Pending p openIds drivers ↔
      Coverage.Transcript.Obligations p drivers ∧ Coverage.Transcript.Certified bs p drivers) := by
  obtain ⟨ids,prior,rfl⟩ := accepted.mp ok
  obtain ⟨same,gen,model,valid,bridge⟩ := Generated.Automatic.source prior
  have decl := declared (Generated.Automatic.accepted.mp prior).2.2.2
  refine ⟨same,gen,model,valid,?_⟩
  intro goals drivers
  exact (reduced (fun _ => candidates p) decl (valid.mp goals)).symm.trans (bridge goals drivers)

theorem correct (ok : check bs depth budget fuel = some (p,t,[]))
    (goals : Generated.AllGoals p t) (drivers : Drivers) :
    Coverage.Transcript.Certified bs p drivers :=
  (((source ok).2.2.2.2 goals drivers).mp (Plan.empty p drivers)).2

theorem receipts (ok : Generated.Automatic.replay bs profile base rows depth budget = some (p,t,ids))
    (noneLeft : left p fuel ids = []) (drivers : Drivers) :
    Coverage.Transcript.Certified bs p drivers :=
  correct (accepted.mpr ⟨_,(Generated.Automatic.rechecked.mp ok).1,noneLeft⟩)
    (Generated.Automatic.independent ok).2.2.2.1 drivers

#print axioms accepted
#print axioms preserved
#print axioms omitted
#print axioms source
#print axioms correct
#print axioms receipts
end Makoto.S1.HostLive.StaticFlow.Dynamic.Declared.Split.Plan.Fanout
