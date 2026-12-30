import HostFlowDynamicAutomatic
import HostFlowDynamicIndependent

/-! Direct replay against the newly generated table. The positional
    association is checked without an observer. Archive identity and
    release provenance remain separate checks. -/
namespace Makoto.S1.HostLive.StaticFlow.Dynamic.Declared.Split.Plan
open Schema Raw Full Raw.Full.Goal
open CellStep.Constructor.Entry.Dispatch.Rules.Levels
open Coverage (Drivers)
open Coverage.Transcript (Row)
open Coverage.Transcript.ServiceRows Discharged Binding QuestionText
open Ukehi
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 8192

namespace Generated.Automatic
open NativeProof EvidenceReplay
variable {p : Schema.Program} {t : Packet} {bs : List UInt8}
    {ids : List Nat} {drivers : Drivers}
    {v : Ranked.Plan} {a : Nat → Nat} {depth budget : Nat}
variable {profile : String} {base : Bytes} {rows : List Bytes}

def replay (bs : Bytes) (profile : String) (base : Bytes) (rows : List Bytes)
    (depth budget : Nat) : Option (Schema.Program × Packet × List Nat) := do
  let (p,t,ids) ← check bs depth budget
  guard (rowsPass p profile base rows (published t))
  return (p,t,ids)

theorem rechecked : replay bs profile base rows depth budget = some (p,t,ids) ↔
    check bs depth budget = some (p,t,ids) ∧ rowsPass p profile base rows (published t) = true := by
  simp only [replay,Option.bind_eq_bind,Option.bind_eq_some_iff,Prod.exists,Static.guarded,
    Option.pure_def,Option.some.injEq,Prod.mk.injEq]
  constructor
  · rintro ⟨_,_,_,checked,_,hit,rfl,rfl,rfl⟩
    exact ⟨checked,hit⟩
  exact fun ⟨checked,hit⟩ => ⟨_,_,_,checked,(),hit,rfl,rfl,rfl⟩

theorem preserved (ok : Generated.replay bs profile base rows = some (p,t,ids))
    (depth budget : Nat) : replay bs profile base rows depth budget = some (p,t,ids) := by
  obtain ⟨checked,hit⟩ := Generated.rechecked ok
  exact rechecked.mpr ⟨original checked depth budget,hit⟩

theorem independent (ok : replay bs profile base rows depth budget = some (p,t,ids)) :
    (∀ q, Raw.Represents bs q ↔ q = p) ∧ generate p = some t ∧
    (∃ m, Raw.Full.Goal.Follows p m) ∧ AllGoals p t ∧
    (∀ drivers, Pending p ids drivers ↔
      Coverage.Transcript.Obligations p drivers ∧ Coverage.Transcript.Certified bs p drivers) := by
  obtain ⟨checked,pass⟩ := rechecked.mp ok
  obtain ⟨unique,gen,model,_,bridge⟩ := source checked
  have goals := (rowsValid pass).2.2
  exact ⟨unique,gen,model,goals,bridge goals⟩

theorem canonical (ok : replay bs profile base rows depth budget = some (p,t,ids)) :
    rows.length = (published t).length ∧
    ∀ raw ∈ rows, ∃ c, EvidenceRead.read raw = some c ∧
      EvidenceWire.canonical c = some raw ∧ c.profile = profile ∧ c.base = base := by
  obtain ⟨same,wire,_⟩ := rowsValid (rechecked.mp ok).2
  exact ⟨same,wire⟩

theorem complete (ok : replay bs profile base rows depth budget = some (p,t,[]))
    (drivers : Drivers) : Coverage.Transcript.Certified bs p drivers :=
  correct (rechecked.mp ok).1 (independent ok).2.2.2.1 drivers

theorem echo (ok : replay bs profile base rows depth budget = some (p,t,[10]))
    (entry : Coverage.Transcript.entryShape p = true) (m : Meaning) :
    @Coverage.Transcript.Parent m p drivers ↔ Coverage.Transcript.Obligations p drivers ∧
      Coverage.Transcript.Certified bs p drivers := by
  obtain ⟨_,_,⟨model,eqs⟩,_,run⟩ := independent ok
  rw [← run drivers]
  constructor
  · intro safe other _ cursor i mem
    cases List.mem_singleton.mp mem
    exact (Coverage.Transcript.parent entry).mpr
      (Coverage.Transcript.retain (N := other) entry safe) cursor
  intro left
  letI := model
  apply Coverage.Transcript.retain (M := model) entry
  exact (Coverage.Transcript.parent entry).mp fun cursor => left model eqs cursor 10 (by simp)

#print axioms rechecked
#print axioms preserved
#print axioms independent
#print axioms canonical
#print axioms complete
#print axioms echo
end Generated.Automatic
end Makoto.S1.HostLive.StaticFlow.Dynamic.Declared.Split.Plan
