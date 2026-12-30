import HostFlowDynamicClaim

/-! Replay exactly one canonical witness per regenerated public
    claim. Position is the only association used for proving the
    source propositions. The release identity is a separate check. -/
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

namespace Generated
open NativeProof EvidenceReplay
variable {p : Schema.Program} {t : Packet} {bs raw base : Bytes}
    {ids : List Nat} {drivers : Drivers} {rows : List Bytes} {profile : String}
    {g : Ukehi.Claim} {gs : List Ukehi.Claim}

def rowsPass (p : Schema.Program) (profile : String) (base : Bytes) :
    List Bytes → List Ukehi.Claim → Bool
  | [],[] => true
  | raw :: rs,g :: more =>
      replayClaim p profile base raw g && rowsPass p profile base rs more
  | _,_ => false

theorem rowsValid (yes : rowsPass p profile base rows gs = true) :
    rows.length = gs.length ∧
    (∀ raw ∈ rows, ∃ c, EvidenceRead.read raw = some c ∧
      EvidenceWire.canonical c = some raw ∧ c.profile = profile ∧ c.base = base) ∧
    ∀ m, Raw.Full.Goal.Follows p m → ∀ g ∈ gs, @Ukehi.Claim.valid m p g := by
  induction rows generalizing gs with
  | nil => cases gs <;> simp_all [rowsPass]
  | cons raw rs ih =>
    cases gs with
    | nil => contradiction
    | cons g more =>
      rw [rowsPass,Bool.and_eq_true] at yes
      obtain ⟨same,wire,valid⟩ := ih yes.2
      obtain ⟨first,proof⟩ := claimValidity yes.1
      refine ⟨congrArg Nat.succ same,?_,?_⟩
      · intro r mem
        rcases List.mem_cons.mp mem with rfl|tail
        · exact first
        exact wire r tail
      intro m eqs a mem
      rcases List.mem_cons.mp mem with rfl|tail
      · exact proof m eqs
      exact valid m eqs a tail

def replay (bs : Bytes) (profile : String) (base : Bytes) (rows : List Bytes) :
    Option (Schema.Program × Packet × List Nat) := do
  let (p,t,ids) ← check bs
  guard (rowsPass p profile base rows (published t))
  return (p,t,ids)

theorem rechecked (yes : replay bs profile base rows = some (p,t,ids)) :
    check bs = some (p,t,ids) ∧ rowsPass p profile base rows (published t) = true := by
  simp only [replay,Option.bind_eq_bind,Option.bind_eq_some_iff,Prod.exists,Static.guarded,
    Option.pure_def,Option.some.injEq,Prod.mk.injEq] at yes
  obtain ⟨_,_,_,checked,_,hit,rfl,rfl,rfl⟩ := yes
  exact ⟨checked,hit⟩

theorem independent (yes : replay bs profile base rows = some (p,t,ids)) :
    (∀ q, Raw.Represents bs q ↔ q = p) ∧ generate p = some t ∧
    (∃ m, Raw.Full.Goal.Follows p m) ∧ AllGoals p t ∧
    (∀ drivers, Pending p ids drivers ↔
      Coverage.Transcript.Obligations p drivers ∧ Coverage.Transcript.Certified bs p drivers) := by
  obtain ⟨ok,pass⟩ := rechecked yes
  obtain ⟨unique,gen,model,_,bridge⟩ := source ok
  have goals := (rowsValid pass).2.2
  exact ⟨unique,gen,model,goals,bridge goals⟩

theorem complete (yes : replay bs profile base rows = some (p,t,[])) (drivers : Drivers) :
    Coverage.Transcript.Certified bs p drivers :=
  correct (rechecked yes).1 (independent yes).2.2.2.1 drivers

theorem echo (yes : replay bs profile base rows = some (p,t,[10]))
    (entry : Coverage.Transcript.entryShape p = true) (m : Meaning) :
    @Coverage.Transcript.Parent m p drivers ↔ Coverage.Transcript.Obligations p drivers ∧
      Coverage.Transcript.Certified bs p drivers :=
  listener (rechecked yes).1 (independent yes).2.2.2.1 entry m

#print axioms rowsValid
#print axioms rechecked
#print axioms independent
#print axioms complete
#print axioms echo
end Generated
end Makoto.S1.HostLive.StaticFlow.Dynamic.Declared.Split.Plan
