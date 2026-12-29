import HostHeapContracts

/-! A replay route for proofs of the regenerated obligations themselves.
    Each recipe states a sufficient subset of premises and the original
    conclusion. Its kernel proof quantifies over every valuation and
    every meaning. The finite row checker still consumes the entire
    table, in order, including every empty declaration row. -/
namespace Makoto.S1.Raw.Full.Goal.ArrayRecipe
open Schema HostLive
set_option autoImplicit false
set_option maxHeartbeats 3000000

def Given [Meaning] (p : Schema.Program) (ρ : Valuation) (hs : List Term) : Prop :=
  ∀ h ∈ hs, h.holds p ρ

@[simp] theorem givenNil [Meaning] {p : Schema.Program} {ρ : Valuation} :
    Given p ρ [] ↔ True := by simp [Given]

@[simp] theorem givenCons [Meaning] {p : Schema.Program} {ρ : Valuation} {h : Term} {hs : List Term} :
    Given p ρ (h::hs) ↔ h.holds p ρ ∧ Given p ρ hs := by simp [Given]

structure Recipe where
  hyps : List Term
  claim : Term
  proof : ∀ [Meaning] (p : Schema.Program) (ρ : Valuation), Given p ρ hyps → claim.holds p ρ

def replay : Package.Replay Recipe where
  check r g := decide (r.claim = g.claim) && r.hyps.all fun h => decide (h ∈ g.hyps)
  sound := by
    intro _ p r g ok ρ _ hs
    obtain ⟨goal,checked⟩ := Bool.and_eq_true_iff.mp ok
    rw [← of_decide_eq_true goal]
    exact r.proof p ρ fun h mem => hs h (of_decide_eq_true (List.all_eq_true.mp checked h mem))

def verify (bs : Cert.Bytes) (rows : List (List Recipe)) : Option Schema.Program := do
  let fuel := bs.length + 1
  let tree ← jsonAt fuel bs
  guard (Windows.CoreBytes.encode fuel tree = some (packQuick bs))
  let p ← Schema.decode tree
  guard (Calls.accepts handed p && layered p && Package.table replay p rows)
  guard (Machine.VC.NoHostBodies p && HostReserve.Bridge.declarations p)
  return p

theorem certified [Meaning] {bs : Cert.Bytes} {rows : List (List Recipe)} {p : Schema.Program}
    (ok : verify bs rows = some p) :
    (∀ q, Raw.Represents bs q ↔ q = p) ∧
      ∀ next, HostReserve.VC.Package.AllGoals p next ∧ HostReserve.VC.Package.Correct p next := by
  have eq : verify bs rows = do
      let q ← Package.verify replay bs rows
      guard (Machine.VC.NoHostBodies q && HostReserve.Bridge.declarations q)
      return q := by
    simp only [verify,Package.verify,Package.verifyAt,decodeAt,packQuickEq,bind_assoc]
    simp only [Option.bind_eq_bind,Option.bind_some,Option.pure_def]
  rw [eq] at ok
  simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Calls.guarded,Option.pure_def,
    Option.some.injEq,Bool.and_eq_true] at ok
  obtain ⟨q,checked,_,⟨hosts,heap⟩,rfl⟩ := ok
  obtain ⟨unique,correct⟩ := Package.correct checked
  have goals := Machine.VC.Finite.generated hosts correct
  exact ⟨unique,fun _ => ⟨HostReserve.VC.Package.finite heap goals,
    HostReserve.VC.Package.equivalent.mp (HostReserve.VC.Package.finite heap goals)⟩⟩

end Makoto.S1.Raw.Full.Goal.ArrayRecipe
