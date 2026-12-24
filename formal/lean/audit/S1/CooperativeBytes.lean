import RawPackage
import CooperativeShared

namespace Makoto.S1.Cooperative.Network
set_option autoImplicit false
variable {V C : Type} [DecidableEq V]

theorem cut (P : Nat → V → Prop) (cur : Raw.Cursor C) (p : Schema.Program) (b : Raw.Budget)
    (c : Codes V) (s : System C V) (xs ys : List (Answer V))
    (all : Permitted P cur p b c s (xs ++ ys)) : Permitted P cur p b c s xs := by
  induction xs generalizing s with
  | nil => trivial
  | cons a xs ih =>
    rw [List.cons_append,Permitted] at all
    exact ⟨all.1,ih _ all.2⟩

/-- For every successful raw Core byte projection, every seed and every
    history satisfying the local write conditions, both control forms agree
    at every finite cut. All values in unlocked cells satisfy their indexed
    invariant at that cut, including cuts with a suspended main task. -/
theorem fromBytes (bytes : List UInt8) (p : Schema.Program) (ok : Raw.decode bytes = some p)
    (P : Nat → V → Prop) (b : Raw.Budget) (c : Codes V) (fid : Nat) (seed : Seed)
    (xs : List (Answer V))
    (yes : Permitted P Raw.machine p b c (initial Raw.machine p fid seed) xs) :
    (∀ q, Raw.Represents bytes q ↔ q = p) ∧
    ∀ left right, xs = left ++ right →
      let machine := run Raw.machine p b c (initial Raw.machine p fid seed) left
      let model := run Raw.source p b c (initial Raw.source p fid seed) left
      observe Raw.machine machine = model ∧ Values P machine.pool.cells ∧ Values P model.pool.cells := by
  refine ⟨Raw.unique ok,?_⟩
  intro left right joined
  subst xs
  have eq := fromEntry p b c fid seed left
  have startOK : Values P (initial Raw.machine p fid seed : System Raw.Window V).pool.cells := by
    intro i v found
    contradiction
  have valid := interleavings P _ _ _ _ _ _ startOK (cut P _ _ _ _ _ left right yes)
  exact ⟨eq,valid,by rw [← eq]; exact valid⟩

#print axioms cut
#print axioms fromBytes
end Makoto.S1.Cooperative.Network

