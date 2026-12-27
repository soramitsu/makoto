import DataSubsetScalar

/-! Lift an individual obligation checker to all selected entries of an
    original Core. Require a nonempty selection of terminating bodies and
    a model. No execution or proof is required of an omitted body. -/
namespace Makoto.S1.Raw.Full.Goal.Subset
open Schema
set_option autoImplicit false
set_option maxHeartbeats 4000000

def eligible (p : Program) (i : Nat) : Bool :=
  p.fns[i]?.any fun f => f.body.isSome && !f.mayDiverge

def allRows (p : Program) (slots : List Nat) (test : Obligation → Bool) : Bool :=
  slots.all fun i => p.fns[i]?.any fun f => (goals p f).any (·.all test)

theorem discharge {p : Program} [Meaning] {slots : List Nat} {test : Obligation → Bool}
    (sound : ∀ g, test g = true → g.Valid p) (ok : allRows p slots test = true) :
    AllGoals p slots.contains := by
  intro i member f gs slot _ generated g mem
  have rows := List.all_eq_true.mp ok i (List.contains_iff_mem.mp member)
  simp only [slot,generated,Option.any_some] at rows
  exact sound g (List.all_eq_true.mp rows _ mem)

def passes (p : Program) (slots : List Nat) (test : Obligation → Bool) : Bool :=
  !slots.isEmpty && slots.all (eligible p) && Laws.modeled p id &&
    check p slots.contains && allRows p slots test

def readCore (bytes : List UInt8) : Option Program := do
  let tree ← jsonAt (bytes.length+1) bytes
  guard (Windows.CoreBytes.encode (bytes.length+1) tree = some (packQuick bytes))
  Schema.decode tree

theorem readExact (bytes : List UInt8) : readCore bytes = decodeAll bytes := by
  simp only [readCore,decodeAll,decodeAt,packQuickEq]

def verify (bs : List UInt8) (slots : List Nat) (test : Program → Obligation → Bool) : Bool :=
  (readCore bs).any fun p => passes p slots (test p)

def Certified (bs : List UInt8) (slots : List Nat) : Prop :=
  ∃ p, (∀ q, Represents bs q ↔ q = p) ∧ slots ≠ [] ∧
    (∀ i ∈ slots, ∃ f code, p.fns[i]? = some f ∧ f.body = some code ∧ f.mayDiverge = false) ∧
    (∃ m, Follows p m) ∧ ∀ [m : Meaning], Follows p m →
      AllGoals p slots.contains ∧ Correct p slots.contains

theorem certified {bs : List UInt8} {slots : List Nat} {test : Program → Obligation → Bool}
    (sound : ∀ (p : Program) [m : Meaning], Follows p m → ∀ g, test p g = true → g.Valid p)
    (ok : verify bs slots test = true) : Certified bs slots := by
  obtain ⟨p,read,pass⟩ := (Option.any_eq_true ..).mp ok
  rw [readExact] at read
  simp only [passes,Bool.and_eq_true,Bool.not_eq_true'] at pass
  obtain ⟨⟨⟨⟨someSlot,finite⟩,model⟩,checked⟩,rows⟩ := pass
  obtain ⟨rep,existsModel,total⟩ := modeled read checked model
  refine ⟨p,rep,?_,?_,existsModel,?_⟩
  · intro empty
    simp [empty] at someSlot
  · intro i mem
    obtain ⟨f,atIndex,h⟩ := (Option.any_eq_true ..).mp (List.all_eq_true.mp finite i mem)
    simp only [Bool.and_eq_true,Bool.not_eq_true',Option.isSome_iff_exists] at h
    exact ⟨f,_,atIndex,h.1.choose_spec,h.2⟩
  · intro m follows
    have valid := discharge (sound p follows) rows
    exact ⟨valid,total follows valid⟩

theorem Scalar.certified {bs : List UInt8} {slots : List Nat}
    (ok : verify bs slots (fun _ => Scalar.accepts) = true) : Certified bs slots :=
  Subset.certified (fun _ _ _ _ => Scalar.valid) ok

#print axioms discharge
#print axioms certified
#print axioms Scalar.certified
end Makoto.S1.Raw.Full.Goal.Subset
