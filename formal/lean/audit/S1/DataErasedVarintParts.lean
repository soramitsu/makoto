import DataErasedVarintFits

/-! Recover both varint shapes from the postconditions after writing
    the value. The key must be preserved through the second write. -/
namespace Makoto.S1.Raw.Full.Goal.Erased.Varint
open Schema Little
set_option autoImplicit false
set_option maxHeartbeats 5500000
set_option maxRecDepth 8192

attribute [local instance] wire

structure Parts (s r : Bytes) (k n : Int) : Prop where
  before : Shape s 0 k
  after : Shape r 0 k
  value : Shape r k n
  eq : ∀ i, 0 ≤ i → i < k → cell s i = cell r i

variable {s r : Bytes} {k n : Int}

theorem preserve (first : Shape s 0 k) (second : Shape r k n)
    (same : Wrote s r k n) : Parts s r k n := by
  obtain ⟨⟨⟨⟨_,next⟩,size⟩,earlier⟩,last⟩ := first
  have room : k ≤ r.length := by rw [same.1];exact size
  have eq : ∀ i, 0 ≤ i → i < k → cell s i = cell r i :=
    fun i lo hi => (same.2 i lo (by omega) (.inl hi)).symm
  refine ⟨⟨⟨⟨⟨by omega,next⟩,size⟩,earlier⟩,last⟩,⟨⟨⟨⟨by omega,next⟩,room⟩,?_⟩,?_⟩,second,eq⟩
  · intro j h
    rw [← eq j (by omega) (by omega)]
    exact earlier j h
  · rw [← eq (k-1) (by omega) (by omega)]
    exact last

theorem Parts.frame (facts : Parts s r k n) : eval s 0 k 0 = eval r 0 k 0 :=
  Varint.frame (by omega) facts.before.1.1.2 facts.after.1.1.2 facts.eq 0

theorem Parts.shortest (facts : Parts s r k n) (good : Minimal s 0 k) : Minimal r 0 k := by
  rcases good with one|nz
  · exact .inl one
  right
  have pos := facts.before.1.1.1.2
  have left := facts.before.1.1.2
  have right := facts.after.1.1.2
  rw [atByte,if_pos (by omega)] at nz ⊢
  rwa [← facts.eq _ (by omega) (by omega)]

def context (v : Nat → Term) :=
  wrote (v 5) (v 10) (v 7) (v 9) :: forms v

theorem contextParts {v : Nat → Term} {p : Program} {ρ : Valuation}
    (facts : ∀ t ∈ context v, t.holds p ρ) :
    Parts ((v 8).val p ρ).children ((v 11).val p ρ).children
      ((v 7).val p ρ).num ((v 13).val p ρ).num := by
  simp [context,holdsWrote,holdsShape,forms,mirrors] at facts
  apply preserve <;> grind only

def frameClaim (v : Nat → Term) :=
  (read0 (v 8) (.int 0) (v 7)).eq (read0 (v 11) (.int 0) (v 7))

def matchesAt (v : Nat → Term) (j : Term) :=
  (Little.get (v 11) j).eq (Little.get (v 8) j)

def ge128 (s j : Term) := Term.bin .ge (Little.get s j) (.int 128)
def lt128 (s b : Term) := (Little.get s (last b)).lt (.int 128)

def keyRules (v : Nat → Term) : List Rule :=
  let endKey := last (v 7)
  [⟨⟨context v,frameClaim v,[]⟩,by
    intro p ρ _ facts
    rw [frameClaim,Term.holdsEq,valRead,valRead]
    exact congrArg Image.int (contextParts facts).frame⟩,
   ⟨⟨context v,matchesAt v endKey,[]⟩,by
     intro p ρ _ facts
     have parts := contextParts facts
     have pos := parts.before.1.1.1.2
     rw [matchesAt,Term.holdsEq,atIndex,atIndex]
     simp only [endKey,last,Term.valBin,Term.valInt,Image.numInt,numeric]
     exact (parts.eq _ (by omega) (by omega)).symm⟩,
   ⟨⟨window v :: context v,matchesAt v (v 14),[]⟩,by
     intro p ρ _ facts
     obtain ⟨h,rest⟩ := List.forall_mem_cons.mp facts
     simp [window,range,last,numeric] at h
     rw [matchesAt,Term.holdsEq,atIndex,atIndex]
     exact ((contextParts rest).eq _ h.1 (by omega)).symm⟩,
   ⟨⟨window v :: context v,ge128 (v 11) (v 14),[]⟩,by
     intro p ρ _ facts
     obtain ⟨h,rest⟩ := List.forall_mem_cons.mp facts
     rw [ge128,Term.holdsGe,atIndex]
     exact (contextParts rest).after.1.2 _ h⟩,
   ⟨⟨context v,lt128 (v 11) (v 7),[]⟩,by
     intro p ρ _ facts
     rw [lt128,Term.holdsLt,atIndex]
     exact (contextParts facts).after.2⟩,
   ⟨⟨context v,lt128 (v 11) (v 13),[]⟩,by
     intro p ρ _ facts
     rw [lt128,Term.holdsLt,atIndex]
     exact (contextParts facts).value.2⟩]

#print axioms preserve
#print axioms contextParts
#print axioms keyRules
end Makoto.S1.Raw.Full.Goal.Erased.Varint
