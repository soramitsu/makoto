import DataErasedCurrencyAppend

/-! From pointwise agreement to equality of slices and preservation
    of the mathematical decimal value across all prefix lengths. -/
namespace Makoto.S1.Raw.Full.Goal.Erased.Currency
open Schema Formatter
open Little (Bytes cell)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 7400000
attribute [local instance] money

variable {xs ys : Bytes} {k : Int}

theorem suffix (size : xs.length = ys.length) (lo : 0 ≤ k)
    (same : Agrees k xs.length xs ys) :
    slice xs k xs.length = slice ys k xs.length := by
  have cut : ∀ z : Bytes, slice z k z.length = z.drop k.toNat := by
    intro z
    simp [slice]
    exact List.take_of_length_le (by simp)
  rw [cut]
  conv => rhs; rw [size,cut]
  apply List.ext_getElem
  · simp [size]
  intro i hx hy
  rw [List.getElem_drop,List.getElem_drop]
  simp only [List.length_drop] at hx hy
  have h := same ((k.toNat+i : Nat) : Int) (by omega) (by omega)
  have pos : 0 ≤ ((k.toNat+i : Nat) : Int) := by omega
  simp only [cell,nth,if_pos pos,Int.toNat_natCast] at h
  simpa [show k.toNat+i < xs.length by omega,show k.toNat+i < ys.length by omega] using h

theorem decodeAgrees {k : Int} (left : k ≤ xs.length) (right : k ≤ ys.length)
    (same : Agrees 0 k xs ys) : decode xs 0 k = decode ys 0 k := by
  conv => lhs; rw [decode]
  conv => rhs; rw [decode]
  by_cases zero : k ≤ 0
  · rw [if_pos zero,if_pos zero]
  rw [if_neg zero,if_neg zero,if_neg (by omega),if_neg (by omega)]
  have less : Agrees 0 (k-1) xs ys := fun i h g => same i h (by omega)
  rw [decodeAgrees (by omega) (by omega) less,same (k-1) (by omega) (by omega)]
termination_by k.toNat
decreasing_by omega

theorem digitsAgree (left : k ≤ xs.length) (same : Agrees 0 k xs ys)
    (yes : Digits ys 0 k) : Digits xs 0 k := by
  rcases yes with e | ⟨⟨lo,_⟩,all⟩
  · exact .inl e
  exact .inr ⟨⟨lo,left⟩,fun i h => by rw [same i h.1 h.2]; exact all i h⟩

def after (g : Obligation) : Rule :=
  let v := Interleaved.Table.Shapes.slot g
  let w := v 6
  let outside := Formatter.agree w (.len (v 7)) (v 7) (v 1)
  let past := plus w 3
  let result := (region (v 23) past).eq (.part (v 1) past (.len (v 23)))
  ⟨⟨outside :: (v 8).eq (v 7) :: sameSize (v 7) (v 1) :: updates v,result,[]⟩,by
    intro p ρ _ facts
    obtain ⟨prior,r⟩ := List.forall_mem_cons.mp facts
    obtain ⟨eq,r⟩ := List.forall_mem_cons.mp r
    obtain ⟨size,rest⟩ := List.forall_mem_cons.mp r
    obtain ⟨lo,_,e⟩ := updated rest
    dsimp +zetaDelta only [outside] at prior
    rw [agreements (fixedSlot g _) (fixedSlot g _).length (fixedSlot g _) (fixedSlot g _)] at prior
    rw [Term.holdsEq.mp eq] at e
    unfold v at lo e size
    simp only [Term.valLen,Image.numInt] at prior
    simp [sameSize] at size
    dsimp +zetaDelta at *
    simp [region,plus,numeric,e]
    apply suffix
    · simp only [change,Subrange.unchanged]
      omega
    · omega
    intro j low hi
    simp only [change,Subrange.unchanged] at hi
    exact (Formatter.keeps lo (by omega) (.inr low)).trans (prior j (by omega) hi)⟩

#print axioms suffix
#print axioms decodeAgrees
#print axioms digitsAgree
end Makoto.S1.Raw.Full.Goal.Erased.Currency
