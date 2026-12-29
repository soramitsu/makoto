import DataErasedVarintExtend

/-! Interpret both quantified invariants, keeping the frame over the
    original input rather than only the previous iteration. -/
namespace Makoto.S1.Raw.Full.Goal.Erased.Varint.Put
open Schema Little
set_option autoImplicit false
set_option maxHeartbeats 6500000
set_option maxRecDepth 8192
attribute [local instance] wire

def inside (v : Nat → Term) (k : Nat) (j : Term) := ((v 1).le j).and (j.lt (v k))

def continuation (v : Nat → Term) (n k : Nat) :=
  let j := Term.var (.bound 1)
  Term.all 1 .MathInt ((inside v k j).imp (ge128 (v n) j))

def outside (v : Nat → Term) (n k : Nat) :=
  let j := Term.var (.bound 3)
  let out := Term.bin .or (j.lt (v 1)) (.bin .ge j (v k))
  let eq := (Little.get (v n) j).eq (Little.get (v 0) j)
  Term.all 3 .MathInt ((j.inside (v n)).imp (out.imp eq))

def Continues (s : Bytes) (a k : Int) : Prop :=
  ∀ i : Int, a ≤ i → i < k → 128 ≤ (cell s i).num
def Outside (s r : Bytes) (a k : Int) : Prop :=
  ∀ i : Int, 0 ≤ i → i < r.length → (i < a ∨ k ≤ i) → cell r i = cell s i

variable {p : Program} {ρ : Valuation} {g : Obligation} {n k : Nat}

theorem continuationIff :
    (continuation (localSlot g) n k).holds p ρ ↔ Continues ((localSlot g n).val p ρ).children
      ((localSlot g 1).val p ρ).num ((localSlot g k).val p ρ).num := by
  simp only [continuation,inside,ge128,Term.holdsAll,Term.imp,Term.holdsImp,Term.holdsAnd,
    Term.holdsLe,Term.holdsLt,Term.holdsGe,atIndex,Term.valVar,Term.valInt,Valuation.same,Image.numInt,fresh]
  constructor
  · exact fun all i lo hi => all (.int i) .math ⟨lo,hi⟩
  · intro all d fit
    cases fit with
    | @math i => exact fun h => all i h.1 h.2

theorem outsideIff :
    (outside (localSlot g) n k).holds p ρ ↔ Outside ((localSlot g 0).val p ρ).children
      ((localSlot g n).val p ρ).children ((localSlot g 1).val p ρ).num ((localSlot g k).val p ρ).num := by
  have third {j : Nat} {d : Image} :
      (localSlot g j).val p (ρ.with (.bound 3) d) = (localSlot g j).val p ρ := by
    unfold localSlot Interleaved.Table.Shapes.slot
    cases g.binders[j]? <;> rfl
  simp only [outside,Term.inside,Term.holdsAll,Term.imp,Term.holdsImp,Term.holdsAnd,
    Term.holdsLe,Term.holdsLt,Term.holdsOr,Term.holdsGe,Term.holdsEq,Term.valLen,atIndex,
    Term.valVar,Term.valInt,Valuation.same,Image.numInt,third]
  constructor
  · exact fun all i lo hi => all (.int i) .math ⟨lo,hi⟩
  · intro all d fit
    cases fit with
    | @math i => exact fun h => all i h.1 h.2

variable {s r q : Bytes} {a j : Int} {d : Image}

theorem Write.continues (w : Write s r a j d) (before : Continues s a j)
    (digit : 128 ≤ (cell r j).num) : Continues r a (j+1) := by
  intro i lo hi
  by_cases last : i = j
  · exact last ▸ digit
  rw [← w.rest i (Int.le_trans w.start lo) last]
  exact before i lo (by omega)

theorem Write.outside (w : Write s r a j d) (before : Outside q s a j) :
    Outside q r a (j+1) := by
  intro i lo hi out
  have pos := w.before
  rw [← w.rest i lo (by omega)]
  rw [w.same] at hi
  exact before i lo hi (by omega)

def quantified (g : Obligation) : List Rule :=
  let v := localSlot g
  let cont := continuation v 5 6
  let out := outside v 5 6
  [⟨⟨cont :: (count v ++ carried v),continuation v 14 19,[]⟩,by
    intro p ρ _ facts
    simp only [List.forall_mem_cons,List.forall_mem_append] at facts
    obtain ⟨h,after,more⟩ := facts
    have value := (firstDigit more).1
    simp only [carried,List.forall_mem_cons,List.forall_mem_append] at more
    have put := write more.2.2
    have old : (v 9).val p ρ = (v 5).val p ρ := more.2.2 _ (.head _)
    simp [count,plus,Little.add,numeric] at after
    rw [continuationIff] at h ⊢
    rw [after.2.2,after.2.1,after.1,Image.numInt]
    exact put.continues (by rwa [old]) (by rw [value,Image.numInt];omega)⟩,
   ⟨⟨out :: (count v ++ next v),outside v 14 19,[]⟩,by
     intro p ρ _ facts
     simp only [List.forall_mem_cons,List.forall_mem_append] at facts
     obtain ⟨h,after,more⟩ := facts
     have put := write more
     have old : (v 9).val p ρ = (v 5).val p ρ := more _ (.head _)
     simp [count,plus,Little.add,numeric] at after
     rw [outsideIff] at h ⊢
     rw [after.2.2,after.2.1,after.1,Image.numInt]
     exact put.outside (by rwa [old])⟩,
   ⟨⟨out :: endAt v :: final v,wrote (v 0) (v 12) (v 1) (v 13),[]⟩,by
     intro p ρ _ facts
     simp only [List.forall_mem_cons] at facts
     obtain ⟨h,last,more⟩ := facts
     have put := write more
     have old : (v 9).val p ρ = (v 5).val p ρ := more _ (.head _)
     have len := (enough (List.forall_mem_append.mp more).2).length
     simp [endAt,plus,Little.add,numeric] at last
     rw [outsideIff] at h
     rw [holdsWrote,last,Image.numInt]
     exact ⟨by rw [put.same,old,len],put.outside (by rwa [old])⟩⟩]

#print axioms continuationIff
#print axioms outsideIff
#print axioms quantified
end Makoto.S1.Raw.Full.Goal.Erased.Varint.Put
