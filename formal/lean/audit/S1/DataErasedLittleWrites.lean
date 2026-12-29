import DataErasedLittleDigits

/-! The values written at the four successive offsets and the frame
    outside them follow from the update equations of the same output. -/
namespace Makoto.S1.Raw.Full.Goal.Erased.Little
open Schema
set_option autoImplicit false
set_option maxHeartbeats 5600000
set_option maxRecDepth 8192
attribute [local instance] words

variable {xs : Bytes} {i j : Int} {a b c d : Image}

theorem atIndex (pos : 0 ≤ i) (fits : i < xs.length) : cell (replace xs i a) i = a := by
  have small : i.toNat < xs.length := by omega
  simp [cell,nth,replace,pos,small]

theorem other (pos : 0 ≤ i) (seen : 0 ≤ j) (ne : i ≠ j) :
    cell (replace xs i a) j = cell xs j := by
  have dif : i.toNat ≠ j.toNat := by omega
  simp [cell,nth,replace,pos,seen,List.getElem?_set_ne dif]

def change (xs : Bytes) (i : Int) (a b c d : Image) : Bytes :=
  replace (replace (replace (replace xs i a) (i+1) b) (i+2) c) (i+3) d

theorem unchanged (pos : 0 ≤ i) : Wrote xs (change xs i a b c d) i (i+4) := by
  refine ⟨by simp [change],fun k lo _ outside => ?_⟩
  rw [change,other (by omega) lo (by omega),other (by omega) lo (by omega),
    other (by omega) lo (by omega),other pos lo (by omega)]

theorem contents (pos : 0 ≤ i) (fits : i+4 ≤ xs.length) :
    cell (change xs i a b c d) i = a ∧ cell (change xs i a b c d) (i+1) = b ∧
    cell (change xs i a b c d) (i+2) = c ∧ cell (change xs i a b c d) (i+3) = d := by
  unfold change
  refine ⟨?_,?_,?_,?_⟩
  · rw [other (by omega) pos (by omega),other (by omega) pos (by omega),
      other (by omega) pos (by omega),atIndex pos (by omega)]
  · rw [other (by omega) (by omega) (by omega),other (by omega) (by omega) (by omega),
      atIndex (by omega) (by simp only [replacedSize]; omega)]
  · rw [other (by omega) (by omega) (by omega),atIndex (by omega) (by simp only [replacedSize]; omega)]
  · rw [atIndex (by omega) (by simp only [replacedSize]; omega)]

def offsets (v : Nat → Term) :=
  [(v 13).eq (v 1),(v 15).eq (plus (v 1) 1),(v 16).eq (v 15),
    (v 18).eq (plus (v 1) 2),(v 19).eq (v 18),(v 21).eq (plus (v 1) 3),(v 22).eq (v 21)]

def writes4 (v : Nat → Term) := width v ++ updates v ++ offsets v

def cells (v : Nat → Term) :=
  [(get (v 23) (v 1)).eq (v 7),(get (v 23) (plus (v 1) 1)).eq (v 9),
    (get (v 23) (plus (v 1) 2)).eq (v 11),(get (v 23) (plus (v 1) 3)).eq (v 12)]

theorem updated (v : Nat → Term) {p : Program} {ρ : Valuation}
    (facts : ∀ t ∈ writes4 v, t.holds p ρ) :
    0 ≤ ((v 1).val p ρ).num ∧ ((v 1).val p ρ).num+4 ≤ ((v 0).val p ρ).children.length ∧
    ((v 23).val p ρ).children = change ((v 0).val p ρ).children ((v 1).val p ρ).num
      ((v 7).val p ρ) ((v 9).val p ρ) ((v 11).val p ρ) ((v 12).val p ρ) := by
  simp [writes4,width,word,unsigned,room,updates,offsets,store,plus,add,numeric] at facts
  obtain ⟨pos,fits,b,c,d,e,j,k,l,m,n,o,q⟩ := facts
  refine ⟨pos.1,fits,?_⟩
  rw [e,d,c,b,j,l,k,n,m,q,o]
  rfl

def reads (v : Nat → Term) : List Rule :=
  group (writes4 v) (cells v) (by
    intro p ρ facts
    obtain ⟨pos,fits,e⟩ := updated v facts
    simp [cells,e,plus,add,numeric]
    exact contents pos fits)

def endAt (v : Nat → Term) := (v 24).eq (plus (v 1) 4)

def preserved (v : Nat → Term) : Rule :=
  ⟨⟨endAt v :: writes4 v,wrote (v 0) (v 23) (v 1) (v 24),[]⟩,by
    intro p ρ _ facts
    have atEnd := facts _ (.head _)
    obtain ⟨pos,_,e⟩ := updated v (fun t mem => facts t (.tail _ mem))
    simp [endAt,plus,add,numeric] at atEnd
    rw [wroteHolds,e,atEnd]
    exact unchanged pos⟩

#print axioms contents
#print axioms unchanged
#print axioms updated
end Makoto.S1.Raw.Full.Goal.Erased.Little
