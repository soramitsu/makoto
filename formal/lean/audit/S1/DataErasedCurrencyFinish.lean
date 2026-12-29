import DataErasedCurrencyWhole

/-! The decimal point and exactly two decimal places give the amount
    in minor units. No external lemma is used to connect the predicate
    to the two quotient and remainder operations. -/
namespace Makoto.S1.Raw.Full.Goal.Erased.Currency
open Schema Formatter
open Little (Bytes cell)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 8600000
attribute [local instance] money

structure Formatted (xs : Bytes) (m : Int) : Prop where
  canonical : Canonical xs
  value : amount xs = m

variable {xs ys : Bytes} {k n : Int}

theorem fraction (ok : Whole xs ys k (n/100))
    (first : cell xs (k+1) = .int (48+n%100/10))
    (last : cell xs (k+2) = .int (48+n%100%10)) :
    Digits xs (k+1) xs.length ∧ decode xs (k+1) xs.length = n%100 := by
  have lo := ok.lo
  have len := ok.len
  constructor
  · refine .inr ⟨⟨by omega,by omega⟩,fun i bounds => ?_⟩
    have pair : i = k+1 ∨ i = k+2 := by omega
    rcases pair with rfl | rfl
    · rw [first]
      simp [Digit]
      omega
    · rw [last]
      simp [Digit]
      omega
  · rw [len,decode,if_neg (by omega),if_neg (by omega),show k+3-1 = k+2 by omega,last,
      decode,if_neg (by omega),if_neg (by omega),show k+2-1 = k+1 by omega,first,
      decode,if_pos (Int.le_refl _)]
    simp only [Image.numInt]
    omega

theorem finish (ok : Whole xs ys k (n/100))
    (pos : 0 < n) (fit : n ≤ 340282366920938463463374607431768211455)
    (first : cell xs (k+1) = .int (48+n%100/10))
    (last : cell xs (k+2) = .int (48+n%100%10)) :
    Formatted xs n := by
  obtain ⟨digits,value⟩ := fraction ok first last
  have lo := ok.lo
  have len := ok.len
  have formed : Formed xs := by
    unfold Formed
    rw [ok.run]
    exact ⟨⟨⟨lo,by omega⟩,ok.lead.symm⟩,.inr ⟨⟨⟨ok.dot,by omega⟩,by omega⟩,digits⟩⟩
  have actual : amount xs = n := by
    unfold amount
    rw [ok.run]
    dsimp only
    rw [ok.value,value,if_neg (by omega),if_neg (by omega)]
    omega
  exact ⟨⟨⟨⟨formed,by omega⟩,by omega⟩,by rw [ok.run,len]⟩,actual⟩

def finalFacts (v : Nat → Term) :=
  [large (v 0),Formatter.room (v 0) (v 1),(v 2).eq (divBy (v 0) 100),(v 3).eq (modBy (v 0) 100),
   (v 14).eq (divBy (v 3) 10),(v 15).eq (v 14),(v 16).eq (ascii (v 15)),
   (v 20).eq (modBy (v 3) 10),(v 21).eq (v 20),(v 22).eq (ascii (v 21))] ++ whole v

variable {p : Program} {v : Nat → Term} {ρ : Valuation} {g : Obligation}

theorem formatted (facts : ∀ t ∈ finalFacts v, t.holds p ρ) :
    Formatted ((v 24).val p ρ).children ((v 0).val p ρ).num := by
  obtain ⟨h,rest⟩ := List.forall_mem_append.mp facts
  have ok := retained (v := v) rest
  unfold whole at rest
  obtain ⟨_,data⟩ := List.forall_mem_append.mp rest
  obtain ⟨first,last⟩ := (actual (v := v) data).2
  simp [large,unsigned,Formatter.room,ascii,divBy,modBy,numeric] at h
  obtain ⟨⟨_,hi⟩,⟨pos,_⟩,units,cents,tens,x,a,ones,y,b⟩ := h
  rw [units,Image.numInt] at ok
  rw [a,x,tens,cents,Image.numInt,Image.numInt] at first
  rw [b,y,ones,cents,Image.numInt,Image.numInt] at last
  exact finish ok pos hi first last

def goals (v : Nat → Term) : List Rule :=
  [⟨⟨finalFacts v,Formatter.canonical (v 24),[]⟩,by
      intro p ρ _ facts
      exact result.mpr (formatted facts).canonical⟩,
   ⟨⟨finalFacts v,(Formatter.amount (v 24)).eq (v 0),[v 0]⟩,by
      intro p ρ typed facts
      obtain ⟨i,eq⟩ := typed (v 0) (.head _)
      rw [Term.holdsEq,amountOf,(formatted (v := v) facts).value,eq,Image.numInt]⟩]

def laws (g : Obligation) :=
  let v := Interleaved.Table.Shapes.slot g
  (after g :: identity v ++ goals v).any fun q => q.val.applies g

theorem finalLaw (ok : laws g = true) : g.Valid p := by
  obtain ⟨q,_,yes⟩ := List.any_eq_true.mp ok
  exact Interleaved.Table.Shapes.Pattern.sound q.property yes

def proves (g : Obligation) := Formatter.proved g || counting g || digitsCheck g || laws g

theorem sound (ok : proves g = true) : g.Valid p := by
  simp only [proves,Bool.or_eq_true] at ok
  rcases ok with ((proof|counted)|digit)|law
  · exact Formatter.sound proof
  · exact digitCount counted
  · exact checked digit
  · exact finalLaw law

#print axioms fraction
#print axioms finish
#print axioms formatted
#print axioms finalLaw
#print axioms sound
end Makoto.S1.Raw.Full.Goal.Erased.Currency
