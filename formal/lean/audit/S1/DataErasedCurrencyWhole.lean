import DataErasedCurrencyTransfer

/-! The formatter keeps the entire integer prefix across the decimal
    point and two subsequent writes. The remaining three bytes cannot
    extend the initial run of digits. -/
namespace Makoto.S1.Raw.Full.Goal.Erased.Currency
open Schema Formatter
open Little (Bytes cell)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 7600000
attribute [local instance] money

variable {xs ys : Bytes}

theorem prefixCount {k : Int} (ok : Digits xs 0 k) (lo : 0 ≤ k) : count xs k = k := by
  rw [count]
  split
  · omega
  rename_i pos
  rcases ok with e | ⟨⟨_,fits⟩,all⟩
  · omega
  have less : Digits xs 0 (k-1) := .inr ⟨⟨by omega,by omega⟩,fun i h => all i (by omega)⟩
  have prev := prefixCount less (by omega)
  exact if_pos ⟨⟨fits,prev⟩,all (k-1) (by omega)⟩
termination_by k.toNat
decreasing_by omega

theorem followed {k : Int} (ok : Digits xs 0 k) (lo : 0 ≤ k)
    (dot : cell xs k = .int 46) : count xs (k+3) = k := by
  have f := prefixCount ok lo
  have stop : ¬Digit (cell xs k) := by simp [dot,Digit]
  have f1 : count xs (k+1) = k := by
    rw [count,if_neg (by omega),Int.add_sub_cancel,f,if_neg (fun h => stop h.2)]
  have f2 : count xs (k+2) = k := by
    rw [count,if_neg (by omega),show k+2-1 = k+1 by omega,f1,if_neg (by intro h;omega)]
  rw [count,if_neg (by omega),show k+3-1 = k+2 by omega,f2,if_neg (by intro h;omega)]

structure Whole (xs ys : Bytes) (k n : Int) : Prop where
  lo : 1 ≤ k
  len : (xs.length : Int) = k+3
  digits : Digits xs 0 k
  lead : k = 1 ∨ cell xs 0 ≠ .int 48
  same : decode xs 0 k = decode ys 0 k
  value : decode xs 0 k = n
  dot : cell xs k = .int 46

theorem Whole.run {k n : Int} (ok : Whole xs ys k n) : count xs xs.length = k := by
  rw [ok.len]
  exact followed ok.digits (Int.le_trans (by decide) ok.lo) ok.dot

def whole (v : Nat → Term) : List Term :=
  let k := v 6
  let saved := (v 24).eq (fields (v 23) (plus k 3))
  let before := [Formatter.counted (v 4) (v 2),(v 5).eq (v 4),k.eq (v 5),
    (v 9).eq (v 8),(v 8).eq (v 7),
    (digitsIn (v 7) k).and ((Formatter.decimal (v 7) k).eq (v 2)),
    .bin .or (k.eq (.int 1)) (nonzero (v 8))]
  before ++ (saved :: updates v)

variable {p : Program} {ρ : Valuation} {v : Nat → Term}

theorem retained (facts : ∀ t ∈ whole v, t.holds p ρ) :
    Whole ((v 24).val p ρ).children ((v 9).val p ρ).children
      ((v 6).val p ρ).num ((v 2).val p ρ).num := by
  unfold whole at facts
  obtain ⟨earlier,later⟩ := List.forall_mem_append.mp facts
  obtain ⟨dot,_⟩ := actual later
  obtain ⟨captured,writes⟩ := List.forall_mem_cons.mp later
  obtain ⟨lo,fit,eq⟩ := updated writes
  simp [Formatter.counted,hasDigits,valueOf,nonzero] at earlier
  obtain ⟨⟨⟨_,pos⟩,_⟩,a,b,old,stored,⟨good,dec⟩,lead⟩ := earlier
  have one : 1 ≤ ((v 6).val p ρ).num := by rwa [b,a]
  rw [← stored] at good dec
  simp [fields,plus,numeric,eq] at captured
  have len : (((v 24).val p ρ).children.length : Int) = ((v 6).val p ρ).num + 3 := by
    rw [captured]
    simp [slice,change]
    omega
  have keep : Agrees 0 ((v 6).val p ρ).num ((v 24).val p ρ).children ((v 8).val p ρ).children := by
    intro i pos hi
    rw [captured,Image.childrenNode,beforeEnd pos (by omega),Formatter.keeps lo pos (.inl hi)]
  have same := decodeAgrees (by omega) (by omega) keep
  refine ⟨one,len,digitsAgree (by omega) keep good,?_,by rw [old]; exact same,
    same.trans (congrArg Image.num dec),dot⟩
  rcases lead with eq | nz
  · left
    rw [eq,Image.numInt]
  · right
    rw [keep 0 (by omega) (by omega)]
    exact nz

def identity (v : Nat → Term) : List Rule :=
  let s := v 24
  let k := v 6
  let common := whole v
  [⟨⟨common,digitsIn s k,[]⟩,by
      intro p ρ _ facts
      exact hasDigits.mpr (retained facts).digits⟩,
   ⟨⟨common,.bin .or (k.eq (.int 1)) (nonzero s),[k]⟩,by
      intro p ρ typed facts
      obtain ⟨i,eq⟩ := typed k (.head _)
      rcases (retained (v := v) facts).lead with one | nz
      · left
        change k.val p ρ = .int 1
        rw [← one,eq,Image.numInt]
      · exact .inr nz⟩,
   ⟨⟨common,(integer s).eq k,[k]⟩,by
      intro p ρ typed facts
      obtain ⟨i,eq⟩ := typed k (.head _)
      rw [Term.holdsEq,length,(retained (v := v) facts).run,eq,Image.numInt]⟩,
   ⟨⟨common,(Formatter.decimal s k).eq (Formatter.decimal (v 9) k),[]⟩,by
      intro p ρ _ facts
      exact congrArg Image.int (retained facts).same⟩]

#print axioms prefixCount
#print axioms followed
#print axioms Whole.run
#print axioms retained
end Makoto.S1.Raw.Full.Goal.Erased.Currency
