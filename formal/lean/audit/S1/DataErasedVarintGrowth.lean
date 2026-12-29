import DataErasedVarintPut

/-! At every iteration there is room for the next byte. The offset
    plus the remaining width stays constant. -/
namespace Makoto.S1.Raw.Full.Goal.Erased.Varint.Put
open Schema Little
set_option autoImplicit false
set_option maxHeartbeats 6800000
set_option maxRecDepth 8192
attribute [local instance] wire

def limit (v : Nat → Term) := Little.add (v 1) (size (v 2))
def space (v : Nat → Term) := (limit v).le (.len (v 0))
def total (v : Nat → Term) (k n : Nat) :=
  ((v 1).le (v k)).and ((Little.add (v k) (size (v n))).eq (limit v))
def notZero (v : Nat → Term) (k n : Nat) :=
  Term.bin .or ((v k).eq (v 1)) (.bin .ge (v n) (.int 1))
def sameSize (v : Nat → Term) (i : Nat) := (Term.len (v i)).eq (.len (v 0))
def base (v : Nat → Term) := [Little.word (v 1),space v,total v 6 7,sameSize v 5]
def count (v : Nat → Term) := [(v 17).eq (v 6),(v 18).eq (plus (v 17) 1),(v 19).eq (v 18)]
def endAt (v : Nat → Term) := (v 13).eq (plus (v 6) 1)

structure Space (s r : Bytes) (a k x y : Int) : Prop where
  start : 0 ≤ a
  before : a ≤ k
  length : r.length = s.length
  room : k < r.length
  endAt : k + width y = a + width x

variable {p : Program} {ρ : Valuation} {v : Nat → Term}

theorem enough (facts : ∀ t ∈ base v, t.holds p ρ) :
    Space ((v 0).val p ρ).children ((v 5).val p ρ).children
      ((v 1).val p ρ).num ((v 6).val p ρ).num ((v 2).val p ρ).num ((v 7).val p ρ).num := by
  simp [base,Little.word,Little.unsigned,space,total,sameSize,limit,Little.add,numeric,valSize] at facts
  have positive := bound ((v 7).val p ρ).num
  constructor <;> omega

theorem increment (facts : ∀ t ∈ Fold.domain (v 0) :: base v, t.holds p ρ) :
    (Little.word (plus (v 6) 1)).holds p ρ := by
  obtain ⟨len,prev⟩ := List.forall_mem_cons.mp facts
  obtain ⟨_,_,_,_,_⟩ := enough prev
  simp [Fold.domain] at len
  simp [Little.word,Little.unsigned,plus,Little.add,numeric];omega

def growth (v : Nat → Term) : List Rule :=
  let room := Fold.domain (v 0) :: base v
  let later := more v ++ after v
  let movement := count v ++ after v
  [⟨⟨base v,(v 6).lt (.len (v 5)),[]⟩,by
    intro p ρ _ facts;exact (enough facts).room⟩,
   ⟨⟨room,Little.word (plus (v 6) 1),[]⟩,by
     intro p ρ _ facts;exact increment facts⟩,
   ⟨⟨(v 17).eq (v 6) :: room,Little.word (plus (v 17) 1),[]⟩,by
     intro p ρ _ facts
     obtain ⟨eq,prev⟩ := List.forall_mem_cons.mp facts
     have h := increment prev
     rw [Term.holdsEq] at eq
     simpa [Little.word,Little.unsigned,plus,Little.add,numeric,eq] using h⟩,
   ⟨⟨lenStep v :: (movement ++ base v),total v 19 16,[]⟩,by
     intro p ρ _ facts
     simp only [List.forall_mem_cons,List.forall_mem_append] at facts
     obtain ⟨step,change,prev⟩ := facts
     obtain ⟨_,_,_,_,_⟩ := enough prev
     simp [lenStep,valSize,Little.add,numeric] at step
     simp [movement,count,after,plus,Little.add,numeric] at change
     simp [total,limit,valSize,Little.add,numeric]
     grind only [Image.numInt]⟩,
   ⟨⟨later,notZero v 19 16,[]⟩,by
     intro p ρ _ facts
     obtain ⟨pass,change⟩ := List.forall_mem_append.mp facts
     have h := high pass
     simp [after,quotient,Fold.radix,numeric] at change
     simp [notZero,change.2,change.1];right;omega⟩,
   ⟨⟨endAt v :: (done v ++ base v),(v 13).eq (limit v),[]⟩,by
     intro p ρ _ facts
     simp only [List.forall_mem_cons,List.forall_mem_append] at facts
     obtain ⟨end',low,prev⟩ := facts
     have widthOne : width ((v 7).val p ρ).num = 1 := by rw [width,if_pos (small low).2]
     obtain ⟨_,_,_,_,e⟩ := enough prev
     simp [endAt,plus,Little.add,numeric] at end'
     simp [end',limit,Little.add,valSize,numeric]
     omega⟩,
   ⟨⟨endAt v :: base v,(v 1).lt (v 13),[]⟩,by
     intro p ρ _ facts
     obtain ⟨end',prev⟩ := List.forall_mem_cons.mp facts
     have h := (enough prev).before
     simp [endAt,plus,Little.add,numeric] at end'
     simp [end'];omega⟩]

#print axioms enough
#print axioms increment
#print axioms growth
end Makoto.S1.Raw.Full.Goal.Erased.Varint.Put
