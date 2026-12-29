import DataErasedVarintGrowth

/-! Before each write the old array is saved for a frame proof.
    The new cell is the continuation byte or the terminal digit. -/
namespace Makoto.S1.Raw.Full.Goal.Erased.Varint.Put
open Schema Little
set_option autoImplicit false
set_option maxHeartbeats 6200000
set_option maxRecDepth 8192
attribute [local instance] wire

def saved (v : Nat → Term) := (v 9).eq (v 5)
def update (v : Nat → Term) (i j n : Nat) :=
  [saved v,(v i).eq (v 6),Little.store (v 5) (v i) (v j) (v n)] ++ base v
def next (v : Nat → Term) := update v 12 13 14
def final (v : Nat → Term) := update v 10 11 12
def carried (v : Nat → Term) := (v 13).eq (plus (v 11) 128) :: (digit v ++ next v)
def endByte (v : Nat → Term) := (v 11).eq (v 7) :: (done v ++ final v)

structure Write (s r : Bytes) (a k : Int) (b : Image) : Prop where
  start : 0 ≤ a
  before : a ≤ k
  room : k < r.length
  same : r.length = s.length
  value : cell r k = b
  rest : ∀ j, 0 ≤ j → j ≠ k → cell s j = cell r j

variable {v : Nat → Term} {p : Program} {ρ : Valuation} {i j n : Nat}

theorem write (facts : ∀ t ∈ update v i j n, t.holds p ρ) :
    Write ((v 9).val p ρ).children ((v n).val p ρ).children
      ((v 1).val p ρ).num ((v 6).val p ρ).num ((v j).val p ρ) := by
  obtain ⟨set,room⟩ := List.forall_mem_append.mp facts
  obtain ⟨pos,lo,_,size,_⟩ := enough room
  simp [saved,Little.store] at set
  rw [set.1,set.2.2,set.2.1]
  change Write _ (replace _ _ _) _ _ _
  refine ⟨pos,lo,?_,Little.replacedSize _ _ _,Little.atIndex (by omega) size,?_⟩
  · rwa [Little.replacedSize]
  intro j start ne
  exact (Little.other (by omega) start (Ne.symm ne)).symm

theorem firstDigit (facts : ∀ t ∈ carried v, t.holds p ρ) :
    cell ((v 14).val p ρ).children ((v 6).val p ρ).num =
      .int (((v 7).val p ρ).num % 128 + 128) ∧
    (v 11).val p ρ = .int (((v 7).val p ρ).num % 128) := by
  simp only [carried,List.forall_mem_cons,List.forall_mem_append] at facts
  obtain ⟨eq,parts,put⟩ := facts
  simp [digit,byteVal,Fold.modulo,Fold.radix,numeric] at parts
  simp [plus,Little.add,numeric,parts.1,parts.2] at eq
  exact ⟨(write put).value.trans eq,parts.1.trans parts.2⟩

theorem lastDigit (facts : ∀ t ∈ endByte v, t.holds p ρ) :
    cell ((v 12).val p ρ).children ((v 6).val p ρ).num = (v 7).val p ρ ∧
    ((v 7).val p ρ).num < 128 := by
  simp only [endByte,List.forall_mem_cons,List.forall_mem_append] at facts
  obtain ⟨eq,small',put⟩ := facts
  exact ⟨(write put).value.trans eq,(small small').2⟩

def extracted (v : Nat → Term) (n : Nat) := lowTerm (Little.get (v n) (v 6))
def strip (v : Nat → Term) (n j : Nat) := (extracted v n).eq (v j)

def digits (v : Nat → Term) : List Rule :=
  [⟨⟨carried v,strip v 14 11,[]⟩,by
    intro p ρ _ facts
    obtain ⟨eq,d⟩ := firstDigit facts
    rw [strip,Term.holdsEq,extracted,lowTermVal,atIndex,eq,d,low,Image.numInt,if_pos (by omega)]
    congr 1;omega⟩,
   ⟨⟨endByte v,strip v 12 7,[]⟩,by
     intro p ρ _ facts
     obtain ⟨eq,d⟩ := lastDigit facts
     rw [strip,Term.holdsEq,extracted,lowTermVal,atIndex,eq,low,if_neg (by omega)]⟩,
   ⟨⟨next v,sameSize v 14,[]⟩,by
     intro p ρ _ facts
     have eq := (write facts).same
     simp only [next,update,List.forall_mem_append,List.forall_mem_cons] at facts
     have same := (enough facts.2).length
     have saved : (v 9).val p ρ = (v 5).val p ρ := facts.1.1
     simp [sameSize,eq,saved,same]⟩]

#print axioms write
#print axioms firstDigit
#print axioms lastDigit
end Makoto.S1.Raw.Full.Goal.Erased.Varint.Put
