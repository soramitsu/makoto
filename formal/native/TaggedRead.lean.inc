import Lean
set_option maxHeartbeats 4000000
def result (optional valid : Bool) (tag : Nat) (ok : Bool) : Nat :=
  let allowed := valid && tag<2
  let empty := allowed && optional && tag==0
  let called := allowed && !empty
  4*valid.toNat + 2*called.toNat + (empty || (called && ok)).toNat
theorem cursor (p stop len : Nat) (h : p<stop ∧ stop≤len ∧ len<2^64) :
    p+1 ≤ stop ∧ p+1 < 2^64 := by omega
def get_taggedRecords : Array Nat := #@0@
theorem get_tagged_states : ∀ (l : Fin 3) (o : Fin 2) (a b tag : Fin 3) (ok : Fin 2),
    get_taggedRecords[(((((l.val*2+o.val)*3+a.val)*3+b.val)*3+tag.val)*2+ok.val)]! =
      result (o.val==1) (a.val==0 && b.val<2) tag.val (ok.val==1) := by decide +kernel

def read_optionRecords : Array Nat := #@1@
theorem read_option_states : ∀ (l : Fin 3) (o : Fin 1) (a b tag : Fin 3) (ok : Fin 2),
    read_optionRecords[(((((l.val*1+o.val)*3+a.val)*3+b.val)*3+tag.val)*2+ok.val)]! =
      result (true) (a.val==0 && b.val<2) tag.val (ok.val==1) := by decide +kernel

def read_resultRecords : Array Nat := #@2@
theorem read_result_states : ∀ (l : Fin 3) (o : Fin 1) (a b tag : Fin 3) (ok : Fin 2),
    read_resultRecords[(((((l.val*1+o.val)*3+a.val)*3+b.val)*3+tag.val)*2+ok.val)]! =
      result (false) (a.val==0 && b.val<2) tag.val (ok.val==1) := by decide +kernel
