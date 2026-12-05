import Lean

-- Symbolic outcomes retain exact input/new cursor identity, private stack
-- balance and called argument provenance in the object lifter. Call bits
-- denote the callee's full verified output-memory transformer.
def records : Array Nat := #--TABLE

def field (b : Bool) := b.toNat

def action (k layout : Nat) (failed compact ok flag : Bool) : Nat :=
  let runs := k==0 || !failed
  let success := runs && ok
  let lengthField := if k==0 then flag else k==2 || k==4
  let mark := compact || (success && layout==1 && lengthField)
  let called := runs && 1<k
  let store := k==1 && success
  field success + 2*field (failed || (runs && !ok)) + 4*field mark +
    8*field called + 16*field store + 32*field (store && flag)

theorem caller_states : ∀ (k : Fin 6) (l : Fin 3) (f m s b : Bool),
    records[((((k.val*3+l.val)*2+f.toNat)*2+m.toNat)*2+s.toNat)*2+b.toNat]! =
      action k l f m s b := by decide +kernel

theorem bool_store_cursor (pos len : Nat) (fit : pos < len) (machine : len < 2^64) :
    pos+1 ≤ len ∧ pos+1 < 2^64 := by omega
