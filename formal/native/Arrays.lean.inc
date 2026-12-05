import Lean
set_option maxHeartbeats 4000000
def machineWord (layout : Nat) : List (Option UInt8) := match layout with
--RECORDS

def stride (layout : Nat) := if layout=0 then 9 else if layout=1 then 2 else 1
def sourceWord (layout : Nat) : List (Option UInt8) :=
  let s := stride layout
  (if s>1 then [some 1] ++ List.replicate (s-2) (some 0) else []) ++ [none]

theorem all_records : ∀ l : Fin 3, machineWord l = sourceWord l := by decide +kernel
def byteStream (plan : List (Option UInt8)) (input : List UInt8) : List UInt8 :=
  input.flatMap fun b => plan.map (fun m => m.getD b)
theorem all_record_streams (l : Fin 3) (input : List UInt8) :
    byteStream (machineWord l) input = byteStream (sourceWord l) input := by rw [all_records]

theorem array_guard (pos lim n s : Nat) (hs : s=1 ∨ s=2 ∨ s=9) :
    (pos≤lim ∧ n≤(lim-pos)/s) ↔ pos+n*s≤lim := by
  rcases hs with h|h|h <;> subst s <;> omega

-- In every non-final iteration the signed and unsigned bounds arms converge
-- to an in-bounds record, its payload, a representable cursor and counter.
theorem iteration (pos lim n i s : Nat) (hs : s=1 ∨ s=2 ∨ s=9) (fit : pos+n*s≤lim)
    (hw : lim<2^64) (hi : i<n) :
    let c := pos+i*s
    c+s≤lim ∧ c<c+s ∧ c+s-1<lim ∧ c+s<2^64 ∧ i+1<2^64 ∧ i*s<2^64 := by
  rcases hs with h|h|h <;> subst s <;> dsimp <;> omega

-- The extraction path keeps c-1 modulo 2^64. At c=0 it has the maximum
-- word value. Both additions recover the checked mathematical indexes.
theorem extraction (c s : Int) (hs : s=1 ∨ s=2 ∨ s=9)
    (h : 0≤c ∧ c+s<2^64) :
    (((c-1)%2^64+1)%2^64 = c) ∧ (((c-1)%2^64+s)%2^64 = c+s-1) := by
  rcases hs with h|h|h <;> subst s <;> omega

def encoderRows : Array Nat := #--ENCODER
theorem encoder : ∀ (l : Fin 3) (empty ok failed compact : Bool),
    encoderRows[(((l.val*2+empty.toNat)*2+ok.toNat)*2+failed.toNat)*2+compact.toNat]! =
    (!failed).toNat + 2*(failed || !ok).toNat +
      4*(compact || (!failed && ok && l.val==1 && !empty)).toNat := by decide +kernel
