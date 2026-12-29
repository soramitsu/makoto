import DataErasedLittleVerify

/-! Values, first terminating byte and write preservation for the
    variable-width field proved by prost. -/
namespace Makoto.S1.Raw.Full.Goal.Erased.Varint
open Schema Little
set_option autoImplicit false
set_option maxHeartbeats 4200000
set_option maxRecDepth 8192

def atByte (s : Bytes) (a : Int) : Image :=
  if 0 ≤ a ∧ a < s.length then cell s a else .int 0

def low (b : Image) : Image := if 128 ≤ b.num then .int (b.num - 128) else b

def eval (s : Bytes) (a b t : Int) : Int :=
  if b ≤ a then t
  else if a < 0 ∨ s.length < b then t
  else (low (cell s a)).num + 128 * eval s (a+1) b t
termination_by (b-a).toNat
decreasing_by omega

def stop (s : Bytes) (a : Image) (e lim : Int) : Image :=
  if e ≤ a.num then .int (-1)
  else if lim ≤ a.num ∨ a.num < 0 ∨ s.length ≤ a.num then .int (-1)
  else if (cell s a.num).num < 128 then a
  else stop s (.int (a.num+1)) e lim
termination_by (e-a.num).toNat
decreasing_by simp [Image.int]; omega

def Shape (s : Bytes) (a b : Int) : Prop :=
  (((0 ≤ a ∧ a < b) ∧ b ≤ s.length) ∧
    (∀ j : Int, a ≤ j ∧ j < b-1 → 128 ≤ (cell s j).num)) ∧
    (cell s (b-1)).num < 128

def Minimal (s : Bytes) (a b : Int) : Prop :=
  b-a = 1 ∨ atByte s (b-1) ≠ .int 0

def Ok (s : Bytes) (a : Image) (e : Int) (canon : Image) : Prop :=
  let k := stop s a e (a.num+10)
  (0 ≤ k.num ∧ eval s a.num (k.num+1) 0 ≤ 18446744073709551615) ∧
    ((canon ≠ .bool true ∨ k = a) ∨ atByte s k.num ≠ .int 0)

variable {s r : Bytes} {a b e lim : Int}

theorem frame {a : Int} (start : 0 ≤ a) (left : b ≤ s.length) (right : b ≤ r.length)
    (eq : ∀ i, a ≤ i → i < b → cell s i = cell r i) (t : Int) :
    eval s a b t = eval r a b t := by
  by_cases done : b ≤ a
  · rw [eval,if_pos done,eval,if_pos done]
  rw [eval,if_neg done,if_neg (by omega),eval.eq_1 r,if_neg done,if_neg (by omega)]
  rw [eq a (Int.le_refl _) (by omega)]
  rw [frame (a := a+1) (by omega) left right (fun i lo hi => eq i (by omega) hi)]
termination_by (b-a).toNat
decreasing_by omega

theorem stopAt {a : Int} (ok : Shape s a b) (end' : b ≤ e) (limit : b ≤ lim) :
    stop s (.int a) e lim = .int (b-1) := by
  obtain ⟨⟨⟨⟨pos,next⟩,size⟩,earlier⟩,last⟩ := ok
  rw [stop]
  simp only [Image.numInt,if_neg (show ¬e ≤ a by omega),
    if_neg (show ¬(lim ≤ a ∨ a < 0 ∨ s.length ≤ a) by omega)]
  by_cases done : a = b-1
  · rw [done,if_pos last]
  have before := earlier a ⟨by omega,by omega⟩
  rw [if_neg (by omega)]
  exact stopAt ⟨⟨⟨⟨by omega,by omega⟩,size⟩,fun j h => earlier j (by omega)⟩,last⟩ end' limit
termination_by (b-a).toNat
decreasing_by omega

theorem accepts (ok : Shape s a b) (small : Minimal s a b)
    (end' : b ≤ e) (size : b-a ≤ 10) (bound : eval s a b 0 ≤ 18446744073709551615) :
    Ok s (.int a) e (.bool true) := by
  simp only [Ok,Image.numInt,stopAt ok end' (show b ≤ a+10 by omega)]
  obtain ⟨⟨⟨⟨pos,next⟩,_⟩,_⟩,_⟩ := ok
  refine ⟨⟨by omega,by simpa using bound⟩,?_⟩
  rcases small with one|nz
  · exact .inl (.inr (congrArg Image.int (by omega)))
  · exact .inr nz

#print axioms frame
#print axioms stopAt
#print axioms accepts
end Makoto.S1.Raw.Full.Goal.Erased.Varint
