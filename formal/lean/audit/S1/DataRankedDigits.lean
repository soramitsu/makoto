import DataRankedRadix

/-! Little-endian digits. The offset advances even at a negative
    width. Past the end every read contributes zero. The equations
    are defined on arbitrary argument lists, using the normal default
    for absent arguments and out-of-bounds indices. -/

namespace Makoto.S1.Raw.Full.Goal.Ranked.Digits
open Schema
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

structure Code where
  base : Int
  modulus : Int

def arg (xs : List Image) (i : Nat) : Image := (xs[i]?).getD .unit

def next (xs : List Image) : List Image :=
  [arg xs 0,.int ((arg xs 1).num+1),.int ((arg xs 2).num-1)]

def get (xs : List Image) : Int :=
  (nth (.int 0) (arg xs 0).children (arg xs 1).num).num

def left (xs : List Image) : Nat :=
  ((arg xs 0).children.length - (arg xs 1).num).toNat

theorem advances (xs : List Image) : left (next xs) =
    ((arg xs 0).children.length - ((arg xs 1).num+1)).toNat := rfl

theorem exhausted (xs : List Image) (out : left xs = 0) : get xs = 0 := by
  unfold left at out
  have hi : (arg xs 0).children.length ≤ (arg xs 1).num.toNat := by omega
  simp [get,nth,show 0 ≤ (arg xs 1).num by omega,List.getElem?_eq_none hi]

def rule (c : Code) : Radix.Rule (List Image) where
  next := next
  stop := fun xs => arg xs 2 = .int 0
  digit := fun xs => get xs % c.modulus
  base := fun _ => c.base
  left := left
  decreases := by
    intro xs pos
    rw [advances]
    unfold left at *
    omega
  empty := by
    intro xs out
    refine ⟨?_,by rw [exhausted xs out,Int.zero_emod]⟩
    rw [advances]
    unfold left at out
    omega

abbrev Answer := List Image → Image

open Classical in
noncomputable def step (c : Code) (x : Answer) (xs : List Image) : Image :=
  .int (if arg xs 2 = .int 0 then 0 else get xs % c.modulus + c.base * (x (next xs)).num)

noncomputable def value (c : Code) : Answer := fun xs => .int (Radix.answer (rule c) xs)

theorem solves (c : Code) (xs : List Image) : value c xs = step c (value c) xs := by
  unfold value step
  rw [Radix.solves (rule c) xs]
  rfl

theorem unique {c : Code} {x : Answer} (base : 1 < c.base.natAbs)
    (eq : ∀ xs, x xs = step c x xs) : x = value c := by
  have sat : Radix.Solves (rule c) (fun xs => (x xs).num) := by
    intro xs
    exact congrArg Image.num (eq xs)
  funext xs
  have same := Radix.unique (r := rule c) (fun _ => base) sat (Radix.solves _) xs
  change (x xs).num = Radix.answer (rule c) xs at same
  unfold value
  rw [← same,eq xs]
  rfl

#print axioms exhausted
#print axioms solves
#print axioms unique
end Makoto.S1.Raw.Full.Goal.Ranked.Digits
