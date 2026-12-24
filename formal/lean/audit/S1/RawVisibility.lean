import RawOwnership

/-! Traces have finite requested coordinates. Unused padding and paths
    outside a value's shape need no contents. Whole transfers consume
    exactly one root, rebasing addresses at the destination. -/
namespace Makoto.S1.Raw.Ownership
open Schema
set_option autoImplicit false
set_option maxHeartbeats 3000000

variable {V : Type}

inductive Edit (V : Type) where
  | inspect (idx : Indices) (p : Place) (cells : List Address)
  | drop (idx : Indices) (p : Place)
  | install (idx : Indices) (p : Place) (payload : Layout V)
  | move (src dst : Nat)

def relocate (s : Layout V) (i j : Nat) : Layout V := fun z =>
  if z.1 = j then s (i,z.2) else if z.1 = i then none else s z

def update (retained : Bool) (s : Layout V) : Edit V → Layout V
  | .inspect .. => s
  | .drop idx p => if retained then rustDrop idx p s else release idx p s
  | .install idx p v => replace idx p s v
  | .move i j => relocate s i j

def output (s : Layout V) : Edit V → List (Option V)
  | .inspect _ _ cells => cells.map s
  | _ => []

def admitted (s : Layout V) : Edit V → Prop
  | .inspect idx p cells => ∀ z ∈ cells, hit idx p z = true ∧ (s z).isSome = true
  | _ => True

def allowed : Layout V → List (Edit V) → Prop
  | _,[] => True
  | s,x::xs => admitted s x ∧ allowed (update false s x) xs

def history (retained : Bool) : Layout V → List (Edit V) → List (Option V) × Layout V
  | s,[] => ([],s)
  | s,x::xs =>
    let (obs,t) := history retained (update retained s x) xs
    (output s x ++ obs,t)

theorem transfer {s t : Layout V} (agree : Refines s t) (i j : Nat) :
    Refines (relocate s i j) (relocate t i j) ∧
    (i ≠ j → ∀ path, relocate t i j (i,path) = none) ∧
    (∀ path, relocate t i j (j,path) = t (i,path)) := by
  refine ⟨?_,by intro neq; simp [relocate,neq],by simp [relocate]⟩
  intro z v found
  unfold relocate at *
  split at found <;> rename_i eq
  · simpa [eq] using agree _ v found
  · split at found <;> try contradiction
    rename_i no
    simpa [eq,no] using agree _ v found

theorem preserves {s t : Layout V} (agree : Refines s t) (x : Edit V) :
    Refines (update false s x) (update true t x) := by
  cases x with
  | inspect => exact agree
  | drop => exact dropped agree
  | install => exact repaired agree _
  | move => exact (transfer agree _ _).1

theorem observed {s t : Layout V} (agree : Refines s t) (x : Edit V) (ok : admitted s x) :
    output t x = output s x := by
  cases x with
  | inspect idx p cells =>
    apply List.map_congr_left
    intro a member
    obtain ⟨v,seen⟩ := Option.isSome_iff_exists.mp (ok a member).2
    exact (agree a v seen).trans seen.symm
  | _ => rfl

theorem invisible {s t : Layout V} (agree : Refines s t) (xs : List (Edit V))
    (legal : allowed s xs) :
    (history true t xs).1 = (history false s xs).1 ∧
    Refines (history false s xs).2 (history true t xs).2 := by
  induction xs generalizing s t with
  | nil => exact ⟨rfl,agree⟩
  | cons x xs ih =>
    obtain ⟨seen,final⟩ := ih (preserves agree x) legal.2
    simp only [history,observed agree x legal.1,seen,final,and_self]

#print axioms transfer
#print axioms invisible
end Makoto.S1.Raw.Ownership
