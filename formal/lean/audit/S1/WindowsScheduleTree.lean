import WindowsScheduleTick

/-! Per-task answers do not choose a runnable thread. Expand the
    complete set of possible next selections at each switch. Reject
    a missing answer, a live cut at the bound or any unsuccessful leaf.
    A failure in one subtree rejects the whole exploration. -/
namespace Makoto.S1.Cooperative.Network.Explore
open Schema
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192
variable {C V : Type}

abbrev Tapes (V : Type) := Nat → List (Answer V)

structure Leaf (C V : Type) where
  state : System C V
  rest : Tapes V
  order : List Nat

def consume (data : Tapes V) (i : Nat) : Tapes V :=
  fun j => if j = i then (data i).tail else data j

def prepend (i : Nat) (z : Leaf C V) : Leaf C V := {z with order := i :: z.order}

def gather {α β : Type} (f : α → Option (List β)) : List α → Option (List β)
  | [] => some []
  | x::xs => do
    let ys ← f x
    let zs ← gather f xs
    return ys ++ zs

theorem gathered {α β : Type} {f : α → Option (List β)} {xs : List α} {ys : List β}
    (ok : gather f xs = some ys) {x : α} (mem : x ∈ xs) :
    ∃ zs, f x = some zs ∧ ∀ z ∈ zs, z ∈ ys := by
  induction xs generalizing ys with
  | nil => contradiction
  | cons a xs ih =>
    simp only [gather,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
      Option.some.injEq] at ok
    obtain ⟨u,first,v,tail,rfl⟩ := ok
    rcases List.mem_cons.mp mem with rfl | later
    · exact ⟨u,first,fun _ h => List.mem_append_left _ h⟩
    · obtain ⟨zs,found,sub⟩ := ih tail later
      exact ⟨zs,found,fun z h => List.mem_append_right _ (sub z h)⟩

variable [DecidableEq V]

def explore (cur : Raw.Cursor C) (p : Program) (b : Raw.Budget) (c : Codes V) :
    Nat → Tapes V → System C V → Option (List (Leaf C V))
  | n,data,s =>
    match s.pool.stop with
    | .returned _ => some [⟨s,data,[]⟩]
    | .live =>
      match n with
      | 0 => none
      | m+1 => do
        let id := s.pool.current.id
        let a ← (data id).head?
        let next := successors cur p b c s a
        let leaves ← gather (explore cur p b c m (consume data id)) next
        return leaves.map (prepend id)
    | _ => none

#print axioms gathered
end Makoto.S1.Cooperative.Network.Explore
