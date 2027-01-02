import WindowsPausesPartition

/-! The node cap limits work even if a purported certificate has
    too few leaves. The full tree is a sufficient bound when a
    uniform read limit is known. It is never allocated up front. -/
namespace Makoto.S1.Cooperative.Network.Typed.Fork.Pauses
open Schema Raw.Full
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

open Prefix (Word)

def nodes : Nat → Nat
  | 0 => 1
  | n+1 => 257 * nodes n + 1

def weight (width : Nat) (xs : List Word) :=
  (xs.map (fun x => nodes (width - x.length))).sum

theorem splitWeight {width : Nat} {x : Word} (lt : x.length < width) (xs : List Word) :
    weight width (children x ++ xs) + 1 = weight width (x :: xs) := by
  have child (vs : List (Option UInt8)) :
      weight width (vs.map (fun v => x ++ [v])) = vs.length * nodes (width - (x.length+1)) := by
    induction vs with
    | nil => simp [weight]
    | cons v vs ih =>
      simp only [weight,List.map_cons,List.sum_cons,List.length_append,List.length_cons,
        List.length_nil,Nat.succ_mul] at *
      rw [ih,Nat.add_comm]
  have size : Prefix.symbols.length = 257 := by simp [Prefix.symbols]
  have rem : width - x.length = width - (x.length+1) + 1 := by omega
  rw [show weight width (children x ++ xs) = weight width (children x) + weight width xs by
    simp [weight],children,child,size]
  rw [show weight width (x :: xs) = nodes (width - x.length) + weight width xs from rfl,rem,nodes]
  omega

variable {A : Type} {run : Word → Option (Nat × A)} {width fuel : Nat} {xs : List Word}

theorem sufficientNodes (total : ∀ x, ∃ n a, run x = some (n,a) ∧ n ≤ width)
    (large : weight width xs ≤ fuel) : ∃ es, walk run fuel xs = some es := by
  induction fuel generalizing xs with
  | zero =>
    cases xs with
    | nil => exact ⟨[],rfl⟩
    | cons x xs =>
      change nodes (width - x.length) + weight width xs ≤ 0 at large
      cases h : width - x.length <;> rw [h,nodes] at large <;> omega
  | succ n ih =>
    cases xs with
    | nil => exact ⟨[],rfl⟩
    | cons x xs =>
      obtain ⟨used,a,hit,le⟩ := total x
      simp only [walk,hit,Option.bind_eq_bind,Option.bind_some]
      split
      · change nodes (width - x.length) + weight width xs ≤ n + 1 at large
        have enough : weight width xs ≤ n := by
          cases h : width - x.length <;> rw [h,nodes] at large <;> omega
        obtain ⟨es,made⟩ := ih enough
        exact ⟨(x,a)::es,by rw [made]; rfl⟩
      · have eq := splitWeight (width := width) (x := x) (by omega) xs
        exact ih (by omega)

#print axioms splitWeight
#print axioms sufficientNodes
end Makoto.S1.Cooperative.Network.Typed.Fork.Pauses
