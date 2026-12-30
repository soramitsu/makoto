import HostTypedSearchNumbers

/-! Every element and list consumes at least one byte. Reject counts
    greater than the number of bytes left before entering the loop. -/
namespace Makoto.S1.HostLive.StaticFlow.Dynamic.Declared.Split.Plan.Generated.Groups.Discovery.Wire
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

namespace Format
variable {α β : Type}

def convert (a : Format α) (f : β → α) (g : α → β) (round : ∀ x, g (f x) = x) : Format β :=
  ⟨fun x => a.write (f x),
    fun bs => (a.read bs).map fun (x,tail) => (g x,tail),
    fun x tail => by simp [a.exactRead,round],
    fun x => a.nonempty (f x)⟩

def pair (a : Format α) (b : Format β) : Format (α × β) :=
  ⟨fun (x,y) => a.write x ++ b.write y,
    fun bs => do
      let (x,tail) ← a.read bs
      let (y,more) ← b.read tail
      return ((x,y),more),
    fun (x,y) tail => by simp [a.exactRead,b.exactRead],
    fun (x,y) => by rw [List.length_append]; exact Nat.add_pos_left (a.nonempty x) _⟩

def items (a : Format α) : List α → Octets
  | [] => []
  | x::xs => a.write x ++ items a xs

def decode (a : Format α) : Nat → Octets → Option (List α × Octets)
  | 0,bs => some ([],bs)
  | n+1,bs => do
    let (x,tail) ← a.read bs
    let (xs,more) ← decode a n tail
    return (x::xs,more)

theorem enough (a : Format α) (xs : List α) : xs.length ≤ (items a xs).length := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons x xs ih =>
    rw [List.length_cons,items,List.length_append]
    have pos := a.nonempty x
    omega

theorem sequence (a : Format α) (xs : List α) (tail : Octets) :
    decode a xs.length (items a xs ++ tail) = some (xs,tail) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [items,decode,a.exactRead,ih]

def collect (a : Format α) : Format (List α) :=
  ⟨fun xs => digits xs.length ++ items a xs,
    fun bs => do
      let (n,tail) ← decodeNat bs
      if n ≤ tail.length then decode a n tail else none,
    fun xs tail => by
      have fits : xs.length ≤ (items a xs ++ tail).length := by
        rw [List.length_append]
        exact Nat.le_trans (enough _ _) (Nat.le_add_right _ _)
      simp only [List.append_assoc,readDigits,Option.bind_eq_bind,Option.bind_some,
        if_pos fits,sequence],
    fun xs => by
      rw [List.length_append]
      exact Nat.add_pos_left (natural.nonempty xs.length) _⟩

theorem injective (a : Format α) {x y : α} (same : a.write x = a.write y) : x = y := by
  have pass := a.exactRead x []
  rw [same,a.exactRead] at pass
  exact (congrArg Prod.fst (Option.some.inj pass)).symm

#print axioms enough
#print axioms sequence
#print axioms injective
end Format
end Makoto.S1.HostLive.StaticFlow.Dynamic.Declared.Split.Plan.Generated.Groups.Discovery.Wire
