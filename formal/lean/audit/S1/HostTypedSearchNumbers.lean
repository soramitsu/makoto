import HostTypedSearchPivot

/-! A small byte transport for these Lean experiments. Unsigned
    integers use base 128, low digit first. Signed integers alternate
    nonnegative and negative values. No machine-word truncation. -/
namespace Makoto.S1.HostLive.StaticFlow.Dynamic.Declared.Split.Plan.Generated.Groups.Discovery.Wire
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

abbrev Octets := List UInt8

structure Format (α : Type) where
  write : α → Octets
  read : Octets → Option (α × Octets)
  exactRead : ∀ a tail, read (write a ++ tail) = some (a,tail)
  nonempty : ∀ a, 0 < (write a).length

def digits (n : Nat) : Octets :=
  if n < 128 then [UInt8.ofNat n]
  else UInt8.ofNat (128+n%128) :: digits (n/128)
termination_by n
decreasing_by omega

def decodeNat : Octets → Option (Nat × Octets)
  | [] => none
  | b::bs => if b.toNat < 128 then some (b.toNat,bs)
    else do
      let (m,rest) ← decodeNat bs
      return (b.toNat-128 + 128*m,rest)

theorem small {n : Nat} (bound : n < 256) : (UInt8.ofNat n).toNat = n := by
  simp [Nat.mod_eq_of_lt bound]

theorem readDigits (n : Nat) (tail : Octets) : decodeNat (digits n ++ tail) = some (n,tail) := by
  induction n using Nat.strongRecOn with
  | ind k ih =>
    rw [digits]
    split
    · rename_i lt
      rw [List.cons_append,List.nil_append,decodeNat,small (by omega),if_pos lt]
    · have recHit := ih (k/128) (by omega)
      rw [List.cons_append,decodeNat,small (by omega),if_neg (by omega),recHit]
      simp
      omega

def natural : Format Nat :=
  ⟨digits,decodeNat,readDigits,fun n => by rw [digits]; split <;> simp⟩

def signedCode : Int → Nat
  | .ofNat n => 2*n
  | .negSucc n => 2*n+1

def signedValue (n : Nat) : Int :=
  if n%2 = 0 then .ofNat (n/2) else .negSucc (n/2)

theorem signedExact (i : Int) : signedValue (signedCode i) = i := by
  cases i with
  | ofNat n =>
    rw [signedCode,signedValue,if_pos (by omega)]
    exact congrArg Int.ofNat (by omega)
  | negSucc n =>
    rw [signedCode,signedValue,if_neg (by omega)]
    exact congrArg Int.negSucc (by omega)

def integer : Format Int :=
  ⟨fun i => digits (signedCode i),
    fun bs => (decodeNat bs).map fun (n,tail) => (signedValue n,tail),
    fun i tail => by simp [readDigits,signedExact],
    fun i => natural.nonempty (signedCode i)⟩

#print axioms small
#print axioms readDigits
#print axioms signedExact
end Makoto.S1.HostLive.StaticFlow.Dynamic.Declared.Split.Plan.Generated.Groups.Discovery.Wire
