import SpanPrefixSource
namespace Norito.Release.SpanRows
set_option maxHeartbeats 2000000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
def W : Nat := 2^64
def wadd (a b : Nat) := if a+b < W then a+b else a+b-W
def wsub (a b : Nat) := if b ≤ a then a-b else W+a-b
LENGTH_MODEL
PREFIX_PROOFS
def lanes : List (List (Nat × Bool)) := DIGITS
def octet (lane : Nat × Bool) (n : Nat) :=
  let v := n / 2^lane.1
  if lane.2 then 128+v%128 else v%256
def machineWidth (compact : Bool) (n : Nat) :=
  if compact then (if n < 128 then 1 else nativeWidthLoop n 1) else 8
theorem sameGroups (n : Nat) : groups n = SpanPrefix.groups n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rw [groups,SpanPrefix.groups]
    split <;> rename_i cond
    · simp [cond]
    · simp [cond,ih (n/128) (by omega)]
theorem width (compact : Bool) (n : Nat) : machineWidth compact n = SpanPrefix.width compact n := by
  cases compact <;> simp [machineWidth,SpanPrefix.width,width_normal,sameGroups]
def byte (compact : Bool) (n j : Nat) : BitVec 8 :=
  let index := if compact then machineWidth true n else 0
  BitVec.ofNat 8 (octet ((lanes[index]!)[j]!) n)
theorem smallDigit (c : Bool) (n j : Nat) : SpanPrefix.digit c n j < 256 := by
  cases c <;> simp only [SpanPrefix.digit,Bool.false_eq_true,if_false,if_true]
  · omega
  · split <;> omega
EACH_WIDTH
theorem exactByte (c : Bool) (n j : Nat) (bounded : n < 2^64) (room : j < machineWidth c n) :
    (byte c n j).toNat = SpanPrefix.digit c n j := by
  cases c
  · exact bytes0 n j (by omega) bounded room
  · rw [width] at room
    change j < SpanPrefix.groups n at room
BY_WIDTH
#print axioms exactByte
end Norito.Release.SpanRows
