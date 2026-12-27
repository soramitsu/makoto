import DataBytes
import EchoPort

/-! Interpret both released specification functions for the program in
    the canonical Core. The interpretation is unique on its table. -/
namespace Makoto.S1.Raw.Full.Goal.EchoModel
open Schema
set_option autoImplicit false
set_option maxHeartbeats 4000000

def check (p : Program) : Bool :=
  p.package == "echo" && p.specFns.length == 2 && Countdown.recognized p &&
    EchoDecimal.recognized p && EchoPort.recognized p

def decode (bs : List UInt8) : Option Program := do
  let tree ← jsonAt (bs.length+1) bs
  guard (Windows.CoreBytes.encode (bs.length+1) tree = some (packQuick bs))
  Schema.decode tree

def verify (bs : List UInt8) : Bool := (decode bs).any check

def Exact (m : Meaning) : Prop :=
  ∀ xs : List Int, (∀ j : Int, 0 ≤ j → j < Makoto.Seq.len xs →
      0 ≤ Makoto.Seq.get xs j ∧ Makoto.Seq.get xs j ≤ 255) →
    let input := Image.node .list (xs.map Image.int)
    (∀ i : Int, @Meaning.value m 0 [input,.int i] = .int (MakotoPkg.m_echo.sf_decimal xs i)) ∧
    (@Meaning.truth m 1 [input] ↔ MakotoPkg.m_echo.sf_valid_port xs)

theorem sound {bs : List UInt8} (ok : verify bs = true) :
    ∃ p, (∀ q, Represents bs q ↔ q = p) ∧ p.specFns.length = 2 ∧
      (∃ m, Follows p m) ∧
      (∀ m, Follows p m → Exact m) ∧
      ∀ m n, Follows p m → Follows p n → ∀ i xs, i < p.specFns.length →
        @Meaning.value m i xs = @Meaning.value n i xs ∧
        @Meaning.truth m i xs = @Meaning.truth n i xs := by
  have canonical : decode bs = decodeAll bs := by
    simp only [decode,decodeAll,decodeAt,packQuickEq]
  rw [verify,canonical] at ok
  cases read : decodeAll bs with
  | none => simp [read] at ok
  | some p =>
    simp only [read,Option.any_some,check,Bool.and_eq_true,beq_iff_eq] at ok
    obtain ⟨⟨⟨⟨_,size⟩,table⟩,decimal⟩,port⟩ := ok
    refine ⟨p,uniqueAt read,size,⟨_,Countdown.follows table⟩,?_,fun _ _ => Countdown.unique table⟩
    intro m h xs valid
    exact ⟨EchoDecimal.value h decimal xs valid,EchoPort.truth h decimal port xs valid⟩

#print axioms sound
end Makoto.S1.Raw.Full.Goal.EchoModel
