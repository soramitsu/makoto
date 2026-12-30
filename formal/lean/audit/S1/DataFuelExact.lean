import DataFuelOctet

/-! Compute the released reader for every first reply and every
    remaining input stream. The two calls of the boundary function
    are separate from the checked successor on smaller bytes. -/
namespace Makoto.S1.Raw.Full.Goal.Cert.Octet
open Schema
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 42000000

def prepend (x : Option UInt8) (tail : Calls.Oracle) : Calls.Oracle
  | 0 => x
  | n+1 => tail n

def answer : Option UInt8 → Value
  | none => number 77 .U8
  | some x => number (x+1).toNat .U8

def projectResult : Calls.Result → Option (Value × Calls.Oracle)
  | .success out => some (out.value,out.memory.input)
  | .rejected .. => none

namespace Small
def sample (x : Fin 255) : UInt8 := UInt8.ofNat x.val
def startValue (x : Fin 255) : Int := x.val
def increased (x : Fin 255) : Int := startValue x + 1
attribute [local cbv_opaque] sample startValue increased

theorem received (x : Fin 255) :
    Calls.byteValue (some (sample x)) = .node .some [.node (.number (startValue x) .U8) []] := by
  have below : x.val < 256 := by omega
  simp [Calls.byteValue,sample,startValue,Nat.mod_eq_of_lt below]

theorem fitsIn (x : Fin 255) : Data.inRange .U8 (startValue x) = true := by
  simp [Data.inRange,Data.signed,Data.bits,startValue]
  omega

theorem fitsOut (x : Fin 255) : Data.inRange .U8 (increased x) = true := by
  simp [Data.inRange,Data.signed,Data.bits,increased,startValue]
  omega

theorem test (x : Fin 255) :
    Full.binary .Eq (.node (.number (startValue x) .U8) []) (.node (.number 255 .U8) []) =
      .ok (.node (.bit false) []) := by
  have lt : startValue x ≠ 255 := by
    unfold startValue
    omega
  simp [Full.binary,Full.require,Full.kin,Value.kind,Value.owners,Kind.owns,
    Full.same,Full.sameAll,lt,bit]
  rfl

theorem plus (x : Fin 255) :
    arith false 8 .Add (startValue x) (Int.ofNat 1) = .ok (increased x) := by
  have good : Fits false 8 (increased x) := by
    unfold Fits
    simp [increased,startValue]
    omega
  change Full.exact false 8 (increased x) = _
  rw [Full.exact,if_pos good]

attribute [local cbv_eval] plus received fitsIn fitsOut test

theorem ran (tail : Calls.Oracle) (x : Fin 255) :
    projectResult (Calls.enter program 6 [] ⟨32,2⟩ 128 (prepend (some (sample x)) tail)) =
    some (number (increased x) .U8,tail) := by cbv

end Small

theorem checkedFirst (tail : Calls.Oracle) (x : Option UInt8) :
    projectResult (Calls.enter program 6 [] ⟨32,2⟩ 128 (prepend x tail)) =
      some (answer x,tail) := by
  cases x with
  | none => cbv
  | some v =>
    by_cases largest : v = 255
    · subst v
      cbv
    have bound := v.toNat_lt
    have lower : v.toNat ≠ 255 := by
      intro h
      apply largest
      calc
        v = UInt8.ofNat v.toNat := by simp
        _ = 255 := by
          rw [h]
          rfl
    have low : v.toNat < 255 := by omega
    let z : Fin 255 := ⟨v.toNat,low⟩
    have eq : Small.sample z = v := by simp [Small.sample,z]
    have out := Small.ran tail z
    rw [eq] at out
    rw [out,answer]
    have inc : Small.increased z = ((v+1).toNat : Int) := by
      simp [Small.increased,Small.startValue,z,UInt8.toNat_add,Nat.mod_eq_of_lt (show v.toNat+1<256 by omega)]
    rw [inc]

theorem readerExact (input : Calls.Oracle) :
    ∃ out, runReader ⟨32,2⟩ 128 input = .success out ∧
      out.value = answer (input 0) ∧ out.memory.input = Calls.nextInput input := by
  have same : prepend (input 0) (Calls.nextInput input) = input := by
    funext i
    cases i <;> rfl
  have eq := checkedFirst (Calls.nextInput input) (input 0)
  rw [same,← sameReader] at eq
  cases run : runReader ⟨32,2⟩ 128 input with
  | rejected =>
    rw [run] at eq
    contradiction
  | success out =>
    rw [run] at eq
    exact ⟨out,rfl,Prod.mk.inj (Option.some.inj eq)⟩

#print axioms checkedFirst
#print axioms readerExact
end Makoto.S1.Raw.Full.Goal.Cert.Octet
