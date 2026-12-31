import DataFuelPairDecoded
import DataFuelPairExecute

/-! Every modeled stream supplies two replies to the Windows Pair
    entry. The first default is 23 and the second is 7. The unused
    suffix is unchanged, including when the first reply was absent. -/
namespace Makoto.S1.Raw.Full.Goal.PairRows.Reader
open Schema
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2600000

theorem readerExact (input : Calls.Oracle) :
    ∃ out, runReader input = .success out ∧
      out.value = number (((((input 0).getD 23).toNat : Int) - ((input 1).getD 7).toNat) % 256) .U8 ∧
      out.memory.input = Calls.nextInput (Calls.nextInput input) ∧
      Calls.Ensures program 6 [] ⟨32,2⟩ 128 out input := by
  have same : prepend (input 0) (prepend (input 1) (Calls.nextInput (Calls.nextInput input))) =
      input := by
    funext i
    match i with
    | 0 | 1 | _+2 => rfl
  have eq := responses (input 0) (input 1) (Calls.nextInput (Calls.nextInput input))
  rw [same] at eq
  rw [runReader,Calls.streamRead decoded]
  cases run : Calls.enter program 6 [] ⟨32,2⟩ 128 input with
  | rejected =>
    rw [run] at eq
    contradiction
  | success out =>
    rw [run] at eq
    obtain ⟨returned,suffix⟩ := Prod.mk.inj (Option.some.inj eq)
    exact ⟨out,rfl,returned,suffix,Calls.ensured run⟩

#print axioms readerExact
end Makoto.S1.Raw.Full.Goal.PairRows.Reader
