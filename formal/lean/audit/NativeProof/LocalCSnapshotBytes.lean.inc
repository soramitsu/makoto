import LocalCEvaluation

/-!
Project retained events onto the bytes of a single public stream.
A zero extent block bypasses the write. Successful calls cannot
have an absent payload, as proved by the stream update lemma.
-/
namespace NativeProof.LocalCSnapshot
open LocalCEvaluation (Event)
open LocalStdioForward (bypass payload)

def part (d : Nat) : Event → List Nat
  | .access _ _ => []
  | .output k c _ =>
      if d = k then (if bypass c then [] else (payload c).getD []) else []

def bytes (d : Nat) (es : List Event) := es.flatMap (part d)

theorem bytes_append (d : Nat) (xs ys : List Event) :
    bytes d (xs ++ ys) = bytes d xs ++ bytes d ys := by
  simp only [bytes,List.flatMap_append]

run_cmd checkNativeProofAxioms ``bytes_append

end NativeProof.LocalCSnapshot
