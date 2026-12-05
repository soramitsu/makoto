-- Generated from Ukehi's guarded sum recognizer and Kamotsu's sum-update rule.
import Makoto.Proof.Seq
namespace NativeProof.GuardedSum
open Makoto.Seq

def Word (x : Int) := 0 ≤ x ∧ x ≤ 18446744073709551615
def Domain (s : List Int) := ∀ i, 0 ≤ i → i < len s → Word (get s i)

noncomputable def body (f : List Int → Int) (s : List Int) : Int := by
  classical
  exact if Domain s then
    if len s = 0 then 0
    else f (subrange s 0 (len s - 1)) + get s (len s - 1)
    else 0

def updateValue (f : List Int → Int) (s : List Int) (i v : Int) :=
  f s - get s i + v
end NativeProof.GuardedSum
