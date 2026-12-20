import LocalCReuseFrame
import LocalCReuseValue
import LocalCReuseIdentity

/-!
The live count and the event count start at zero. The first-row
serial is retained through registration, even for two empty vectors.
-/
namespace NativeProof.LocalCReuse
open LocalCFrame (Visible Memory Byte)
open LocalCEvaluation (Policy)
open LocalCPrepare (Run used count Same)
open LocalCRegrant (Counts)
open LocalCTest (word)
open LocalCLookupIO (seq)

def pair (v : Visible) (a b : Nat) (key val : List Byte) :=
  seq (input v 0 a 6992 24 key) (value v (used 0 key) b val)

structure Registered (v : Visible) (m : Memory) (base a b : Nat) (key val : List Byte) : Prop where
  left : Object v m 0 base a 6992 24 key
  right : Object v m (used 0 key) (used base key) b 7000 7008 val
  ids : Identities v m base a b key val

structure Pair (v : Visible) (m u : Memory) (base a b : Nat) (key val : List Byte) : Prop where
  registry : Registered v u base a b key val
  frame : ∀ j, Fixed j → u j = m j

variable {v : Visible} {m u : Memory} {a b base ins : Nat} {key val : List Byte}

theorem serial (base : Nat) (key val : List Byte) :
    used (used base key) val = base + count key val := by
  unfold count used
  split <;> split <;> omega

theorem paired (p : Policy) (counts : Counts v m 0 base) (bound : base ≤ 2)
    (outside : word v m 880 4 = some 0) (flag : word v m 216 8 = some ins)
    (zero : word v m 7000 8 = some 0) (free : ∀ j, 8192 ≤ j → j < 8208 → m j = .freed)
    (plan : Plan a b key val) (kl : key.length ≤ 8) (vl : val.length ≤ 8)
    (skip : ins = 0 → val = []) :
    ∃ u, Run v p (pair v a b key val) m u ∧ Pair v m u base a b key val := by
  have room : Room m a key := by
    intro j hj
    have ne : key ≠ [] := by intro nil; simp [nil] at hj
    have range := plan.keyAt.range ne
    exact free _ (by omega) (by omega)
  obtain ⟨t,start,first⟩ := inputRun p counts (by decide) (by omega) outside
    plan.keyAt room kl (id := 6992) (dst := 24) ⟨by decide,by decide⟩
  have test : Same m t 216 8 := fun _ _ => keyFrame first (Or.inl (by unfold Fixed;omega))
  have off : Same m t 880 4 := fun _ _ => keyFrame first (Or.inl (by unfold Fixed;omega))
  have id : Same m t 7000 8 := fun _ _ => keyFrame first (Or.inr (by omega))
  obtain ⟨u,finish,last⟩ := valueRun p first.counts (by unfold used;split <;> decide)
    (by unfold used;split <;> omega) (test.wordAt flag) (off.wordAt outside) (id.wordAt zero)
    plan.valAt (valRoom free plan first) vl skip
  have left := keepKey plan first.obj last
  have both := last.counts
  rw [serial base] at both
  exact ⟨u,start.thenDo finish,⟨left,last.obj,identities left last.obj plan both⟩,
    fun _ h => (valueFrame last h).trans (keyFrame first (.inl h))⟩

run_cmd do
  checkNativeProofAxioms ``serial
  checkNativeProofAxioms ``paired

end NativeProof.LocalCReuse
