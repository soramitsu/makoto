import LocalCDirectEnterFirst
import LocalCDirectExample

/-!
Instantiate every empty/nonempty allocation pattern from a concrete
startup memory with uninitialized local storage. The proof is uniform
in the buffering policy and includes the maximum key and value lengths.
-/
namespace NativeProof.LocalCEnter.Cases
open LocalCEvaluation (Policy)
open LocalCPrepare (Command Valid startup exposed clock)
open LocalCLookup.Example (schedule perm diff)

def order : Order := ⟨perm,schedule⟩

def Executes (p : Policy) (c : Command) :=
  First exposed p startup LocalStdioEffects.initial LocalStdioEffects.initial
    [0,1,2,3] order c diff

theorem unequal : ∀ a b, a ≠ b → diff a b ≠ 0 := by
  intro a b h
  rw [diff,if_neg h]
  split <;> decide

theorem supported (p : Policy) {c : Command} (good : Valid c) : Executes p c :=
  first p order (fun _ _ => rfl) rfl unequal LocalCPrepare.initial (.refl _) good

def calls : List Command :=
  [⟨1,0,0,[],[]⟩, ⟨35,0,2,[0],[]⟩, ⟨1,1,0,[],[]⟩,
   ⟨2,1,1,[],[255]⟩, ⟨3,1,0,[255],[]⟩,
   ⟨35,1,2,[255,0,1,0,2,0,3,0],[0,1,2,3,4,5,6,7]⟩]

theorem attempts : calls.map (fun c => (clock c.key c.val).tick) = [0,1,0,1,1,2] := by rfl

theorem examples (p : Policy) : ∀ c ∈ calls, Executes p c := by
  intro c included
  apply supported
  simp only [calls,List.mem_cons,List.not_mem_nil,or_false] at included
  rcases included with rfl | rfl | rfl | rfl | rfl | rfl <;> constructor <;> decide

run_cmd do
  checkNativeProofAxioms ``unequal
  checkNativeProofAxioms ``supported
  checkNativeProofAxioms ``attempts
  checkNativeProofAxioms ``examples

end NativeProof.LocalCEnter.Cases
