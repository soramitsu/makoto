import LocalAssign

/-!
Changed operands can leave every recorded descriptor intact. Require
the exact ordered sources, including the source of each forwarded
argument, separately from the evaluation of descriptor words.
-/
namespace NativeProof.LocalBypass
open LocalCode (Instr Inputs run)
open LocalAssign (paths model)
open LocalPlan (plan)

abbrev Edit := Nat × List Instr

def edits : List Edit :=
@edits@

def original (e : Edit) := paths[e.1]?

def tag : Inputs
  | .key => 1
  | .value => 2
  | .removed => 3
  | .prior => 4
  | .zero => 0

def altered (e : Edit) := run tag [] e.2
def reference (e : Edit) := (original e).bind (run tag [])

-- All changes have an executable path and correspond to a reached
-- branch. A missing path or a decoding failure cannot pass this test.
theorem detected :
    edits.length = 15 ∧
    (List.range 5).all (fun k => edits.any (fun e => e.1 == k)) = true ∧
    ∀ e ∈ edits, e.1 < 5 ∧ (plan.any (fun r => r.kind == e.1)) = true ∧
      (altered e).isSome = true ∧ (reference e).isSome = true ∧
      original e ≠ some e.2 := by decide +kernel

theorem rejected {e : Edit} (bad : e ∈ edits) :
    e.2 ≠ (model e.1).map LocalCode.code := by
  obtain ⟨lt,_,_,_,diff⟩ := detected.2.2 e bad
  have same := (LocalAssign.projection.2.2 _ (List.mem_range.mpr lt)).1
  intro eq
  exact diff (by rw [eq]; exact same)

-- The first seven redirects bypass one or more copies. For any choice
-- of input descriptors, even distinct ones, the entire list of sites
-- and words is identical. The exact operand test still rejects them.
theorem identical (env : Inputs) (e : Edit) (bad : e ∈ edits.take 7) :
    (original e).bind (run env []) = run env [] e.2 := by
  simp only [edits, List.take_succ_cons, List.take_zero, List.mem_cons,
    List.not_mem_nil, or_false] at bad
  rcases bad with h | h | h | h | h | h | h <;> subst e <;> rfl

-- The remaining changes are visible when all five sources carry
-- distinct labels. No equality of application data is assumed.
theorem distinct : ∀ e ∈ edits.drop 7, altered e ≠ reference e := by decide +kernel

run_cmd do
  checkNativeProofAxioms ``detected
  checkNativeProofAxioms ``rejected
  checkNativeProofAxioms ``identical
  checkNativeProofAxioms ``distinct

end NativeProof.LocalBypass
