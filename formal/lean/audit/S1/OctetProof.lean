import OctetAsked
import OctetEvidence
import OctetMatrices

/-! Replay the original two certificate files against the two generated
    obligations, then derive the public function's result on the call machine. -/
namespace Makoto.S1.Raw.Full.Goal.Cert.Octet
open Steps (checker)
set_option autoImplicit false

def first : Certificate := item0.certificate (·+3) base file0
def second : Certificate := {item1.certificate (·+3) base file1 with hints := stops, fuel := 512}

section
variable [Meaning]
set_option linter.unusedSectionVars false

theorem replay0 : first.replay checker item0.question = some () :=
  replays (ws := item0.weights) (ms := item0.matrices) spelled0 released.1 good0.width good0.rows
    good0.some' good0.count fun m w inside => good0.calls (m,w) inside

theorem replay1 : second.replay checker item1.question = some () :=
  replays (ws := item1.weights) (ms := item1.matrices) spelled1 released.1 (by decide +kernel) rows1
    (by decide) rfl fun m w inside => calls1 (m,w) inside

theorem both : ∃ gs, goals program boundary = some gs ∧ coversAll checker [first,second] gs = true := by
  obtain ⟨gs,made,same⟩ := asked
  have len := congrArg List.length same
  simp only [items,List.length_map,List.length_cons,List.length_nil] at len
  cases gs with
  | nil => simp at len
  | cons a rest =>
    cases rest with
    | nil => simp at len
    | cons b rest =>
      have nil : rest = [] := by simpa using len
      subst rest
      simp only [items,List.map_cons,List.cons.injEq] at same
      refine ⟨_,made,?_⟩
      simp only [coversAll,Bool.and_eq_true]
      exact ⟨covered (q := item0.question) same.1 replay0,covered (q := item1.question) same.2.1 replay1,trivial⟩

end

/-- No premise about the files, the checker, validity of obligations or the
    answers of an external tool remains. The caller must meet the contract. -/
theorem boundaryResult (x : Int) (ok : x = 255 ∨ x = 256) :
    ∃ steps, ∀ b : Budget, 0 < b.depth → steps ≤ b.steps →
      ∀ n, rank b (⟨Raw.start machine 5 code,[],0⟩ : Config Window) < n →
        ∃ out, Calls.entry core 5 (args x) b n = .success out ∧ out.value = number (if x = 255 then 0 else 77) .U8 := by
  letI : Meaning := ⟨fun _ _ => .int 0,fun _ _ => True⟩
  obtain ⟨gs,made,ok'⟩ := both
  exact run made ok' x ok

#print axioms both
#print axioms boundaryResult
end Makoto.S1.Raw.Full.Goal.Cert.Octet
