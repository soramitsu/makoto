import HostFilesCover
import HostFilesExpected

/-! Recover all decoded Files contracts from the machine-level result.
    The one value parameter is interpreted on entry. The two nullary
    functions have no postconditions. The original budgets, admissible
    inputs, reply streams and termination requirements are retained. -/
namespace Makoto.S1.HostLive.StaticFlow.FilesCover
open Schema Raw Full Goal Machine.VC
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

variable [Meaning] {p : Schema.Program} {i : Nat} {f : Func} {code : Block}
  {args : List Full.Value} {s : Store} {v : Full.Value}

def sourceSpec : Specification where
  legal := Static.Admissible
  ensures args _ := Sequence.promises args

theorem requires (cover : Cover p) (fn : p.fns[i]? = some f) (body : f.body = some code)
    (legal : Static.Admissible p f args) : Goal.Requires p f args := by
  have count := legal.count
  rcases cover.bodies i f code fn body with rfl | rfl | rfl
  · obtain ⟨g,h⟩ := cover.expected
    rw [h.fn] at fn
    cases fn
    obtain ⟨d,decl,ty⟩ := h.byte
    rw [h.params] at count
    obtain ⟨x,rfl⟩ := List.length_eq_one_iff.mp count
    refine ⟨?_,by simp [h.requires]⟩
    rintro (_|j) y e t at' found slice
    · rw [decl] at found
      cases found
      rw [ty] at slice
      contradiction
    · simp at at'
  · obtain ⟨g,h⟩ := cover.files
    rw [h.fn] at fn
    cases fn
    have empty : args = [] := List.length_eq_zero_iff.mp (by rw [count,h.params]; rfl)
    simp [Goal.Requires,Within,h.requires,empty]
  · obtain ⟨g,h⟩ := cover.main
    rw [h.fn] at fn
    cases fn
    have empty : args = [] := List.length_eq_zero_iff.mp (by rw [count,h.params]; rfl)
    simp [Goal.Requires,Within,h.requires,empty]

theorem expectedPromises (decl : Expected p f) (checked : FilesRows.Expected.check p = true)
    (result : FilesRows.Expected.expectedResult args v) : Goal.Promises p f args s v := by
  obtain ⟨z,rfl,_,rfl⟩ := result
  obtain ⟨c,only⟩ := List.length_eq_one_iff.mp decl.ensures
  have claim : FilesRows.Expected.claim c = true := by
    simp only [FilesRows.Expected.check,decl.fn,Option.any_some,Bool.and_eq_true,only,
      List.any_cons,List.any_nil,Bool.or_false] at checked
    exact checked.2.1.2
  intro d mem
  rw [only,List.mem_singleton] at mem
  subst d
  unfold FilesRows.Expected.claim at claim
  split at claim <;> try contradiction
  rename_i found
  rw [found]
  have num : ("37".toInt?).getD 0 = 37 := by cbv
  have bool : isBool p .Bool = true := rfl
  have byte : isBool p (.Int .U8) = false := rfl
  have plain : exclusive f 0 = false := by rw [exclusive,decl.params]; rfl
  simp only [mean,meanBinary,num,bool,byte,if_true,Bool.false_eq_true,if_false,judgedYes]
  rw [finals,if_neg (by simp [plain])]
  simp [Goal.inputs,bit,number,image,label,Image.yes,Image.bool,Image.int]

theorem sourceCorrect (cover : Cover p) (checked : FilesRows.Expected.check p = true)
    (runs : Uniform p (spec FilesRows.Expected.expectedResult)) :
    Uniform p sourceSpec := by
  intro i f code fn body args legal
  obtain ⟨d,t,fuel,positive,total⟩ := runs i f code fn body args legal
  refine ⟨d,t,fuel,positive,?_⟩
  intro input obs w b pos limit n enough
  have post : ∀ c m u v, (spec FilesRows.Expected.expectedResult).ensures args w p f c m u v →
      Sequence.promises args p f c m u v := by
    intro c m u v result
    rcases cover.bodies i f code fn body with rfl | rfl | rfl
    · obtain ⟨g,h⟩ := cover.expected
      rw [h.fn] at fn
      cases fn
      apply expectedPromises h checked
      simpa [spec,h.named] using result
    · obtain ⟨g,h⟩ := cover.files
      rw [h.fn] at fn
      cases fn
      simp [Sequence.promises,Goal.Promises,Goal.Post,h.ensures]
    · obtain ⟨g,h⟩ := cover.main
      rw [h.fn] at fn
      cases fn
      simp [Sequence.promises,Goal.Promises,Goal.Post,h.ensures]
  exact Wrapper.consequence fn (total input obs w b pos limit n enough) post

#print axioms requires
#print axioms expectedPromises
#print axioms sourceCorrect
end Makoto.S1.HostLive.StaticFlow.FilesCover
