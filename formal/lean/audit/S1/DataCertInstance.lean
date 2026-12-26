import DataCertAsked
import DataCertDecode
import DataCertCalls
import DataCertMoves

/-! A function with a loop, from the bytes of its package and the bytes of its
    certificates to its result. `Released` says that ten files spell the
    certificates of the ten goals for one release. `data_cert.py` proves it for
    the files that the compiler wrote. -/
namespace Makoto.S1.Raw.Full.Goal.Cert.Steps
open Schema NativeProof
set_option autoImplicit false
set_option maxHeartbeats 16000000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

variable [Meaning]

theorem good : ∀ x ∈ items, x.Good checker := by
  simp only [items,List.forall_mem_cons]
  exact ⟨good0,good1,good2,good3,good4,good5,good6,good7,good8,good9,nofun⟩

variable {base : List UInt8} {files : List (List UInt8)}

/-- Every obligation of the function has an accepted certificate. -/
theorem covers (released : Released base items files) : ∃ gs, goals program twice = some gs ∧
    coversAll checker (certificates (·+3) base items files) gs = true := by
  obtain ⟨gs,made,same⟩ := asked
  exact ⟨gs,made,releaseCovers released good same⟩

def argument (n : Int) : List Value := [number n .I32]

theorem admits (n : Int) (h : 0 ≤ n ∧ n ≤ 1000) : Static.Admissible program twice (argument n) := by
  refine ⟨rfl,?_,?_,?_⟩
  · intro i v d here decl
    match i,here,decl with
    | 0,here,decl => cases here; cases decl; simp [fits,number,Data.inRange,Data.bits,Data.signed]; omega
    | i+1,here,_ => simp [argument] at here
  · simp [argument,Value.live,Value.every,filled,number]
  · simp [argument,Value.owners,Kind.owns,number]

theorem requires (n : Int) (h : 0 ≤ n ∧ n ≤ 1000) : Requires program twice (argument n) := by
  refine ⟨.flat (by rfl),?_⟩
  intro c inside
  have inside : c ∈ (program.fns[5]?).elim [] (·.requires) := inside
  simp only [program,List.getElem?_cons_succ,List.getElem?_cons_zero,Option.elim_some,List.mem_cons,List.not_mem_nil,or_false] at inside
  rcases inside with rfl | rfl <;>
    simp [mean,meanBinary,inputs,argument,number,image,label,parse0,parse1000,judgedYes,compared,intOp,isBool]
  all_goals omega

theorem notBool : isBool program .MathInt = false := by cbv

/-- The run of the package file returns twice the argument. -/
theorem doubles (released : Released base items files) (n : Int) (h : 0 ≤ n ∧ n ≤ 1000) :
    ∃ steps, ∀ b : Budget, 0 < b.depth → steps ≤ b.steps →
      ∀ fuel, rank b (⟨Raw.start machine 5 code,[],0⟩ : Config Window) < fuel →
        ∃ out, entry core 5 (argument n) b fuel = .success out ∧ out.value = number (2*n) .I32 := by
  obtain ⟨gs,made,covered⟩ := covers released
  obtain ⟨steps,all⟩ := certificatesTotal decoded accepted (fid := 5) (f := twice) (code := code) rfl rfl made covered rfl
    (admits n h) (requires n h)
  refine ⟨steps,fun b depth enough fuel more => ?_⟩
  obtain ⟨out,done,post,f,c,s,begins,_,_,_,_,live,shape,_⟩ := all b depth enough fuel more
  refine ⟨out,done,?_⟩
  have index := begins.2.1
  cases (show some twice = some f from index)
  have post := post _ (.head _)
  rw [finalsPlain (by decide)] at post
  have post : image out.value = .int (2*n) := by
    simpa [mean,meanBinary,inputs,argument,number,image,label,parse2,judgedYes,numeric,intOp,notBool] using post
  exact Example.onlyNumber shape live post

#print axioms covers
#print axioms doubles
end Makoto.S1.Raw.Full.Goal.Cert.Steps
