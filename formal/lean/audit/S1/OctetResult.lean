import OctetData
import DataCertAlone

/-! The public interface of the Windows octet fixture. The result comes from
    the two released postconditions and applies with every sufficient run budget. -/
namespace Makoto.S1.Raw.Full.Goal.Cert.Octet
open Schema
set_option autoImplicit false
set_option maxHeartbeats 16000000
set_option linter.unusedSimpArgs false

@[cbv_eval] theorem parse0 : "0".toInt? = some 0 := Int.toInt?_repr 0
@[cbv_eval] theorem parse77 : "77".toInt? = some 77 := Int.toInt?_repr 77
@[cbv_eval] theorem parse255 : "255".toInt? = some 255 := Int.toInt?_repr 255
@[cbv_eval] theorem parse256 : "256".toInt? = some 256 := Int.toInt?_repr 256

theorem scalar (t : IntTy) : isBool program (.Int t) = false := by rfl

variable [Meaning]

def args (x : Int) := [number x .Usize]

theorem input (x : Int) (ok : x = 255 ∨ x = 256) :
    Static.Admissible program boundary (args x) ∧ Requires program boundary (args x) := by
  refine ⟨⟨rfl,?_,?_,?_⟩,.flat (by rfl),?_⟩
  · intro i v d here decl
    match i,here,decl with
    | 0,here,decl => cases here; cases decl; simp [fits,number,Data.inRange,Data.bits,Data.signed]; omega
    | i+1,here,_ => simp [args] at here
  · simp [args,Value.live,Value.every,filled,number]
  · simp [args,Value.owners,Kind.owns,number]
  · intro c inside
    have inside : c ∈ (program.fns[5]?).elim [] (·.requires) := inside
    simp only [program,List.getElem?_cons_succ,List.getElem?_cons_zero,Option.elim_some,List.mem_cons,List.not_mem_nil,or_false] at inside
    subst c
    simpa [mean,meanBinary,inputs,args,number,image,label,judgedYes,compared,intOp,scalar,parse255,parse256] using ok

theorem result {x : Int} {v : Value} {s : Store}
    (ok : x = 255 ∨ x = 256) (post : Promises program boundary (args x) s v)
    (live : v.live = true) (shape : fits program false 64 (.Int .U8) v = true) :
    v = number (if x = 255 then 0 else 77) .U8 := by
  refine Example.onlyNumber shape live ?_
  rcases ok with rfl | rfl
  · have h := post _ (.head _)
    rw [finalsPlain (by decide)] at h
    simpa [mean,meanBinary,inputs,args,number,image,label,judgedYes,compared,intOp,scalar,parse255,parse0] using h
  · have h := post _ (.tail _ (.head _))
    rw [finalsPlain (by decide)] at h
    simpa [mean,meanBinary,inputs,args,number,image,label,judgedYes,compared,intOp,scalar,parse256,parse77] using h

theorem run {gs : List Obligation} {cs : List Certificate}
    (made : goals program boundary = some gs) (proof : coversAll Steps.checker cs gs = true)
    (x : Int) (ok : x = 255 ∨ x = 256) :
    ∃ steps, ∀ b : Budget, 0 < b.depth → steps ≤ b.steps →
      ∀ n, rank b (⟨Raw.start machine 5 code,[],0⟩ : Config Window) < n →
        ∃ out, Calls.entry core 5 (args x) b n = .success out ∧ out.value = number (if x = 255 then 0 else 77) .U8 := by
  obtain ⟨good,pre⟩ := input x ok
  obtain ⟨steps,all⟩ := certificatesCallsTotal decoded accepted (fid := 5) (code := code) rfl rfl made proof rfl good pre
  refine ⟨steps,fun b depth time n fuel => ?_⟩
  obtain ⟨out,done,post⟩ := all b depth time n fuel
  have ran : Calls.enter program 5 (args x) b n = .success out := by simpa only [Calls.entry,decoded] using done
  obtain ⟨f,_,_,_,begins,_,_,_,_,live,shape,_⟩ := Calls.ensured ran
  cases (show some boundary = some f from begins.2.1)
  exact ⟨out,done,result ok post live shape⟩

#print axioms run
end Makoto.S1.Raw.Full.Goal.Cert.Octet
