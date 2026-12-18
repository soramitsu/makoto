import Interpreted
import Package

namespace Makoto.S1.Production

open Refinement Defined

private def addSig (p : Program) : Package.Signature Frame Value where
  guards := ⟨fun s => ∃ x y, s = entry x y ∧ wf x ∧ wf y,
    fun v => ∃ z, v = .num .u32 z ∧ wf z,fun _ => True,fun _ => []⟩
  decl := ⟨[⟨fun _ => True,fun s => readArg s 0 + readArg s 1 ≤ (p.limit : Int)⟩],
    [⟨fun _ => True,fun (s,v,t) =>
      ∃ z, v = .num .u32 z ∧ t = store s z ∧ Post (readArg s 0) (readArg s 1) z⟩],[]⟩

private def mainSig : Package.Signature Frame Value where
  guards := ⟨(· = fun _ => none),(· = .unit),fun _ => True,fun _ => []⟩
  decl := ⟨[],[⟨fun _ => True,fun (s,_,t) => t = s⟩],[]⟩

private theorem bound (p : Program) : (addSig p).Matches (addition p) := by
  constructor
  · intro s
    simp only [addition,addSig,Contract.pre,Declaration.contract,List.map_cons,List.map_nil,
      List.mem_singleton,forall_eq]
    constructor
    · rintro ⟨x,y,rfl,hx,hy,h⟩
      exact ⟨⟨x,y,rfl,hx,hy⟩,h⟩
    · rintro ⟨⟨x,y,rfl,hx,hy⟩,h⟩
      exact ⟨x,y,rfl,hx,hy,h⟩
  · intro s t v
    simp [addition,addSig,Contract.post,Guards.outcome,Declaration.contract]
    constructor
    · rintro ⟨z,rfl,h,fit,post⟩
      exact ⟨⟨z,rfl,fit⟩,z,rfl,h,post⟩
    · rintro ⟨⟨z,rfl,fit⟩,w,e,h,post⟩
      cases e
      exact ⟨_,rfl,h,fit,post⟩

def table (p : Program) : Package.Table Frame Value where
  program := program p
  ids := [5,6]
  unique := by decide
  signature i := if i = 5 then addSig p else mainSig
  bound := by
    intro i hi
    simp at hi
    rcases hi with rfl | rfl
    · exact bound p
    · simp [Package.Signature.Matches,program,mainSig,Contract.pre,Contract.post,
        Guards.outcome,Declaration.contract,and_comm]
  closed := by
    intro i s pre
    by_cases h : i = 5
    · simp [h]
    by_cases k : i = 6
    · simp [k]
    simp [program,h,k] at pre

theorem package_iff (p : Program) : Evaluates (generate p) ↔ Package.AllGoals (table p) := by
  rw [evaluated_iff,forward_iff,Package.inventory]
  refine ⟨fun h => ⟨?_,h⟩,fun h => h.2⟩
  intro i hi
  change i ∈ [5,6] at hi
  simp at hi
  rcases hi with rfl | rfl
  · simp [table,Package.clauses,addSig,Package.Signature.api,Defined.Valid,Defined.generate,emit]
  · simp [table,Package.clauses,mainSig,Package.Signature.api,Defined.Valid,Defined.generate,emit]

end Makoto.S1.Production
