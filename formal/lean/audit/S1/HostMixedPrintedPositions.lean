import HostMixedPrintedBodies
import HostMixedPrintedDuties

/-! A single offset locates all published questions of a decoded body.
    Its additional internal calls are still proof obligations and never
    consume a public ordinal. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.ServiceRows.Discharged.Binding.QuestionText
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 4400000
set_option maxRecDepth 8192
open Ukehi

variable {p : Schema.Program} {t : Packet} {profile : Profile}
    {seen : Ukehi.Inventory} {ls : List Ukehi.Line} {printed : List String}
    {i : Nat} {f : Func} {gs : List Obligation}

theorem contiguous (h : Printed p t profile seen ls printed)
    {ds : List Draft} (same : ds.map Prod.snd = (publicBody (i,gs)).map Ukehi.Claim.obligation)
    (segment : Portion ls (number "function" (Ukehi.name f.name) [] ds)) :
    ∃ base : Nat, ∀ (j : Nat) (g : Obligation), (publicBody (i,gs))[j]? = some g →
      ∃ k z, k.kind = "function" ∧ k.item = Ukehi.name f.name ∧
        seen.goals[base+j]? = some k ∧ lookup ls k.id = [(k,.obligation g)] ∧
        printed[base+j]? = some z ∧ render p (k,.obligation g) = some z := by
  obtain ⟨pre,post,split⟩ := segment
  refine ⟨pre.length,?_⟩
  intro j g atClaim
  have found : (ds.map Prod.snd)[j]? = some (.obligation g) := by simp [same,atClaim]
  rw [List.getElem?_map] at found
  obtain ⟨d,slot,exactClaim⟩ := Option.map_eq_some_iff.mp found
  have nth := numberAt "function" (Ukehi.name f.name) [] ds slot
  rw [exactClaim] at nth
  let k := label "function" (Ukehi.name f.name) (((ds.take j).map Prod.fst).reverse ++ []) d.1
  have point : ls[pre.length+j]? = some (k,.obligation g) := by
    rw [split,List.getElem?_append_right (by omega),Nat.add_sub_cancel_left,
      List.getElem?_append_left (List.getElem?_eq_some_iff.mp nth).choose]
    exact nth
  obtain ⟨z,text,emitted⟩ := h.output.indexed _ _ point
  have unique := singleton h.bound.keys (List.mem_of_getElem? point)
  exact ⟨k,z,rfl,rfl,by rw [← h.bound.labels,List.getElem?_map,point];rfl,unique,text,emitted⟩

theorem sourceOwner {source : Func} (atFn : p.fns[i]? = some f) (code : f.body.isSome = true)
    (read : owner p "function" (Ukehi.name f.name) = some source) : f = source := by
  have inside : f ∈ p.fns.filter (fun x => x.body.isSome &&
      (x.name.modName ++ "::" ++ x.name.name) == Ukehi.name f.name) :=
    List.mem_filter.mpr ⟨List.mem_of_getElem? atFn,by simp [code,Ukehi.name];rfl⟩
  simp only [owner] at read
  split at read
  · rename_i actual same
    rw [same] at inside
    cases Option.some.inj read
    exact List.mem_singleton.mp inside
  contradiction

theorem classified [Meaning] (h : Printed p t profile seen ls printed)
    (labels : bindLabels p t seen profile = some ls) (answers : Answers p seen ls)
    (laws : ∀ g ∈ extra t, g.Valid p)
    (atFn : p.fns[i]? = some f) (code : f.body.isSome = true) :
    ∃ (gs : List Obligation) (base : Nat), EchoProgram.picked p f = some gs ∧
      (∀ g ∈ gs, g.cls = .lemmaLaw → g ∈ extra t ∧ g.Valid p) ∧
      ∀ (j : Nat) (g : Obligation), (publicBody (i,gs))[j]? = some g →
        ∃ k, k.kind = "function" ∧ k.item = Ukehi.name f.name ∧
          seen.goals[base+j]? = some k ∧ lookup ls k.id = [(k,.obligation g)] ∧
          ∃ vs hs c, printed[base+j]? = some (suffix k ++ fragment vs hs c) ∧
            g.binders.mapM (binder p f) = some vs ∧ g.hyps.mapM (expr p g.binders 512 []) = some hs ∧
            expr p g.binders 512 [] g.claim = some c ∧ Implication p f g vs hs := by
  obtain ⟨_,gs,_,_,row,picked,same,segment⟩ := bodyPosition h labels atFn code
  obtain ⟨base,positions⟩ := contiguous h same segment
  refine ⟨gs,base,picked,?_,?_⟩
  · intro g member law
    have mem : g ∈ extra t := List.mem_filter.mpr
      ⟨List.mem_flatMap.mpr ⟨_,List.mem_of_getElem? row,member⟩,by simp [internal,law]⟩
    exact ⟨mem,laws g mem⟩
  intro j g here
  obtain ⟨k,_,kind,name,pos,only,_,_⟩ := positions j g here
  obtain ⟨source,_,vs,hs,c,again,text,decl,vars,hypotheses,claim,proved⟩ :=
    duty h answers pos (by rw [kind];decide)
  cases List.cons.inj (only.symm.trans again) |>.1
  rw [kind,name] at decl
  cases sourceOwner atFn code decl
  exact ⟨k,kind,name,pos,only,vs,hs,c,text,vars,hypotheses,claim,proved⟩

#print axioms contiguous
#print axioms sourceOwner
#print axioms classified
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.ServiceRows.Discharged.Binding.QuestionText
