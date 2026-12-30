import HostMixedPrinted

/-! The reverse index starts from any body in the decoded function
    table. Recover its contiguous block of observer lines and the
    complete ordered row from which the local call laws were removed.
    A body with no questions still has a slot in the observer. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.ServiceRows.Discharged.Binding.QuestionText
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 4400000
set_option maxRecDepth 8192
open Ukehi

def Portion (xs ys : List Ukehi.Line) : Prop :=
  ∃ before after, xs = before ++ (ys ++ after)

theorem Portion.frame {xs ys : List Ukehi.Line} (h : Portion xs ys)
    (first last : List Ukehi.Line) : Portion (first ++ xs ++ last) ys := by
  obtain ⟨before,after,rfl⟩ := h
  exact ⟨first ++ before,after ++ last,by simp [List.append_assoc]⟩

theorem group {names : List String} {blocks : List (List Draft)}
    {item : String} {i : Nat} {ds : List Draft}
    (decl : names[i]? = some item) (made : blocks[i]? = some ds) :
    Portion (emit "function" names blocks) (number "function" item [] ds) := by
  have mem : (item,ds) ∈ names.zip blocks :=
    List.mem_of_getElem? (List.getElem?_zip_eq_some.mpr ⟨decl,made⟩)
  obtain ⟨first,last,split⟩ := List.append_of_mem mem
  unfold emit
  rw [split,List.flatMap_append,List.flatMap_cons]
  exact ⟨_,_,rfl⟩

variable {p : Schema.Program} {t : Packet} {profile : Profile}
    {seen : Ukehi.Inventory} {ls : List Ukehi.Line} {printed : List String}
    {j i : Nat} {f : Func} {gs : List Obligation}

theorem bodyTable (gen : generate p = some t) :
    (bodies p).mapM (ServiceRows.issued p) = some t.functions := by
  simp only [generate,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
    Option.some.injEq] at gen
  obtain ⟨_,made,_,_,_,_,_,_,rfl⟩ := gen
  exact made

theorem bodyGroup (gen : generate p = some t)
    (labels : bindLabels p t seen profile = some ls)
    (slot : (bodies p)[j]? = some (f,i)) (atRow : t.functions[j]? = some (i,gs)) :
    ∃ ds, ds.map Prod.snd = (publicBody (i,gs)).map Ukehi.Claim.obligation ∧
      Portion ls (number "function" (Ukehi.name f.name) [] ds) := by
  have item : ((owners p).map Prod.snd)[j]? = some (Ukehi.name f.name) := by
    simp [owners,slot]
  cases profile with
  | one =>
    simp only [bindLabels,Option.bind_eq_bind,Option.bind_eq_some_iff,
      Static.guarded,Option.pure_def,Option.some.injEq] at labels
    obtain ⟨_,_,rfl⟩ := labels
    refine ⟨(publicBody (i,gs)).map functionDraft,by simp [functionDraft,Function.comp_def],?_⟩
    unfold lines
    exact (group item (by simp [atRow])).frame _ _
  | two =>
    simp only [bindLabels,Option.bind_eq_bind,Option.bind_eq_some_iff,
      Option.pure_def,Option.some.injEq] at labels
    obtain ⟨rs,reviewed,rfl⟩ := labels
    obtain ⟨ok,_,made,_,_⟩ := Ukehi.admitted.mp reviewed
    obtain ⟨qs,atTag,_⟩ := (Ukehi.atSlot made).2 j f i slot
    have rows := Option.some.inj ((bodyTable gen).symm.trans (Ukehi.erased made))
    have visible : publicBody (i,gs) = gs := by
      simp only [Ukehi.supported,Bool.and_eq_true,List.all_eq_true] at ok
      exact List.filter_eq_self.mpr (ok.2 _ (List.mem_of_getElem? atRow))
    rw [rows,List.getElem?_map,atTag,Option.map_some] at atRow
    have same := (Prod.mk.inj (Option.some.inj atRow)).2
    refine ⟨qs.map draft,?_,?_⟩
    · rw [visible,← same]
      simp [draft,Function.comp_def]
    unfold stream
    exact (group item (by simp [atTag])).frame _ _

theorem bodyPosition (h : Printed p t profile seen ls printed)
    (labels : bindLabels p t seen profile = some ls)
    (atFn : p.fns[i]? = some f) (code : f.body.isSome = true) :
    ∃ (j : Nat) (gs : List Obligation) (ds : List Draft),
      seen.bodies[j]? = some (i,Ukehi.name f.name) ∧ t.functions[j]? = some (i,gs) ∧
      EchoProgram.picked p f = some gs ∧
      ds.map Prod.snd = (publicBody (i,gs)).map Ukehi.Claim.obligation ∧
      Portion ls (number "function" (Ukehi.name f.name) [] ds) := by
  have mem : (f,i) ∈ bodies p :=
    List.mem_filter.mpr ⟨List.mk_mem_zipIdx_iff_getElem?.mpr atFn,code⟩
  obtain ⟨j,pos⟩ := List.mem_iff_getElem?.mp mem
  obtain ⟨_,hit,made⟩ := (indexed (bodyTable h.bound.generated)).indexed j _ pos
  obtain ⟨gs,picked,rfl⟩ := Option.map_eq_some_iff.mp made
  obtain ⟨ds,keys,segment⟩ := bodyGroup h.bound.generated labels pos hit
  exact ⟨j,gs,ds,by simp [h.bound.slots,owners,pos],hit,picked,keys,segment⟩

#print axioms Portion.frame
#print axioms group
#print axioms bodyTable
#print axioms bodyGroup
#print axioms bodyPosition
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.ServiceRows.Discharged.Binding.QuestionText
