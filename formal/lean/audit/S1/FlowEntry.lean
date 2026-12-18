import FlowModel

/-! Entry binders name the admitted arguments. Each fresh binder receives
the value already present in its slot, so the concrete state stays fixed. -/
namespace Makoto.S1.Bridge.Total
open Emit

private theorem bind_params {f : Proc} {s : State} {p q : Cursor}
    {slots : List Nat} {ρ : Env}
    (sc : Scoped p.path) (real : Realizes p.path s ρ)
    (ready : ∀ i ∈ slots, ∃ v, s i = some v ∧ kind f i = some false ∧ wf v)
    (step : slots.foldlM (fun cur i => write cur f i none) p = some q) :
    Scoped q.path ∧ ∃ σ, Realizes q.path s σ := by
  induction slots generalizing p ρ with
  | nil =>
    cases Option.some.inj step
    exact ⟨sc,ρ,real⟩
  | cons i rest ih =>
    simp only [List.foldlM_cons,Option.bind_eq_bind,Option.bind_eq_some_iff] at step
    obtain ⟨r,one,tail⟩ := step
    obtain ⟨v,slot,tag,fit⟩ := ready i List.mem_cons_self
    obtain ⟨_,scope,_,θ,fresh,_⟩ := refresh (v := v) sc real tag fit one
    have eq : set s i v = s := by
      funext j
      by_cases h : j = i <;> simp [set,h,slot]
    rw [eq] at fresh
    exact ih scope fresh (fun j m => ready j (List.mem_cons_of_mem i m)) tail

theorem initialize_path {f : Proc} {s : State} {t : Cursor} {reqs : List Term}
    (params : ∀ i, i < f.arity → kind f i = some false)
    (adm : pre f s)
    (init : (List.range f.arity).foldlM (fun p i => write p f i none) {} = some t)
    (compiled : f.requires.mapM (expr t.path.vars none) = some reqs) :
    Typed f s ∧ Scoped (t.learn reqs).path ∧ ∃ ρ, Realizes (t.learn reqs).path s ρ := by
  obtain ⟨xs,rfl,len,all,requires⟩ := adm
  have typed : Typed f (initial xs) := by
    intro i v val
    change xs[i]? = some v at val
    obtain ⟨lt,_⟩ := List.getElem?_eq_some_iff.mp val
    exact ⟨false, params i (by omega), all _ (List.mem_of_getElem? val)⟩
  have ready : ∀ i ∈ List.range f.arity,
      ∃ v, initial xs i = some v ∧ kind f i = some false ∧ wf v := by
    intro i mem
    have lt := List.mem_range.mp mem
    have less : i < xs.length := by omega
    exact ⟨xs[i], List.getElem?_eq_getElem less,params i lt,all _ (List.getElem_mem less)⟩
  have empty : Realizes ({} : Cursor).path (initial xs) (fun _ => 0) :=
    ⟨trivial,by simp [Holds],by simp⟩
  have clean : Scoped ({} : Cursor).path := ⟨by simp,by simp⟩
  obtain ⟨scope,ρ,real⟩ := bind_params clean empty ready init
  have scopedReqs := expr_list_scoped scope.2 (by simp) compiled
  have vars : ∀ i u, t.path.vars i = some u → initial xs i = some (u.val ρ) ∧ wf (u.val ρ) := by
    intro i u he
    have val := real.2.2 _ _ he
    exact ⟨val,all _ (List.mem_of_getElem? (show xs[i]? = some (u.val ρ) from val))⟩
  have facts := (expr_list (v := none) vars (by simp) compiled).mp requires
  refine ⟨typed,⟨?_,scope.2⟩,ρ,⟨real.1,?_,real.2.2⟩⟩
  · intro u m
    rcases List.mem_append.mp m with a|b
    · exact scope.1 _ a
    · exact scopedReqs _ b
  · intro u m
    rcases List.mem_append.mp m with a|b
    · exact real.2.1 _ a
    · exact facts _ b

end Makoto.S1.Bridge.Total
