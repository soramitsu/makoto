import DataErasedBinding

/-! A ghost binding may keep a half-open subrange of a machine
    integer slice. Retaining the value requires the same element
    bounds as the original slice. The caller checks the bounds of the
    subrange separately at the binding site. -/
namespace Makoto.S1.Raw.Full.Goal.Erased.Subrange
open Schema
set_option autoImplicit false
set_option maxHeartbeats 4700000
set_option maxRecDepth 8192

def source : Spec → Option (Nat × Ty × Spec × Spec)
  | ⟨.SeqSubrange ⟨.View ⟨.Local src,.Slice (.Int k),_⟩,.Seq (.Int j),_⟩ lo hi,.Seq (.Int m),_⟩ =>
    if k = j ∧ j = m then some (src,.Int k,lo,hi) else none
  | _ => none

def bind (p : Program) (f : Func) (n : Nat) (vers : List Nat)
    (σ : Sym) (entry : List (Option Term)) (dst : Nat) (value : Spec) : Option (Var × List Term) := do
  let (src,t,lo,hi) ← source value
  let d ← f.locals[dst]?
  let s ← f.locals[src]?
  guard (f.params.length ≤ dst ∧ d.ghost = true ∧ d.isMutable = false ∧ d.ty = .Seq t)
  guard (s.ghost = false ∧ s.ty = .Slice t)
  guard (vers[dst]? = some 0 ∧ σ.cur[dst]? = some none)
  let v ← (σ.cur[src]?).join
  let env := Binding.environment f entry σ
  let lower ← render p env false lo
  let upper ← render p env false hi
  let piece := Term.part v lower upper
  guard (piece.low n)
  let x : Var := ⟨n,.Slice t,.version dst 0⟩
  let a := Term.var x.name
  let ws ← told p (.Seq t) a
  return (x,a.eq piece :: ws)

variable {p : Program} {f : Func} {σ : Sym} {ρ : Valuation} {s : Store}
    {ℓ : Nat → Nat} {n dst : Nat} {vers : List Nat} {value : Spec} {t : Ty}
    {entry : List (Option Term)} {v lower upper : Term}

theorem fits [Meaning] (fit : Fit p true (.Slice t) (v.val p ρ)) :
    Fit p true (.Slice t) ((Term.part v lower upper).val p ρ) := by
  rw [Term.valPart]
  generalize v.val p ρ = a at fit ⊢
  cases fit with
  | slice len each =>
    refine .slice (fun _ => ?_) (fun x mem => ?_)
    · exact Nat.le_trans (List.length_take_le' ..) (Nat.le_trans (by rw [List.length_drop];exact Nat.sub_le _ _) (len rfl))
    · exact each _ (List.mem_of_mem_drop (List.mem_of_mem_take mem))

theorem learned [Meaning] {x : Var} {ws : List Term}
    (ok : bind p f n vers σ entry dst value = some (x,ws))
    (old : σ.low n = true) (h : Holds p f ℓ ρ σ s) :
    ∃ ρ', Agree n ρ ρ' ∧ Holds p f ℓ ρ' ⟨σ.binders ++ [x],σ.facts ++ ws,σ.cur⟩ s := by
  simp only [bind,Option.bind_eq_bind,Option.bind_eq_some_iff,Static.guarded,Option.pure_def,
    Option.some.injEq,Prod.mk.injEq] at ok
  obtain ⟨⟨src,t,lo,hi⟩,_,_,_,_,decl,_,_,_,⟨_,ty⟩,_,_,v,read,lower,_,upper,_,_,low,_,known,rfl,rfl⟩ := ok
  obtain ⟨d,_,slot,_,fit,_⟩ := h.sim src v read
  rw [decl] at slot
  cases slot
  rw [ty] at fit
  have good := fits (lower := lower) (upper := upper) fit
  let ρ' := ρ.with (.free n (.Slice t)) ((Term.part v lower upper).val p ρ)
  have same : Agree n ρ ρ' := Agree.refl.fresh (Nat.le_refl _)
  have prev := h.move old same (h.fine.with good.loose)
  refine ⟨ρ',same,prev.fine,fun w inside => ?_,prev.sim,prev.shape,prev.long⟩
  rcases List.mem_append.mp inside with before|added
  · exact prev.facts w before
  rcases List.mem_cons.mp added with rfl|inside
  · rw [Term.holdsEq,Term.valVar]
    simpa [ρ'] using Term.sameVal (p := p) low same
  · exact Ghost.elements known rfl (by simpa [ρ'] using good) w inside

#print axioms fits
#print axioms learned
end Makoto.S1.Raw.Full.Goal.Erased.Subrange
