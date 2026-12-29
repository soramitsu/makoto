import DataErasedSubrange

/-! Immutable snapshots of bounded integer arrays. Their logical image
    has the same list of elements as a slice. The executable store keeps
    its original array and the empty ghost destination. -/
namespace Makoto.S1.Raw.Full.Goal.Erased.Snapshot
open Schema
set_option autoImplicit false
set_option maxHeartbeats 3800000
set_option maxRecDepth 8192

def source : Spec → Option (Nat × Ty × Nat)
  | ⟨.View ⟨.Local src,.Array (.Int k) len,_⟩,.Seq (.Int j),_⟩ =>
    if j = k then some (src,.Int k,len) else none
  | _ => none

def array (p : Program) (f : Func) (n : Nat) (vers : List Nat)
    (cur : List (Option Term)) (dst : Nat) (value : Spec) : Option (Var × List Term) := do
  let (src,t,len) ← source value
  let d ← f.locals[dst]?
  let s ← f.locals[src]?
  guard (f.params.length ≤ dst ∧ d.ghost = true ∧ d.isMutable = false ∧ d.ty = .Seq t)
  guard (s.ghost = false ∧ s.ty = .Array t len ∧ len ≤ most p t)
  guard (vers[dst]? = some 0 ∧ cur[dst]? = some none)
  let v ← (cur[src]?).join
  let x : Var := ⟨n,.Slice t,.version dst 0⟩
  let a := Term.var x.name
  let ws ← told p (.Seq t) a
  return (x,a.eq v :: ws)

def capture (p : Program) (f : Func) (entry : List (Option Term)) (site dst : Nat) (value : Spec)
    (n : Nat) (vers : List Nat) (σ : Sym) : Option Out := do
  guard (σ.low n)
  let duties ← (if (Subrange.source value).isSome || Binding.supported value.ty then
      defined p (Binding.environment f entry σ) σ.scope value
    else some [])
  let binding := if (source value).isSome then array p f n vers σ.cur dst value
    else if (Subrange.source value).isSome then Subrange.bind p f n vers σ entry dst value
    else if Binding.supported value.ty then Binding.bind p f n vers σ entry dst value
    else Ghost.bind p f n vers σ.cur dst value
  let (x,ws) ← binding
  return ⟨some ⟨σ.binders ++ [x],σ.facts ++ ws,σ.cur⟩,[],σ.duties (some site) duties,1,vers.set dst 1⟩

variable {p : Program} {f : Func} {dst n N site : Nat} {value : Spec} {span : Span}
    {σ : Sym} {o : Out} {vers : List Nat} {s : Store} {ℓ : Nat → Nat} {ρ : Valuation}

theorem asSlice {len : Nat} {t : Ty} {d : Image} (fit : Fit p true (.Array t len) d)
    (bound : len ≤ most p t) : Fit p true (.Slice t) d := by
  cases fit with
  | list size each => exact .slice (fun _ => by rw [size rfl]; exact bound) each

variable [Meaning]

theorem copied {x : Var} {ws : List Term} (ok : array p f n vers σ.cur dst value = some (x,ws))
    (old : σ.low n = true) (h : Holds p f ℓ ρ σ s) :
    ∃ ρ', Agree n ρ ρ' ∧ Holds p f ℓ ρ' ⟨σ.binders ++ [x],σ.facts ++ ws,σ.cur⟩ s := by
  simp only [array,Option.bind_eq_bind,Option.bind_eq_some_iff,Static.guarded,Option.pure_def,
    Option.some.injEq,Prod.mk.injEq] at ok
  obtain ⟨⟨src,t,len⟩,_,_,_,_,decl,_,_,_,⟨_,ty,bound⟩,_,_,v,read,_,known,rfl,rfl⟩ := ok
  obtain ⟨d,_,slot,_,fit,_⟩ := h.sim src v read
  rw [decl] at slot
  cases slot
  rw [ty] at fit
  have good := asSlice fit bound
  let ρ' := ρ.with (.free n (.Slice t)) (v.val p ρ)
  have same : Agree n ρ ρ' := Agree.refl.fresh (Nat.le_refl _)
  have prev := h.move old same (h.fine.with good.loose)
  refine ⟨ρ',same,prev.fine,fun w inside => ?_,prev.sim,prev.shape,prev.long⟩
  rcases List.mem_append.mp inside with before|added
  · exact prev.facts w before
  rcases List.mem_cons.mp added with rfl|inside
  · rw [Term.holdsEq,Term.valVar]
    simpa [ρ'] using Term.sameVal (p := p) (Sym.lowAt old read) same
  · exact Ghost.elements known rfl (by simpa [ρ'] using good) w inside

theorem learn {entry : List (Option Term)} (ok : capture p f entry site dst value n vers σ = some o)
    (le : N ≤ n) (h : Models p f ℓ N ρ σ s) :
    o.exits = [] ∧ ∃ τ, o.next = some τ ∧ Models p f ℓ N ρ τ s := by
  obtain ⟨u,agree,h⟩ := h
  simp only [capture,Option.bind_eq_bind,Option.bind_eq_some_iff,Static.guarded,Option.pure_def,
    Option.some.injEq] at ok
  obtain ⟨_,low,_,_,⟨x,ws⟩,made,rfl⟩ := ok
  have extended : ∃ u', Agree n u u' ∧ Holds p f ℓ u' ⟨σ.binders ++ [x],σ.facts ++ ws,σ.cur⟩ s := by
    split at made
    · exact copied made low h
    split at made
    · exact Subrange.learned made low h
    split at made
    · exact Binding.learned made low h
    · exact Ghost.sound made low h
  obtain ⟨u',same,after⟩ := extended
  exact ⟨rfl,_,rfl,u',agree.trans (same.less le),after⟩

theorem step {entry : List (Option Term)} {Q : Store → Value → Prop}
    {L : Logic p f Q} {ini : Nat → Image} :
    Steps L entry ini ⟨.Ghost (.Let dst value),site,span⟩ (capture p f entry site dst value) := by
  intro c vers σ o N ρ ℓ ok _ base w next found n s stack h lands
  obtain ⟨_,τ,eq,now⟩ := learn ok base.le h
  refine instruct found (fun _ _ _ _ eq => by cases eq) ?_ ?_ ?_
  · intro e bad
    contradiction
  · intro d ran _ _
    cases ran
    exact ⟨.block next::stack,rfl,fun m le => (lands m le).next τ eq s now⟩
  · intro d v ran someValue _
    cases ran
    contradiction

#print axioms copied
#print axioms learn
#print axioms step
end Makoto.S1.Raw.Full.Goal.Erased.Snapshot
