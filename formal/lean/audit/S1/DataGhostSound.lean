import DataGhostBind
import DataGoalModel

/-! A snapshot extends the valuation with the current value of a slice.
    It preserves the store and the map used by every executable operand. -/
namespace Makoto.S1.Raw.Full.Goal.Ghost
open Schema
set_option autoImplicit false
set_option maxHeartbeats 1000000

variable {f : Func} {dst src : Nat} {value : Spec} {t : Ty}

/-- Every reachable typed store keeps a hole at a ghost coordinate. -/
theorem emptySlot {p : Program} {s : Store} {d : LocalDecl} (shape : typed p f s = true)
    (decl : f.locals[dst]? = some d) (ghost : ghostSlot d = true) : s.locals[dst]? = some empty := by
  have lt : dst < s.locals.length := by
    have size := (Bool.and_eq_true_iff.mp shape).1
    rw [beq_iff_eq.mp size]
    exact (List.getElem?_eq_some_iff.mp decl).choose
  have present := List.getElem?_eq_getElem lt
  have seen := Static.zipAll.mp (Bool.and_eq_true_iff.mp shape).2 dst _ _ present decl
  exact (Static.ghostEmpty ghost (Static.fitsHas seen)).2 ▸ present

theorem declared (ok : Static.snapshotView f dst value = some (src,t)) :
    f.params.length ≤ dst ∧
    (∃ d, f.locals[dst]? = some d ∧ d.ghost = true ∧ d.isMutable = false ∧ d.ty = .Seq t) ∧
    (∃ s, f.locals[src]? = some s ∧ s.ghost = false ∧ s.ty = .Slice t) := by
  simp only [Static.snapshotView,Option.bind_eq_bind,Option.bind_eq_some_iff,Static.guarded,Option.pure_def,
    Option.some.injEq,Prod.mk.injEq] at ok
  obtain ⟨⟨i,u⟩,_,d,decl,s,slot,_,dest,_,from',rfl,rfl⟩ := ok
  exact ⟨dest.1,⟨d,decl,dest.2⟩,⟨s,slot,from'⟩⟩

variable [Meaning] {p : Program} {ρ : Valuation}

/-- Obtain precisely the element conditions of a sequence from the
    slice condition. No bound on a general sequence is assumed. -/
theorem elements {a : Term} {ws : List Term} (known : told p (.Seq t) a = some ws)
    (names : a.clear 0 = true) (fit : Fit p true (.Slice t) (a.val p ρ)) :
    ∀ w ∈ ws, w.holds p ρ := by
  simp only [told,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at known
  obtain ⟨body,known,rfl⟩ := known
  let x := Term.var (.bound 0)
  let all := Term.forEach 0 .MathInt [.le (.int 0) x,.lt x (.len a)] body
  let conditions := [Term.le (.int 0) (.len a),.le (.len a) (.int (most p t)),all]
  have made : condition p (.Slice t) a = some (.both conditions) := by
    simp [condition,known,conditions,all,x]
  have ok := (conditionRight made names fit.loose).mpr fit
  have yes : all.holds p ρ := (bothHolds.mp ok) all (by simp [conditions])
  split
  · simp
  · intro w h
    cases List.mem_singleton.mp h
    exact yes

variable {ℓ : Nat → Nat} {σ : Sym} {s : Store} {n : Nat} {vers : List Nat} {x : Var} {ws : List Term}

/-- The fresh logical name needs no runtime update. All previously proved
    facts and the simulated current values survive the change of valuation. -/
theorem sound (ok : bind p f n vers σ.cur dst value = some (x,ws))
    (old : σ.low n = true) (h : Holds p f ℓ ρ σ s) :
    ∃ ρ', Agree n ρ ρ' ∧ Holds p f ℓ ρ' ⟨σ.binders ++ [x],σ.facts ++ ws,σ.cur⟩ s := by
  simp only [bind,Option.bind_eq_bind,Option.bind_eq_some_iff,Static.guarded,Option.pure_def,
    Option.some.injEq,Prod.mk.injEq] at ok
  obtain ⟨⟨src,t⟩,right,_,_,v,read,rest,known,rfl,rfl⟩ := ok
  obtain ⟨d,decl,_,ty⟩ := (declared right).2.2
  obtain ⟨d',_,decl',_,fit,_⟩ := h.sim src v read
  rw [decl] at decl'
  cases decl'
  rw [ty] at fit
  let ρ' := ρ.with (.free n (.Slice t)) (v.val p ρ)
  have same : Agree n ρ ρ' := Agree.refl.fresh (Nat.le_refl _)
  have prev := h.move old same (h.fine.with fit.loose)
  refine ⟨ρ',same,prev.fine,fun w inside => ?_,prev.sim,prev.shape,prev.long⟩
  rcases List.mem_append.mp inside with inside | inside
  · exact prev.facts w inside
  rcases List.mem_cons.mp inside with rfl | inside
  · rw [Term.holdsEq,Term.valVar]
    simpa [ρ'] using Term.sameVal (p := p) (Sym.lowAt old read) same
  · exact elements known rfl (by simpa [ρ'] using fit) w inside

#print axioms emptySlot
#print axioms sound
end Makoto.S1.Raw.Full.Goal.Ghost
