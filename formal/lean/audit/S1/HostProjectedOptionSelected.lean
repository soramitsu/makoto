import HostProjectedOptionShift

/-! On the matching tag, the semantic interpreter binds the same
    integer as the generator. For None, no payload is read and any
    range in that arm opens its own fresh name. -/
namespace Makoto.S1.HostReserve.Projected.OptionCases
open Schema Raw Full
open Goal.WindowsMeaning
open Goal.WindowsMeaning.Specifications
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

variable {p : Schema.Program} {f : Func} {ρ : Goal.Valuation} {u : Goal.View}
    {E : Goal.Env} {S T : Goal.Scope} {ds : List Goal.Duty} {xs : List Spec} {i : Nat}
    {g : SpecFn} {term : Goal.Term} {ts : List Goal.Term} {b : SpecBinOp}
    {e x y : Spec} {ty : Schema.Ty} {sp : Schema.Span} {m : Goal.Meaning}
    {σ : Goal.Sym} {z : Int} {w : IntTy} {name : String} {pos : Schema.Span}
    {entry : List (Option Goal.Term)} {out : Option Goal.Term} {a : Goal.Term}
    {v : Full.Value} {t : Store} {args : List Full.Value}

def absent (p : Schema.Program) (f : Func) (σ : Goal.Sym)
    (entry : List (Option Goal.Term)) (a : Goal.Term) (y : Spec) :=
  Ensure.includes entry (some a) (σ.assume (no a)) y ||
    path p f ⟨σ.cur,entry,some a,[]⟩ y

variable [m : Goal.Meaning]

theorem trueBranch (selected : u.result = .node .some [.int z]) :
    Goal.mean p u (expr w i name x y pos sp) = Goal.mean p (u.bind i (.int z)) x := by
  simp [expr,Goal.mean,Goal.meanArms,selected,Goal.final,Goal.either,Goal.Matches,Goal.tagged]
  rfl

theorem falseBranch (selected : u.result = .node .none []) :
    Goal.mean p u (expr w i name x y pos sp) = Goal.mean p u y := by
  simp [expr,Goal.mean,Goal.meanArms,selected,Goal.final,Goal.either,Goal.Matches,Goal.tagged]
  rfl

theorem emptyArm (law : Goal.Follows p m) (source : Inputs f u)
    (shown : Goal.Shows p ρ ⟨σ.cur,entry,some a,[]⟩ u)
    (base : Ensure.Ready p ρ σ) (missing : u.result = .node .none [])
    (hit : absent p f σ entry a y = true)
    (made : Goal.defined p ⟨σ.cur,entry,some a,[]⟩ (σ.assume (no a)).scope y = some ds)
    (paid : Duty.Valid p (σ.duties none ds)) :
    Ensure.Reads p u y ∨ Checked p u y := by
  have start : Duty.Ready p ρ σ.scope := ⟨by simp [Goal.Sym.scope],base.2⟩
  have tag : (no a).holds p ρ := by
    simp only [no,Goal.Term.eq,Goal.Term.holdsEq,Goal.Term.valIsSome,shown.result a rfl,missing]
    rfl
  have ready := Duty.assume start tag
  rcases Bool.or_eq_true_iff.mp hit with range|ordinary
  · exact .inl (Ensure.checked (σ := σ.assume (no a)) shown ⟨base.1,ready.2⟩ range made paid)
  obtain ⟨⟨_,_⟩,go,rfl⟩ := Option.map_eq_some_iff.mp made
  exact .inr (followed law source shown ordinary go ready (Duty.used base.1 paid))

theorem presentArm {ws : List Goal.Term} (law : Goal.Follows p m) (source : Inputs f u)
    (shown : Goal.Shows p ρ ⟨σ.cur,entry,some a,[]⟩ u)
    (base : Ensure.Ready p ρ σ) (fresh : Ensure.fresh σ entry (some a) = true)
    (some' : u.result = .node .some [.int z]) (valid : Data.inRange w z = true)
    (wf : Goal.wf p (.Int w) (σ.scope.next (.Int w)) = some ws)
    (hit : path p f ((Goal.Env.mk σ.cur entry (some a) []).bind i (σ.scope.next (.Int w))) x = true)
    (made : Goal.defined p ((Goal.Env.mk σ.cur entry (some a) []).bind i (σ.scope.next (.Int w)))
      (opened σ a w i name ws) x = some ds)
    (paid : Duty.Valid p (σ.duties none ds)) :
    Checked p (u.bind i (.int z)) x := by
  obtain ⟨ready,view,now⟩ := shifted fresh base shown w z
  have actual := view.bind (a := σ.scope.next (.Int w)) i
  rw [now] at actual
  obtain ⟨⟨_,_⟩,go,rfl⟩ := Option.map_eq_some_iff.mp made
  exact followed law (bound source) actual hit go
    (prepared ready now ((view.result a rfl).trans some') valid wf) (Duty.used ready.1 paid)

#print axioms trueBranch
#print axioms falseBranch
#print axioms emptyArm
#print axioms presentArm
end Makoto.S1.HostReserve.Projected.OptionCases
