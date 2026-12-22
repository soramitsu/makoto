import OpenLoansReach

/-! The successful path supplies the exact precondition and strict
descent at the next loan call. The facts are obtained from the
regenerated call leaf, even inside a recursive call. -/
namespace Makoto.S1.Mutable.OpenLoans
open Bridge Emit Owned
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000


variable {ds : Table} {id root : Nat} {f : Fn} {old s input : State}
    {c : Site} {inv : Inventory}

theorem leafRule (atFn : ds[id]? = some (.proc f))
    (seen : Live ds id f old (.atom c.step) s) :
    Frame f old s ∧ wp (program ds) (id,old) (code id c.step)
      (fun t x => x = .next ∧ Frame f old t) s := by
  obtain ⟨entry,k,p,out,ρ,done,ok,_,ctx⟩ := seen
  change (do
    let q ← leaf ds id f c.step entry p
    let z ← arm f p q
    return (⟨some z.path,[],z.supply⟩ : Extended.Paths)) = some out at done
  simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
    Option.some.injEq] at done
  obtain ⟨q,step,z,safe,rfl⟩ := done
  have valid : Proved q.supply := (arm_shape safe).2.2.1 ▸ (show Proved z.supply from ok)
  obtain ⟨r,compiled,result⟩ := Option.bind_eq_some_iff.mp step
  change (if p.path.decls.length ≤ r.path.decls.length then some r else none) = some q at result
  split at result
  case isFalse => contradiction
  cases result
  exact ⟨ctx.frame,(emit_sound atFn _ compiled valid).2 ctx
    (fun _ _ h _ => ⟨rfl,h.frame⟩)⟩

def Admitted (ds : Table) (id : Nat) (s : State) := ((program ds).lookup id).pre s

structure Ready (ds : Table) (id : Nat) (f : Fn) (old : State) (c : Site) (s : State) : Prop where
  frame : Frame f old s
  prepared : (prepare c.args s).isSome = true
  admitted : Admitted ds c.callee (incoming c.args s)
  smaller : (program ds).order.less (c.callee,incoming c.args s) (id,old)
  preserved : ∀ t v, ((program ds).lookup c.callee).post (incoming c.args s) t v →
    Frame f old (outgoing c.args c.dst s t v)

theorem ready (m : Matches ds inv) (valid : Valid inv.goals)
    (atFn : ds[id]? = some (.proc f)) (adm : Admitted ds id old)
    (path : At ds id f old c s) : Ready ds id f old c s := by
  have pos : (program ds).lookup id = function id f := by simp [program,atFn]
  rw [Admitted,pos] at adm
  obtain ⟨frame,rule⟩ := leafRule atFn (reached m valid atFn adm path)
  rw [Site.step,code,enabled,wp] at rule
  have hit : (prepare c.args s).isSome = true := by
    cases h : (prepare c.args s).isSome with
    | false => exact False.elim (rule.2 h)
    | true => rfl
  have call := rule.1 hit
  rw [wp] at call
  exact ⟨frame,hit,call.1,(call.2.1 (by rw [pos]; rfl)).2,
    fun t v h => (call.2.2 t v h).2⟩

theorem entered (m : Matches ds inv) (valid : Valid inv.goals)
    (adm : Admitted ds root input) (stack : Stack ds root input id old) :
    Admitted ds id old := by
  induction stack with
  | start => exact adm
  | push _ atFn path ih => exact (ready m valid atFn ih path).admitted

theorem prepend {α : Type} {r : α → α → Prop} {a b z : α}
    (first : r a b) (tail : Relation.TransGen r b z) : Relation.TransGen r a z := by
  induction tail with
  | single last => exact .tail (.single first) last
  | tail _ last ih => exact .tail ih last

theorem descending (m : Matches ds inv) (valid : Valid inv.goals)
    (adm : Admitted ds root input) (stack : Stack ds root input id old) :
    (id,old) = (root,input) ∨
      Relation.TransGen (program ds).order.less (id,old) (root,input) := by
  induction stack with
  | start => exact .inl rfl
  | push prefixRun atFn path ih =>
    have step := (ready m valid atFn (entered m valid adm prefixRun) path).smaller
    refine .inr ?_
    rcases ih with eq | prior
    · rw [eq] at step
      exact .single step
    · exact prepend step prior

#print axioms leafRule
#print axioms ready
#print axioms entered
#print axioms prepend
#print axioms descending
end Makoto.S1.Mutable.OpenLoans
