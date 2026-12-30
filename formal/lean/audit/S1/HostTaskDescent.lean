import HostTaskLevels

/-! A linked declaration can only use effects declared by its caller.
    This composes along mixed chains. A return to the original
    declaration by a nonempty chain precludes a successful review. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192

variable {p : Schema.Program} {f g : Func} {i j n : Nat} {edge : Link}
    {xs : List Stmt} {bs : List UInt8} {b : Raw.Budget} {obs : Machine.Obs}

theorem nativeEffect {op : Intrinsic} {e : Schema.Effect} (ok : review p = .accepted)
    (atF : p.fns[i]? = some f) (body : f.intrinsic = some op) (needs : intrinsic op = some e) :
    e ∈ f.effects := by
  have checks := List.all_eq_true.mp (reviewed ok).2.1 f (List.mem_of_getElem? atF)
  have checked := (Bool.and_eq_true_iff.mp checks).1
  simpa [own,body,needs] using checked

theorem allowed (ok : review p = .accepted) (atF : p.fns[i]? = some f) (hit : edge ∈ edges f) :
    ∃ g, p.fns[edge.target]? = some g ∧
      (edge.kind ≠ .call → Schema.Effect.Thread ∈ f.effects) ∧
      ∀ e ∈ g.effects, e ∈ f.effects := by
  have checks := List.all_eq_true.mp (reviewed ok).2.1 f (List.mem_of_getElem? atF)
  have permit := List.all_eq_true.mp (Bool.and_eq_true_iff.mp checks).2 edge hit
  simp only [permits,Option.any_eq_true,Bool.and_eq_true,List.all_eq_true,
    decide_eq_true_eq] at permit
  obtain ⟨g,found,ordinary,all⟩ := permit
  refine ⟨g,found,?_,all⟩
  intro special
  cases eq : edge.kind <;> simp [threads,eq] at ordinary special
  all_goals first | exact ordinary | exact ordinary.1

inductive Chain (p : Schema.Program) : Nat → Nat → Prop where
  | single {i : Nat} {f : Func} {d : Link}
      (found : p.fns[i]? = some f) (hit : d ∈ edges f) : Chain p i d.target
  | join {i j k : Nat} (first : Chain p i j) (last : Chain p j k) : Chain p i k

theorem Chain.checked (chain : Chain p i j) (ok : review p = .accepted) :
    level p j < level p i ∧ ∃ f g, p.fns[i]? = some f ∧ p.fns[j]? = some g ∧
      ∀ e ∈ g.effects, e ∈ f.effects := by
  induction chain with
  | single atF hit =>
    obtain ⟨_,atG,_,uses⟩ := allowed ok atF hit
    exact ⟨lower ok atF hit,_,_,atF,atG,uses⟩
  | join _ _ left right =>
    obtain ⟨lt,f,g,atF,atG,uses⟩ := left
    obtain ⟨lt',_,h,atG',atH,more⟩ := right
    cases Option.some.inj (atG.symm.trans atG')
    exact ⟨Nat.lt_trans lt' lt,f,h,atF,atH,fun e delivered => uses e (more e delivered)⟩

theorem cycle (chain : Chain p i i) : review p ≠ .accepted := by
  intro ok
  exact (Nat.lt_irrefl _ (chain.checked ok).1)

theorem missing {e : Schema.Effect} (chain : Chain p i j)
    (atF : p.fns[i]? = some f) (atG : p.fns[j]? = some g)
    (requested : e ∈ g.effects) (absent : e ∉ f.effects) : review p ≠ .accepted := by
  intro ok
  obtain ⟨_,_,_,first,last,permits⟩ := chain.checked ok
  cases Option.some.inj (atF.symm.trans first)
  cases Option.some.inj (atG.symm.trans last)
  exact absent (permits e requested)

#print axioms nativeEffect
#print axioms allowed
#print axioms Chain.checked
#print axioms cycle
#print axioms missing
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels
