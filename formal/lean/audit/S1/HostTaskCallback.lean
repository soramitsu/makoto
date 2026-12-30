import HostTaskLevelReach

/-! The divergence rule distinguishes synchronous calls, lock
    callbacks and detached work. Even a diverging caller must enter a
    total callback. Nothing here promises that a worker returns. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Callback
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192

variable {p : Schema.Program} {f g : Func} {i j n : Nat} {edge : Link}
    {bs : List UInt8} {b : Raw.Budget} {obs : Machine.Obs}


def Restricted (f : Func) : Prop :=
  f.mayDiverge = false ∧ ∀ e ∈ f.effects, e = Schema.Effect.Alloc

def accepts (f g : Func) : Kind → Bool
  | .call => f.mayDiverge || !g.mayDiverge
  | .spawn => g.body.isSome
  | .lock => g.body.isSome && !g.mayDiverge &&
      g.effects.all (fun e => decide (e = Schema.Effect.Alloc))

def inspect (p : Schema.Program) : Bool :=
  permissions p && p.fns.all fun f =>
    (edges f).all fun d => (p.fns[d.target]?).any fun g => accepts f g d.kind

theorem link (ok : inspect p = true) (slot : p.fns[i]? = some f)
    (present : edge ∈ edges f) :
    ∃ g, p.fns[edge.target]? = some g ∧ accepts f g edge.kind = true ∧
      (edge.kind ≠ .call → Schema.Effect.Thread ∈ f.effects) ∧
      ∀ e ∈ g.effects, e ∈ f.effects := by
  obtain ⟨effects,policy⟩ := Bool.and_eq_true_iff.mp ok
  have mem := List.mem_of_getElem? slot
  have rights := (Bool.and_eq_true_iff.mp (List.all_eq_true.mp effects f mem)).2
  have permit := List.all_eq_true.mp rights edge present
  have checked := List.all_eq_true.mp (List.all_eq_true.mp policy f mem) edge present
  simp only [permits,Option.any_eq_true,Bool.and_eq_true,List.all_eq_true,
    decide_eq_true_eq] at permit
  obtain ⟨g,found,ordinary,all⟩ := permit
  refine ⟨g,found,by simpa [found] using checked,?_,all⟩
  intro special
  cases eq : edge.kind <;> simp [threads,eq] at ordinary special
  all_goals first | exact ordinary | exact ordinary.1

theorem body (ok : inspect p = true) (slot : p.fns[i]? = some f)
    (present : edge ∈ edges f) (locked : edge.kind = .lock) :
    ∃ g, p.fns[edge.target]? = some g ∧ g.body.isSome = true ∧ Restricted g := by
  obtain ⟨g,found,policy,_⟩ := link ok slot present
  simp only [locked,accepts,Bool.and_eq_true,List.all_eq_true,
    decide_eq_true_eq] at policy
  exact ⟨g,found,policy.1.1,by simpa using policy.1.2,policy.2⟩

theorem inheritCall (ok : inspect p = true) (slot : p.fns[i]? = some f)
    (quiet : Restricted f) (present : edge ∈ edges f) :
    edge.kind = .call ∧ ∃ g, p.fns[edge.target]? = some g ∧ Restricted g := by
  obtain ⟨g,found,policy,thread,uses⟩ := link ok slot present
  have plain : edge.kind = .call := by
    apply Classical.byContradiction
    intro other
    cases quiet.2 _ (thread other)
  refine ⟨plain,g,found,?_,fun e mem => quiet.2 _ (uses _ mem)⟩
  simpa [accepts,plain,quiet.1] using policy

theorem descendants (ok : inspect p = true) (chain : Chain p i j)
    (slot : p.fns[i]? = some f) (quiet : Restricted f) :
    ∃ g, p.fns[j]? = some g ∧ Restricted g := by
  induction chain generalizing f with
  | single h member =>
    cases Option.some.inj (h.symm.trans slot)
    exact (inheritCall ok h quiet member).2
  | join _ _ first last =>
    obtain ⟨_,next,held⟩ := first slot quiet
    exact last next held

#print axioms link
#print axioms body
#print axioms inheritCall
#print axioms descendants
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Callback
