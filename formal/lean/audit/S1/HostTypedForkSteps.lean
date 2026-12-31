import HostTypedForkBegin
namespace Makoto.S1.Cooperative.Network.Typed.Fork
open Schema
set_option autoImplicit false
set_option maxHeartbeats 5500000
set_option maxRecDepth 8192

variable {C V : Type} {cur : Raw.Cursor C} {p : Schema.Program} {b : Raw.Budget}
    {codes : Codes V} {x : System C V} {cfg : Raw.Config C} {a : Answer V}
    {fid : Nat} {s : Pool V}

variable [DecidableEq V] {id : Nat}

def LocalStep (cur : Raw.Cursor C) (p : Schema.Program) (b : Raw.Budget)
    (x : System C V) (a : Answer V) : Prop :=
  ∃ q, x.stack x.pool.current.id = some q ∧ command cur p q = .ordinary ∧
    (event cur p b x.pool q a).status = .running

/-- Intervening steps in the parent can include branches, loops
    and nested calls. No bound on the length of the list is needed. -/
def LocalSteps (cur : Raw.Cursor C) (p : Schema.Program) (b : Raw.Budget)
    (codes : Codes V) (x : System C V) : List (Answer V) → Prop
  | [] => True
  | a :: xs => LocalStep cur p b x a ∧ LocalSteps cur p b codes (tick cur p b codes x a) xs

theorem keep (pending : Pending cur p fid id x) (one : LocalStep cur p b x a) :
    let y := tick cur p b codes x a
    Pending cur p fid id y ∧ y.pool.current = x.pool.current ∧ y.pool.log = x.pool.log := by
  obtain ⟨live,free,fresh,high,parent,rest,child⟩ := pending
  obtain ⟨q,hit,op,status⟩ := one
  rw [committed live hit,op]
  simp [commit,transit,status,effect,Pending,stacks,live,free,fresh,high,parent,rest,
    Nat.ne_of_gt fresh,child]

theorem through {xs : List (Answer V)} (pending : Pending cur p fid id x)
    (steps : LocalSteps cur p b codes x xs) :
    let y := Network.run cur p b codes x xs
    Pending cur p fid id y ∧ y.pool.current = x.pool.current ∧ y.pool.log = x.pool.log := by
  induction xs generalizing x with
  | nil => exact ⟨pending,rfl,rfl⟩
  | cons a xs ih =>
    obtain ⟨next,who,old⟩ := keep (codes := codes) pending steps.1
    obtain ⟨still,same,log⟩ := ih next steps.2
    exact ⟨still,same.trans who,log.trans old⟩

#print axioms keep
#print axioms through
end Makoto.S1.Cooperative.Network.Typed.Fork
