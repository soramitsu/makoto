import HostTypedForkInstruction
namespace Makoto.S1.Cooperative.Network.Typed.Fork
open Schema
set_option autoImplicit false
set_option maxHeartbeats 5500000
set_option maxRecDepth 8192

variable {C V : Type} {cur : Raw.Cursor C} {p : Schema.Program} {b : Raw.Budget}
    {codes : Codes V} {x : System C V} {cfg : Raw.Config C} {a : Answer V}
    {fid : Nat} {s : Pool V}

variable [DecidableEq V]

theorem committed (live : x.pool.stop = .live)
    (atPC : x.stack x.pool.current.id = some cfg) :
    tick cur p b codes x a = commit cur p codes x a (command cur p cfg)
      (event cur p b x.pool cfg a) := by
  simp only [tick,live,atPC,event]

theorem forked (live : x.pool.stop = .live) (atPC : x.stack x.pool.current.id = some cfg)
    (what : command cur p cfg = .spawn fid) (paid : a.localStep.failed = false)
    (room : x.pool.spent + 1 ≤ b.steps) :
    let y := tick cur p b codes x a
    y.pool = spawn {x.pool with spent := x.pool.spent + 1} a.allocation ∧
    y.stack x.pool.current.id = some (event cur p b x.pool cfg a).state ∧
    ∀ i, i ≠ x.pool.current.id → y.stack i =
      if y.pool.next ≠ x.pool.next ∧ i = x.pool.next
      then Raw.beginAt cur p fid else x.stack i := by
  obtain ⟨charge,step⟩ := issued (p := p) (cfg := cfg) (cur := cur) (.inl ⟨fid,what⟩) paid room
  rw [what] at step
  change (event cur p b x.pool cfg a).status = .running at step
  rw [committed live atPC,what]
  simp only [commit,step,transit,effect,charge,stacks]
  exact ⟨trivial,by simp,fun i away => by simp [away]⟩

/-- The pending child has no result. The current parent continues
    to run, and only a switch can change the active thread. -/
def Pending (cur : Raw.Cursor C) (p : Schema.Program) (fid id : Nat)
    (x : System C V) : Prop :=
  x.pool.stop = .live ∧ x.pool.locks = [] ∧ x.pool.current.id < id ∧ 1 < id ∧
    x.pool.current.result = none ∧ x.pool.rest = [⟨{id},()⟩] ∧
    x.stack id = Raw.beginAt cur p fid

theorem alone (live : x.pool.stop = .live) (atPC : x.stack x.pool.current.id = some cfg)
    (what : command cur p cfg = .spawn fid) (paid : a.localStep.failed = false)
    (room : x.pool.spent + 1 ≤ b.steps) (clear : x.pool.locks = []) (solo : x.pool.rest = [])
    (openParent : x.pool.current.result = none) (fresh : x.pool.current.id < x.pool.next)
    (high : 1 < x.pool.next) :
    let y := tick cur p b codes x a
    if a.allocation then
      Pending cur p fid x.pool.next y ∧ y.pool.log =
        (x.pool.current.id,.handle (some x.pool.next)) :: x.pool.log
    else
      y.pool = answer {x.pool with spent := x.pool.spent + 1} (.handle none) ∧
      ∀ i, i ≠ x.pool.current.id → y.stack i = x.stack i := by
  obtain ⟨pool,_,other⟩ := forked (codes := codes) live atPC what paid room
  cases grant : a.allocation
  · simp [grant,spawn] at pool
    refine ⟨pool,fun i ne => ?_⟩
    rw [other i ne,pool]
    simp [answer]
  · simp [grant,spawn,liveOthers,solo] at pool
    simp only [↓reduceIte,Pending,pool,other _ (Nat.ne_of_gt fresh)]
    simp [answer,save,live,clear,openParent,fresh,high]

#print axioms committed
#print axioms forked
#print axioms alone
end Makoto.S1.Cooperative.Network.Typed.Fork
