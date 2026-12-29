import HostCellRelayOpening

/-! In the service phase every scheduler step is a step of the
    reviewed task machine. Refusing the spawn cannot enter the
    worker. The declined conversion is followed by a parent limit. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Relay.Entry.Origin
open Schema Raw.Full Raw.Full.Goal Mutex.Accept
open Mutex (Start Table)
open Constructor Constructor.Entry
open HostReserve.VC.Package.Echo.Parent (emptyObs inputsAt)
open Nested.After.Minimum
set_option autoImplicit false
set_option maxHeartbeats 5600000
set_option maxRecDepth 8192

variable {p : Schema.Program} {f : Func} {o : Heap.Oracle} {m : Mutex.Machine}
    {tape replies : Race.Tape} {chain : Mutex.Chain} {bs : List UInt8}
    {c : Raw.Config Raw.Window} {t : Store} {x y : Point} {n k : Nat}
    {launch z child w : Start} {decl : Func} {deny accept : Post.Config}

variable {r a : Table} {handler : Choices.Service} {state : Choices.State}

abbrev pool (a : Table) : Point := (0,.jobs (.running a))

theorem service (path : Joined.Path (flow p f o m tape) (0,.jobs state) k x) :
    ∃ v, x = (0,.jobs v) ∧ Tasks.Reachable (Race.system p tape o) state v := by
  induction path with
  | here => exact ⟨_,rfl,.refl⟩
  | more _ step ih =>
    obtain ⟨v,rfl,before⟩ := ih
    cases step with
    | service move => exact ⟨_,rfl,.step before move⟩

theorem refusal (rows : Choices.Exhaustive (Race.system p tape o) a z child w deny accept handler)
    (solo : Empty (.running a))
    (path : Joined.Path (flow p f o m tape) (pool (resultPool a z child false)) k x) :
    Alone x ∧ k ≤ 2 := by
  let l := resultPool a z child false
  let b := l.resume 1 10 (Choices.held z false deny)
  have initial : Alone (pool l) := by
    intro i ne
    change (if i = 1 then _ else a.tasks.read i) = _
    rw [if_neg ne]
    exact solo i ne
  have wait : Alone (pool b) := by
    intro i ne
    change (if i = 1 then _ else l.tasks.read i) = _
    rw [if_neg ne]
    exact initial i ne
  rcases path.first with ⟨rfl,rfl⟩|⟨j,y,rfl,next,rest⟩
  · exact ⟨initial,by decide⟩
  cases next with
  | service go =>
    cases (Choices.onlyStep rows.refused).mp go
    rcases rest.first with ⟨rfl,rfl⟩|⟨k,v,rfl,step,after⟩
    · exact ⟨wait,by decide⟩
    cases step with
    | service move =>
      rcases (Choices.Row.step rows.closed).mp move with fire|⟨_,no,_⟩
      · cases fire
        rcases after.first with ⟨rfl,rfl⟩|⟨_,_,_,last,_⟩
        · exact ⟨by trivial,by decide⟩
        cases last with
        | service bad => cases bad
      contradiction

def Forked (p : Schema.Program) (f : Func) (o : Heap.Oracle) (m : Mutex.Machine)
    (tape : Race.Tape) (a : Table) (name : Nat → Nat) (k : Nat) (x : Point) : Prop :=
  ∃ j u, k = 40+j ∧ x = pool u ∧
    Joined.Path (flow p f o m tape) (pool a) j (pool u) ∧
    Station p (Race.system p tape o) name u ∧ Accounted p (Race.system p tape o) name u ∧
    ∀ t, flow p f o m tape (pool u) t →
      ∃ v, t = (0,.jobs v) ∧ Outcome p (Race.system p tape o) name u v

theorem continuation {name : Nat → Nat}
    (secured : Protected p (Race.system p tape o) name 5 a)
    (path : Joined.Path (flow p f o m tape) (pool a) k x) :
    Alone x ∨ Forked p f o m tape a name (40+k) x := by
  obtain ⟨v,rfl,reached⟩ := service path
  cases v with
  | exit | fault => exact .inl trivial
  | running u =>
    obtain ⟨current,counts,advance⟩ := secured.invariant u reached
    refine .inr ⟨k,u,rfl,rfl,path,current,counts,?_⟩
    intro t next
    cases next with
    | service go => exact ⟨_,rfl,advance _ go⟩

#print axioms service
#print axioms refusal
#print axioms continuation
end Makoto.S1.HostLive.StaticFlow.CellStep.Relay.Entry.Origin
