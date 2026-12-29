import HostCellRelayInsert

/-! A completed worker trace supplies a bound for every schedule.
    A parent conversion and every worker turn consume one unit.
    The only remaining parent action is its actual limit fault. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Relay.Schedule
open Schema Raw.Full Mutex.Accept
open Mutex (Start Table)
open HostReserve.VC.Package.Echo.Parent
open Worker.Joint.Single (cells)
open SharedHeap.Schedule
open Owners (forkedTable)
set_option autoImplicit false
set_option maxHeartbeats 5600000
set_option maxRecDepth 8192

variable {p : Schema.Program} {f : Func} {b : Raw.Budget} {r : Nat} {name : Nat → Nat}
    {k : List (Raw.Frame Raw.Window)} {a u : Table} {q t : Start} {out : Choices.State}

structure Pending (p : Schema.Program) (f : Func) (k : List (Raw.Frame Raw.Window))
    (name : Nat → Nat) (b : Raw.Budget) (q t : Start) (r : Nat) (a : Table) : Prop where
  parent : Change p b name q t
  owners : Aligned (Owners.view name) (book name a) a.tasks
  index : 2 < a.tasks.next
  vacant : ∀ i, i ≠ 1 → i ≠ 2 → a.tasks.read i = none
  current : Outcome p f k cells b a
  remaining : ∃ n u, Continuous.Rounds.trace p b n a = some u ∧
    u.tasks.read 2 = some (.done 14 Raw.Full.unit) ∧
    ((a.tasks.read 1 = some (.live 10 q) ∧ r = n+2) ∨
     (a.tasks.read 1 = some (.live 10 t) ∧ r = n+1))

theorem Pending.enabled (h : Pending p f k name b q t r a) :
    0 < r ∧ ∃ s, Tasks.Step (mixed p b) (.running a) s := by
  obtain ⟨_,_,_,_,parent⟩ := h.remaining
  rcases parent with ⟨live,rfl⟩|⟨live,rfl⟩
  · exact ⟨by omega,_,.schedule live (by rw [h.parent.move]; exact .next)⟩
  exact ⟨by omega,_,.schedule live (by rw [h.parent.cutoff]; exact .fault)⟩

def Progress (p : Schema.Program) (f : Func) (k : List (Raw.Frame Raw.Window))
    (name : Nat → Nat) (b : Raw.Budget) (q t : Start) (r : Nat)
    (a : Table) (out : Choices.State) :=
  out = .fault .limit ∨ ∃ j v, out = .running v ∧ r = j+1 ∧
    Pending p f k name b q t j v ∧
    Update (Owners.view name) (book name a) a.tasks (book name v) v.tasks

theorem Pending.parentStep (h : Pending p f k name b q t r a)
    (act : Choices.Chosen (mixed p b) a 1 out) : Progress p f k name b q t r a out := by
  obtain ⟨n,u,ran,done,parent⟩ := h.remaining
  rcases parent with ⟨live,rfl⟩|⟨live,rfl⟩
  · obtain ⟨edit,held,_⟩ := retained h.parent (Nat.lt_trans (by decide : 1 < 2) h.index)
      live h.owners
    refine .inr ⟨n+1,a.resume 1 10 t,((move h.parent live).1 _).mp act,rfl,?_,edit⟩
    refine ⟨h.parent,held,h.index,?_,h.current,n,u.resume 1 10 t,?_,done,.inr ⟨rfl,rfl⟩⟩
    · intro i left right
      simp [Tasks.Pool.resume,Tasks.Table.put,left,h.vacant i left right]
    rw [commute p b n a (by decide : 1 ≠ 2),ran]; rfl
  exact .inl (((cutoff h.parent live).1 _).mp act)

theorem Pending.workerStep (h : Pending p f k name b q t r a)
    (act : Choices.Chosen (mixed p b) a 2 out) : Progress p f k name b q t r a out := by
  obtain ⟨n,u,ran,done,parent⟩ := h.remaining
  rcases h.current with ⟨w,live,ready⟩|⟨finished,_⟩
  · cases n with
    | zero =>
      cases ran
      cases Option.some.inj (done.symm.trans live)
    | succ n =>
      rw [Continuous.Rounds.trace] at ran
      obtain ⟨v,go,rest⟩ := Option.bind_eq_some_iff.mp ran
      have old : book name a = forkedTable name := by rw [book,live]
      have owners := h.owners
      rw [old] at owners
      have one : Continuous.Rounds.trace p b 1 a = some v := by
        rw [Continuous.Rounds.trace,go]; rfl
      have billing := Registry.account ready h.index live owners one
      have edit : Update (Owners.view name) (book name a) a.tasks (book name v) v.tasks := by
        rw [old]
        rcases billing with ⟨_,now,_,step,_⟩|⟨now,_,_,_,step,_⟩ <;> rw [book,now] <;> exact step
      have other := (Continuous.Rounds.turn go).other
      have prior : v.tasks.read 1 = a.tasks.read 1 := other 1 (by decide)
      refine .inr ⟨r-1,v,(worker ready live go _).mp act,by have := h.enabled.1; omega,
        ⟨h.parent,covered billing,?_,?_,turn ready live go,n,u,rest,done,?_⟩,edit⟩
      · rw [Registry.workerOnly one]; exact h.index
      · exact fun i left right => (other i right).trans (h.vacant i left right)
      rw [prior]
      rcases parent with ⟨read,rfl⟩|⟨read,rfl⟩
      · exact .inl ⟨read,rfl⟩
      exact .inr ⟨read,rfl⟩
  obtain ⟨_,_,read,_⟩ := act
  cases Option.some.inj (read.symm.trans finished)

theorem Pending.advance (h : Pending p f k name b q t r a)
    (step : Tasks.Step (mixed p b) (.running a) out) : Progress p f k name b q t r a out := by
  cases step with
  | @schedule _ i tag w _ live fire =>
    by_cases left : i = 1
    · subst i; exact h.parentStep ⟨tag,w,live,fire⟩
    by_cases right : i = 2
    · subst i; exact h.workerStep ⟨tag,w,live,fire⟩
    rw [h.vacant i left right] at live
    contradiction

#print axioms Pending.enabled
#print axioms Pending.parentStep
#print axioms Pending.workerStep
#print axioms Pending.advance
end Makoto.S1.HostLive.StaticFlow.CellStep.Relay.Schedule
