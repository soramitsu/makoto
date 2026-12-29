import HostCellRelayCells

/-! Quantify over unfinished traces as well as completed work. Each
    continuing step consumes at least one remaining action. The replay
    may still refuse the next worker turn. This is recorded separately
    from a parent running out of time. -/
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
    {k : List (Raw.Frame Raw.Window)} {a u : Table} {q t w : Start} {out : Choices.State}

def left (b : Raw.Budget) (a : Table) : Nat :=
  match a.tasks.read 2 with
  | some (.live _ w) => b.steps - w.ctrl.ticks
  | _ => 0

theorem decreases (ok : Continuous.Rounds.next p b a = some u) : left b u < left b a := by
  obtain ⟨w,live,event⟩ := (Continuous.Rounds.turn ok).event
  rcases Continuous.Rounds.advances event with ⟨q,read,larger,limit⟩|⟨read,paid⟩
  · simp only [left,live,read]; omega
  simp only [left,live,read]; omega

structure Stable (p : Schema.Program) (f : Func) (k : List (Raw.Frame Raw.Window))
    (name : Nat → Nat) (b : Raw.Budget) (q t : Start) (r : Nat) (a : Table) : Prop where
  action : Change p b name q t
  owners : Aligned (Owners.view name) (book name a) a.tasks
  index : 2 < a.tasks.next
  vacant : ∀ i, i ≠ 1 → i ≠ 2 → a.tasks.read i = none
  current : Outcome p f k cells b a
  payloads : Payloads a
  parent : (a.tasks.read 1 = some (.live 10 q) ∧ r = left b a + 2) ∨
    (a.tasks.read 1 = some (.live 10 t) ∧ r = left b a + 1)

theorem Stable.enabled (h : Stable p f k name b q t r a) :
    0 < r ∧ ∃ s, Tasks.Step (mixed p b) (.running a) s := by
  rcases h.parent with ⟨live,rfl⟩|⟨live,rfl⟩
  · exact ⟨by omega,_,.schedule live (by rw [h.action.move]; exact .next)⟩
  exact ⟨by omega,_,.schedule live (by rw [h.action.cutoff]; exact .fault)⟩

def Refused (p : Schema.Program) (b : Raw.Budget) (a : Table) :=
  (∃ w, a.tasks.read 2 = some (.live 14 w)) ∧ Continuous.Rounds.next p b a = none

def Result (p : Schema.Program) (f : Func) (k : List (Raw.Frame Raw.Window)) (name : Nat → Nat)
    (b : Raw.Budget) (q t : Start) (r : Nat) (a : Table) (out : Choices.State) :=
  out = .fault .limit ∨ (out = .fault .invalid ∧ Refused p b a) ∨
  ∃ j v, out = .running v ∧ j < r ∧ Stable p f k name b q t j v ∧
    Update (Owners.view name) (book name a) a.tasks (book name v) v.tasks ∧
    ((a.tasks.read 1 = some (.live 10 q) ∧ v = a.resume 1 10 t) ∨
      Continuous.Rounds.next p b a = some v)

theorem Stable.parentStep (h : Stable p f k name b q t r a)
    (act : Choices.Chosen (mixed p b) a 1 out) : Result p f k name b q t r a out := by
  rcases h.parent with ⟨live,rfl⟩|⟨live,rfl⟩
  · obtain ⟨edit,held,_⟩ := retained h.action (Nat.lt_trans (by decide : 1 < 2) h.index)
      live h.owners
    refine .inr (.inr ⟨left b a+1,a.resume 1 10 t,((move h.action live).1 _).mp act,
      by omega,?_,edit,.inl ⟨live,rfl⟩⟩)
    refine ⟨h.action,held,h.index,?_,h.current,⟨h.payloads.mutex,h.payloads.counter⟩,.inr ⟨rfl,rfl⟩⟩
    intro i first second
    simp [Tasks.Pool.resume,Tasks.Table.put,first,h.vacant i first second]
  exact .inl (((cutoff h.action live).1 _).mp act)

theorem Stable.workerStep (h : Stable p f k name b q t r a)
    (act : Choices.Chosen (mixed p b) a 2 out) : Result p f k name b q t r a out := by
  rcases h.current with ⟨w,live,ready⟩|⟨done,_⟩
  · cases go : Continuous.Rounds.next p b a with
    | none => exact .inr (.inl ⟨(h.payloads.refused ready live go _).mp act,⟨w,live⟩,go⟩)
    | some v =>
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
      have prior := other 1 (by decide)
      have lt := decreases go
      have index : 2 < v.tasks.next := by rw [Registry.workerOnly one]; exact h.index
      have vacant := fun i first second => (other i second).trans (h.vacant i first second)
      have state := turn ready live go
      have payload := h.payloads.after ready live go
      have actual := (worker ready live go _).mp act
      rcases h.parent with ⟨read,rfl⟩|⟨read,rfl⟩
      · exact .inr (.inr ⟨left b v+2,v,actual,by omega,⟨h.action,covered billing,index,vacant,
          state,payload,.inl ⟨prior.trans read,rfl⟩⟩,edit,.inr go⟩)
      exact .inr (.inr ⟨left b v+1,v,actual,by omega,⟨h.action,covered billing,index,vacant,
        state,payload,.inr ⟨prior.trans read,rfl⟩⟩,edit,.inr go⟩)
  obtain ⟨_,_,read,_⟩ := act
  cases Option.some.inj (read.symm.trans done)

theorem Stable.advance (h : Stable p f k name b q t r a)
    (step : Tasks.Step (mixed p b) (.running a) out) : Result p f k name b q t r a out := by
  cases step with
  | @schedule _ i tag w _ live fire =>
    by_cases first : i = 1
    · subst i; exact h.parentStep ⟨tag,w,live,fire⟩
    by_cases second : i = 2
    · subst i; exact h.workerStep ⟨tag,w,live,fire⟩
    rw [h.vacant i first second] at live
    contradiction

#print axioms decreases
#print axioms Stable.enabled
#print axioms Stable.parentStep
#print axioms Stable.workerStep
#print axioms Stable.advance
end Makoto.S1.HostLive.StaticFlow.CellStep.Relay.Schedule
