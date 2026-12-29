import HostCellRelayParent

/-! Insert the parent conversion anywhere among successful worker
    turns, including after completion. Show exactly which table the
    scheduler reaches, and preserve ownership at the insertion. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Relay.Schedule
open Schema Raw.Full Mutex.Accept
open Mutex (Start Table)
open HostReserve.VC.Package.Echo.Parent
open Worker.Joint.Single (cells)
open SharedHeap.Schedule
open Owners (forkedTable)
set_option autoImplicit false
set_option maxHeartbeats 5800000
set_option maxRecDepth 8192

variable {p : Schema.Program} {f : Func} {b : Raw.Budget} {m n : Nat} {name : Nat → Nat}
    {k : List (Raw.Frame Raw.Window)} {a u v : Table} {w q t : Start}

def order (machine : Mutex.Machine) (m n : Nat) (a : Table) (out : Choices.State) :=
  ∃ before after, Continuous.Rounds.Selected machine m a (.running before) ∧
    Choices.Chosen machine before 1 (.running after) ∧
    Continuous.Rounds.Selected machine n after out

structure Insertion (p : Schema.Program) (f : Func) (k : List (Raw.Frame Raw.Window))
    (name : Nat → Nat) (b : Raw.Budget) (t : Start) (m n : Nat) (a v u : Table) : Prop where
  before : Continuous.Rounds.trace p b m a = some v
  first : Selected p b m a v
  prior : Registry.Account p f k name b a v
  action : ∀ out, Choices.Chosen (mixed p b) v 1 out ↔ out = .running (v.resume 1 10 t)
  select : ∀ d, Tasks.Selection.select (mixed p b) v 1 d = some (v.resume 1 10 t)
  edit : Update (Owners.view name) (book name v) v.tasks
    (book name (v.resume 1 10 t)) (v.resume 1 10 t).tasks
  aligned : Aligned (Owners.view name) (book name (v.resume 1 10 t)) (v.resume 1 10 t).tasks
  same : ∀ id, (Owners.view name).count (v.resume 1 10 t).tasks id = (Owners.view name).count v.tasks id
  suffix : Continuous.Rounds.trace p b n (v.resume 1 10 t) = some (u.resume 1 10 t)
  last : Selected p b n (v.resume 1 10 t) (u.resume 1 10 t)
  balance : 0 < n → Registry.Account p f k name b (v.resume 1 10 t) (u.resume 1 10 t)
  stopped : ∀ out, Choices.Chosen (mixed p b) (u.resume 1 10 t) 1 out ↔ out = .fault .limit

theorem insert (action : Change p b name q t) (parent : a.tasks.read 1 = some (.live 10 q))
    (ready : Guarded p f k cells w) (idx : 2 < a.tasks.next)
    (live : a.tasks.read 2 = some (.live 14 w))
    (aligned : Aligned (Owners.view name) (forkedTable name) a.tasks)
    (ok : Continuous.Rounds.trace p b (m+n) a = some u) :
    ∃ v, Insertion p f k name b t m n a v u := by
  obtain ⟨v,head,tail,prior,_⟩ := Registry.splitAt ready idx live aligned ok
  have current := ((Continuous.Rounds.play head).other 1 (by decide)).trans parent
  have inRange : 1 < v.tasks.next := by
    rw [Registry.workerOnly head]
    exact Nat.lt_trans (show 1 < 2 by decide) idx
  obtain ⟨step,selected⟩ := move action current
  obtain ⟨edit,held,count⟩ := retained action inRange current (covered prior)
  have first := workers (.inl ⟨w,live,ready⟩) head
  have replay : Continuous.Rounds.trace p b n (v.resume 1 10 t) = some (u.resume 1 10 t) := by
    rw [commute p b n v (by decide : 1 ≠ 2),tail]; rfl
  have preserved : Outcome p f k cells b (v.resume 1 10 t) :=
    repeated (u := v) (.inl ⟨w,live,ready⟩) head
  have last := workers preserved replay
  refine ⟨v,head,first,prior,step,selected,edit,held,count,replay,last,?_,
    (cutoff (a := u.resume 1 10 t) action rfl).1⟩
  intro pos
  rcases preserved with ⟨x,seen,keep⟩|⟨done,_⟩
  · rw [book,seen] at held
    have bound : 2 < v.tasks.next := by rw [Registry.workerOnly head]; exact idx
    exact Registry.account (a := v.resume 1 10 t) keep bound seen held replay
  cases n with
  | zero => omega
  | succ n =>
    rw [Continuous.Rounds.trace,(Continuous.Rounds.finish done).1] at replay
    contradiction

theorem Insertion.exactOrder (run : Insertion p f k name b t m n a v u) :
    (∀ out, order (mixed p b) m n a out ↔ out = .running (u.resume 1 10 t)) ∧
    Tasks.Reachable (mixed p b) (.running a) (.running (u.resume 1 10 t)) := by
  constructor
  · intro out
    constructor
    · rintro ⟨_,_,before,act,after⟩
      cases (run.first.actual _).mp before
      cases (run.action _).mp act
      exact (run.last.actual out).mp after
    · rintro rfl
      exact ⟨v,v.resume 1 10 t,(run.first.actual _).mpr rfl,(run.action _).mpr rfl,
        (run.last.actual _).mpr rfl⟩
  obtain ⟨_,_,live,fire⟩ := (run.action _).mpr rfl
  exact run.last.extend _ (.step (run.first.extend _ .refl) (.schedule live fire))

#print axioms insert
#print axioms Insertion.exactOrder
end Makoto.S1.HostLive.StaticFlow.CellStep.Relay.Schedule
