import HostCellRelayScanVerdict
import HostCellRelayBudget

/-! Follow only decisions selecting the dispatched service. The
    registry, worker call stack and payload types are preserved
    through every accepted round. Each round charges the actual
    worker budget even when the parent has no time remaining. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Relay.Entry.Socket
open Schema Raw.Full Raw.Full.Goal Mutex.Accept
open Mutex (Start Table generic)
open Constructor.Entry.Transcript (agrees later unused)
open HostReserve.VC.Package.Echo.Parent (emptyObs grant root)
open Worker.Joint.Single (cells)
set_option autoImplicit false
set_option maxHeartbeats 5600000
set_option maxRecDepth 8192


open SharedHeap.Schedule
open Owners (pair forkedTable baseTable)
open Schedule (left book mixed Payloads)
open Continuous.Rounds (trace next)
variable {p : Schema.Program} {s : Mutex.Chain} {f g : Func} {q u v z w child : Start}
    {xs : List Nat} {n : Nat} {o : Heap.Oracle} {rs : Race.Tape}
    {k : List (Raw.Frame Raw.Window)} {name : Nat → Nat} {b : Raw.Budget}
    {a r t : Table} {out : Choices.State}

structure Operating (p : Schema.Program) (f : Func) (k : List (Raw.Frame Raw.Window))
    (name : Nat → Nat) (b : Raw.Budget) (a : Table) : Prop where
  current : Relay.Outcome p f k cells b a
  index : 2 < a.tasks.next
  owners : Aligned (Owners.view name) (book name a) a.tasks
  payloads : Payloads a

theorem Operating.after (h : Operating p f k name b a) (go : next p b a = some r) :
    Operating p f k name b r ∧
    Update (Owners.view name) (book name a) a.tasks (book name r) r.tasks := by
  rcases h.current with ⟨w,live,ready⟩|⟨done,_⟩
  · have one : trace p b 1 a = some r := by rw [trace,go]; rfl
    have old : book name a = forkedTable name := by rw [book,live]
    have owners := h.owners
    rw [old] at owners
    have account := Registry.account ready h.index live owners one
    refine ⟨⟨Relay.turn ready live go,?_,Schedule.covered account,
      h.payloads.after ready live go⟩,?_⟩
    · rw [Registry.workerOnly one]
      exact h.index
    rw [old]
    rcases account with ⟨_,now,_,step,_⟩|⟨now,_,_,_,step,_⟩ <;> rw [book,now] <;> exact step
  rw [(Continuous.Rounds.finish done).1] at go
  contradiction

theorem Operating.ran (h : Operating p f k name b a) (ok : trace p b n a = some r) :
    Operating p f k name b r ∧ n + left b r ≤ left b a ∧
      Schedule.Selected p b n a r ∧ ∀ i, i ≠ 2 → r.tasks.read i = a.tasks.read i := by
  refine ⟨?_,?_,Schedule.workers h.current ok,(Continuous.Rounds.play ok).other⟩
  · induction n generalizing a with
    | zero => cases ok; exact h
    | succ n ih =>
      rw [trace] at ok
      obtain ⟨_,go,tail⟩ := Option.bind_eq_some_iff.mp ok
      exact ih (h.after go).1 tail
  induction n generalizing a with
  | zero => cases ok; simp
  | succ n ih =>
    rw [trace] at ok
    obtain ⟨_,go,tail⟩ := Option.bind_eq_some_iff.mp ok
    have first := Schedule.decreases go
    have rest := ih (h.after go).1 tail
    omega

theorem Operating.chosen (h : Operating p f k name b a) :
    Choices.Chosen (mixed p b) a 2 (.running r) ↔ next p b a = some r := by
  rcases h.current with ⟨_,live,ready⟩|⟨done,_⟩
  · exact h.payloads.running ready live
  rw [(Continuous.Rounds.finish done).1]
  constructor
  · rintro ⟨_,_,live,_⟩
    cases Option.some.inj (live.symm.trans done)
  intro no
  contradiction

theorem Operating.selected (h : Operating p f k name b a) :
    Continuous.Rounds.Selected (mixed p b) n a (.running r) ↔ trace p b n a = some r := by
  refine ⟨?_,fun ok => ((h.ran ok).2.2.1.actual _).mpr rfl⟩
  intro ran
  induction n generalizing a with
  | zero => cases ran; rfl
  | succ n ih =>
    rw [trace]
    cases n with
    | zero => rw [h.chosen.mp ran]; rfl
    | succ n =>
      obtain ⟨u,chosen,tail⟩ := ran
      have go := h.chosen.mp chosen
      rw [go,Option.bind_some]
      exact ih (h.after go).1 tail

#print axioms Operating.after
#print axioms Operating.ran
#print axioms Operating.chosen
#print axioms Operating.selected
end Makoto.S1.HostLive.StaticFlow.CellStep.Relay.Entry.Socket
