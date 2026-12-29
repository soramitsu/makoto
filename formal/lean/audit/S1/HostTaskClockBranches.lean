import HostTaskClockHandles

/-! After a successful check the scheduler may still deny the spawn.
    On a grant it may choose either the parent conversion or the worker
    entry first. Retain the complete suffix from each of these choices. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Clock
open Schema Raw.Full Raw.Full.Goal
open HostReserve.VC (actual)
open HostReserve.VC.Package.Echo.Parent (root grant emptyObs)
set_option autoImplicit false
set_option maxHeartbeats 5400000
set_option maxRecDepth 8192

variable {p : Schema.Program} {bs : List UInt8} {q : Mutex.Start} {d : Request}
    {rest : Mutex.Machine} {why : Raw.Full.Fault} {drivers : Drivers}

open Mutex.Accept
open Transcript.Startup (After JobSafe)
variable {a : HostBox.Request emptyObs} {worker : Raw.Budget} {s : Setup}
    {n : Nat} {x : Delivery} {m : Mutex.Machine} {r left right : Mutex.Table}
    {f : Func}

theorem twoChoices (different : ∀ y, Tasks.Step m (.running r) y ↔
    y = .running left ∨ y = .running right) :
    After m (.running r) (JobSafe m) ↔
    After m (.running left) (JobSafe m) ∧ After m (.running right) (JobSafe m) := by
  have first := (different _).mpr (.inl rfl)
  have second := (different _).mpr (.inr rfl)
  constructor
  · exact fun ok => ⟨Transcript.Startup.later (.step .refl first) ok,
      Transcript.Startup.later (.step .refl second) ok⟩
  rintro ⟨l,d⟩ z path
  rcases Transcript.Startup.front path with rfl|⟨w,move,tail⟩
  · refine ⟨fun _ => by simp,?_⟩
    intro t eq
    cases eq
    exact ⟨_,first⟩
  rcases (different w).mp move with rfl|rfl
  · exact l z tail
  exact d z tail

def branches (p : Schema.Program) (a : HostBox.Request emptyObs) (s : Setup)
    (worker : Raw.Budget) (x : Delivery) (n : Nat) : Prop :=
  let driver := checkedMachine p (recap a n) worker
  let safe := fun r => After driver (.running r) (JobSafe driver)
  safe (resultPool s.before x.issued x.child false) ∧
  safe ((x.fork s).resume 1 10 x.parent) ∧ safe ((x.fork s).resume 2 14 x.service)

theorem Prepared.remainingIff (h : Prepared bs p a s worker x) (paid : 64 ≤ n) :
    remaining p a s n worker ↔ branches p a s worker x n := by
  have issued := h.offerAt n
  rw [if_pos (by omega)] at issued
  have offer := s.alone.row issued
  have both := twoChoices (fun _ => Choices.forkStep offer)
  unfold remaining
  rw [if_neg (by omega),if_neg (by omega)]
  exact both.trans (and_congr Iff.rfl (twoChoices (fun _ => h.firstMoves paid)))

theorem Prepared.result [Meaning] (h : Prepared bs p a s worker x)
    (slot : p.fns[10]? = some f) (out : f.ensures = []) (n : Nat) :
    Coverage.Result p (recap a n) f (checkedTail p (recap a n) worker) true
      (Dispatch.read bs (recap a n)) ↔
    n ≤ 28 ∨ (64 ≤ n ∧ branches p a s worker x n) := by
  by_cases early : n ≤ 28
  · rw [h.ready.result slot out]
    simp [remaining,early]
  by_cases enough : 64 ≤ n
  · rw [h.ready.result slot out,h.remainingIff enough]
    simp [early,enough]
  have room := Nat.lt_of_not_ge early
  have failed := (h.cutoff room (Nat.lt_of_not_ge enough)).notSafe (f := f)
  rw [h.ready.opened room] at failed ⊢
  exact ⟨fun ok => False.elim (failed ok.1),fun bad =>
    False.elim (bad.elim early (fun done => enough done.1))⟩

#print axioms twoChoices
#print axioms Prepared.remainingIff
#print axioms Prepared.result
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Clock
