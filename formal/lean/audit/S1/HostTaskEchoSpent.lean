import HostTaskEchoDriver

/-! Exact classification of the parent clock cut. Only a spent
    parent cursor yields a scheduler limit. A failure of any other
    dispatcher check cannot establish this property. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192
open Raw
open Mutex (Start Table)
open HostReserve.VC.Package.Echo.Parent (emptyObs)
variable {p : Schema.Program} {f : Func} {b big : Raw.Budget} {a : Advice}
    {s z : Raw.Config Window} {i n : Nat} {q u w : Start} {m : Driver emptyObs}
    {o : Heap.Oracle} {ops : List Nat} {j : Mutex.Accept.Post.Task}
open HostReserve.VC.Package.Echo.Parent (root)
open Mutex.Accept.Continuous (eng aligned)
open Mutex.Accept.WorkerTurn (Mem)
variable {mem out : Mem} {fuel site tick : Nat}


theorem stepLimit (noRoom : spent Raw.machine b s = true) (p : Schema.Program) :
    (Raw.step Raw.machine p b {} s).status = .abort .steps ∧
    (Raw.step Raw.machine p b {} s).state.ticks = s.ticks + 1 := by
  unfold Raw.step
  cases stack : s.live.stack with
  | nil => simp [spent,stack] at noRoom
  | cons cont k =>
    cases cont with
    | block w =>
      cases hit : Raw.machine.fetch w with
      | none => simp [spent,stack,hit] at noRoom
      | some pair =>
        obtain ⟨stmt,after⟩ := pair
        simp [spent,stack,hit] at noRoom
        simp [Raw.dispatch,Raw.fetch,hit,show s.ticks + 1 > b.steps by omega,Raw.stop]
    | loop l phase fresh =>
      cases phase <;> simp [spent,stack] at noRoom
      simp [Raw.dispatch,Raw.phaseStep,show s.ticks + 1 > b.steps by omega,Raw.stop]

theorem serviceNotLimit :
    Mutex.Accept.Continuous.Rounds.action p b w ≠ .fault .limit := by
  unfold Mutex.Accept.Continuous.Rounds.action
  split
  · unfold Mutex.Accept.Continuous.dispatch
    split <;> simp
  · split <;> simp
  · split <;> simp
  simp

theorem parentLimit :
    Relay.Entry.Socket.action p o b q = .fault .limit ↔
    q.aux 1 = none ∧ spent Raw.machine root.budget q.ctrl = true := by
  unfold Relay.Entry.Socket.action
  split
  next some =>
    obtain ⟨v,eq⟩ := Option.isSome_iff_exists.mp some
    simp only [eq,reduceCtorEq,false_and,iff_false]
    split
    · split <;> simp
    exact serviceNotLimit
  next empty =>
    have no : q.aux 1 = none := by
      cases eq : q.aux 1 <;> simp [eq] at empty ⊢
    split
    next cut => simp [no,cut]
    next clear =>
      simp only [clear,no,true_and]
      split
      · split <;> simp
      unfold Mutex.Accept.dispatch
      split <;> simp

theorem parentStopped (ok : Relay.Entry.Socket.action p o b q = .fault .limit)
    {S V E : Type} (engine : Raw.Full.Engine S V E) (f : Func) (u : S) (fuel : Nat) :
    drive Raw.machine engine p f root.budget (fuel+1) q.ctrl u =
      .rejected engine.limit (place Raw.machine q.ctrl.live.stack) (q.ctrl.ticks+1) ∧
    (Raw.step Raw.machine p root.budget {} q.ctrl).status = .abort .steps := by
  have cut := (parentLimit.mp ok).2
  exact ⟨by rw [drive,if_pos cut],(stepLimit cut p).1⟩

#print axioms stepLimit
#print axioms serviceNotLimit
#print axioms parentLimit
#print axioms parentStopped
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels
