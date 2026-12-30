import HostWorkerReserveCost

/-! Check every live slot, including the listener. Only the exact
    worker dispatch failure with verified handles, valid cells and
    an explained deadline can ask for time. A failed callback, a
    blocked task or any other fault rejects the proposal. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Continuous.Refill.Automatic
open Schema Raw.Full Raw.Full.Goal
open WorkerTurn (Config Mem)
open Constructor.Entry.Dispatch.Rules.Levels (workerAt diagnose WorkerStop workerIff)
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192

variable {p : Schema.Program} {f : Func} {b big : Raw.Budget} {n k : Nat}
    {c y : Config} {m u : Mem} {w : Start} {d : Lock}

open Listener
open Tasks.Selection.Terminal
variable {base : Mutex.Machine} {r t v : Table} {i tag : Nat}

def refused : Mutex.Act → Bool
  | .fault .invalid => true
  | _ => false

def intact (r : Table) : Bool :=
  match Tasks.Selection.readCell r 1 .mutex 2, Tasks.Selection.readCell r 2 .atomic 3 with
  | some stats, some (.node (.number x .U64) []) =>
      EchoLock.statsValue stats && decide (Raw.Data.inRange .U64 x)
  | _,_ => false

def charge (p : Schema.Program) (b : Raw.Budget) (base : Mutex.Machine)
    (r : Table) (i : Nat) : Option Nat :=
  match r.tasks.read i with
  | some (.live tag w) => do
    let act := base.dispatch w
    if refused act then
      guard (2 ≤ i && tag == 14 && workerAt w && intact r)
      cost p b w
    else
      let xs ← Search.alternatives base (Segments.answers p b) r i tag w act
      guard (!xs.isEmpty && xs.all Segments.clean)
      return 0
  | some (.done 14 x) => if x == Raw.Full.unit then some 0 else none
  | _ => none

def Cut (p : Schema.Program) (b : Raw.Budget) (base : Mutex.Machine)
    (r : Table) (i k : Nat) :=
  ∃ w, 2 ≤ i ∧ r.tasks.read i = some (.live 14 w) ∧ workerAt w = true ∧
    intact r = true ∧ base.dispatch w = .fault .invalid ∧ Need p b w k

theorem positive (hit : charge p b base r i = some k) (pos : 0 < k) :
    Cut p b base r i k := by
  unfold charge at hit
  split at hit
  · rename_i tag w live
    dsimp only at hit
    split at hit
    · rename_i bad
      simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Calls.guarded,Bool.and_eq_true,
        beq_iff_eq,decide_eq_true_eq] at hit
      obtain ⟨_,⟨⟨⟨above,rfl⟩,worker⟩,cells⟩,hit⟩ := hit
      refine ⟨w,above,live,worker,cells,?_,classified hit⟩
      unfold refused at bad
      split at bad <;> first | contradiction | assumption
    simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at hit
    obtain ⟨_,_,_,_,rfl⟩ := hit
    omega
  · split at hit <;> cases hit
    omega
  contradiction

theorem Cut.failed (h : Cut p b base r i k) :
    b.steps < k ∧ Tasks.Step base (.running r) (.fault .invalid) := by
  obtain ⟨_,_,live,_,_,failed,cut⟩ := h
  exact ⟨cut.short,.schedule live (by rw [failed];exact .fault)⟩

#print axioms positive
#print axioms Cut.failed
end Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Continuous.Refill.Automatic
