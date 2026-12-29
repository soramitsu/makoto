import HostTaskRoundInstall

/-! A path from the handoff either stops at a forced running
    step or traverses the entire constructor prefix. No scheduler
    order or fairness assumption is used. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Rounds
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192

variable {p : Schema.Program} {f g : Func} {i j n : Nat} {edge : Link}
    {bs : List UInt8} {b : Raw.Budget} {obs : Machine.Obs}


open HostReserve.VC.Package.Echo.Parent (root emptyObs grant)
open Tasks.Selection (fork readCell readCell_iff)
open Cycle (Stamp)
variable {m : Mutex.Machine} {r t u : Mutex.Table} {yes charge : Bool}
    {q w : Mutex.Start} {s : Stamp} {misses : Nat}

open EchoLock (stats statsValue)
open EchoLock.Record (Word word recValue top)
open Mutex.Accept
variable {a : HostBox.Request emptyObs} {o : Heap.Oracle} {act : Mutex.Act}
    {worker : Raw.Budget} {id tag : Nat} {rx tx x y : Int} {d : Continuous.Lock}
    {call : Tasks.Lock Mutex.Start Raw.Full.Value Raw.Full.Fault}

open Choices (Forced Unique)
variable {out : Choices.State}

theorem passOne (first : Unique m r (.running t))
    (path : Tasks.Reachable m (.running r) out) :
    out = .running r ∨ Tasks.Reachable m (.running t) out := by
  induction path with
  | refl => exact .inl rfl
  | step _ step ih =>
    rcases ih with rfl | tail
    · cases (first _).mp step
      exact .inr .refl
    exact .inr (.step tail step)

theorem passSetup (setup : Forced m r n (.running t))
    (path : Tasks.Reachable m (.running r) out) :
    (∃ mid next, out = .running mid ∧ Unique m mid (.running next)) ∨
      Tasks.Reachable m (.running t) out := by
  generalize eq : Tasks.State.running t = stop at setup
  induction setup generalizing t with
  | start => cases eq; exact .inr path
  | step _ unique ih =>
    subst_vars
    rcases ih rfl with before | reached
    · exact .inl before
    rcases passOne unique reached with here | rest
    · exact .inl ⟨_,_,here,unique⟩
    exact .inr rest

theorem afterSetup (setup : install p a worker q = some r)
    (path : Tasks.Reachable (scheduled p a worker) (Tasks.initial 10 q) out) :
    (∃ mid next, out = .running mid ∧ Unique (scheduled p a worker) mid (.running next)) ∨
      Tasks.Reachable (scheduled p a worker) (.running r) out :=
  passSetup (installed setup).1 path


#print axioms passOne
#print axioms passSetup
#print axioms afterSetup
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Rounds
