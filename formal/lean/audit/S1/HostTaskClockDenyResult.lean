import HostTaskClockDenyPool

/-! Retain the two grant obligations without any scheduling assumption.
    The denial can only leave a nonfaulting suffix at the next copy.
    Smaller fixed clocks fail during that forced prefix. -/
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
variable {a : HostBox.Request emptyObs} {worker : Raw.Budget} {s : Setup}
    {x : Delivery} {u : Mutex.Start} {b : Raw.Budget} {n : Nat}

open Transcript.Startup (After JobSafe)
variable {y : Denial} {m : Mutex.Machine} {r t : Mutex.Table} {f : Func}
    {k stop : Nat}

def restarts (m : Mutex.Machine) (s : Setup) (x : Delivery) (y : Denial) : Prop :=
  let safe := fun r => After m (.running r) (JobSafe m)
  safe (y.table s x) ∧
  safe ((x.fork s).resume 1 10 x.parent) ∧ safe ((x.fork s).resume 2 14 x.service)

theorem advanceSafe (forced : Choices.Forced m r k (through stop n t)) :
    After m (.running r) (JobSafe m) ↔ stop ≤ n ∧ After m (.running t) (JobSafe m) := by
  have skip := Transcript.Startup.shift (good := JobSafe m) forced
    (fun _ _ step => ⟨fun _ => by simp,fun _ _ => ⟨_,step⟩⟩)
  rw [skip,through]
  split
  next low =>
    exact ⟨fun safe => False.elim ((safe _ .refl).1 .limit rfl),
      fun ok => False.elim (Nat.not_le_of_gt low ok.1)⟩
  exact ⟨fun safe => ⟨by omega,safe⟩,And.right⟩

theorem Denied.remainingIff (h : Denied bs p a s worker x y) (n : Nat) :
    branches p a s worker x n ↔
      83 ≤ n ∧ restarts (checkedMachine p (recap a n) worker) s x y := by
  have first := advanceSafe (h.forced n)
  exact (and_congr first Iff.rfl).trans and_assoc

theorem Denied.result [Meaning] (h : Denied bs p a s worker x y)
    (slot : p.fns[10]? = some f) (out : f.ensures = []) (n : Nat) :
    Coverage.Result p (recap a n) f (checkedTail p (recap a n) worker) true
      (Dispatch.read bs (recap a n)) ↔
    n ≤ 28 ∨ (83 ≤ n ∧ restarts (checkedMachine p (recap a n) worker) s x y) := by
  rw [h.prepared.result slot out,h.remainingIff]
  exact or_congr Iff.rfl ⟨And.right,fun done => ⟨Nat.le_trans (by decide) done.1,done⟩⟩

theorem Denied.reached (h : Denied bs p a s worker x y) (paid : 83 ≤ n) :
    Tasks.Reachable (checkedMachine p (recap a n) worker)
      (Tasks.initial (recap a n).fid s.initial) (.running (y.table s x)) ∧
    Cycle.Ready (y.table s x) y.next retryStamp := by
  have start := (h.prepared.ready.launched (n := n) (by omega) worker).1
  have offer := h.prepared.offerAt n
  rw [if_pos (by omega)] at offer
  have path := start.step ((Choices.forkStep (s.alone.row offer)).mpr (.inl rfl))
  have done := (h.forced n).reached
  rw [through,if_neg (by omega)] at done
  refine ⟨?_,h.ready.1⟩
  generalize Tasks.State.running (y.table s x) = out at done ⊢
  induction done with
  | refl => exact path
  | step _ move ih => exact .step ih move

#print axioms advanceSafe
#print axioms Denied.remainingIff
#print axioms Denied.result
#print axioms Denied.reached
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Clock
