import HostTaskRetryTicket
import HostTaskRetrySelections
import HostTaskRetryBody

/-! Identify the listener from the release bytes before replay.
    Only the two possible outcomes of the actual accept can install
    a continuation. A later copy is outside the read operation. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Listener
open Schema Raw.Full Raw.Full.Goal Mutex.Accept
open Mutex (Start generic)
open HostReserve.VC.Package.Echo.Parent (root emptyObs grant)
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192

variable {p : Schema.Program} {f : Func} {b : Raw.Budget} {q u : Start}
    {again : Bool} {x : Int} {o : Heap.Oracle} {n : Nat}


open Mutex.Accept.Choices (Solo Forced)

theorem valid (p : Schema.Program) (n : Nat) : Valid p n (sample p n) :=
  fun hit => sampled hit

theorem exposed (ok : sample p n q = some (again,u,x)) : Constructor.current q = none := by
  cases hit : Constructor.current q with
  | none => rfl
  | some _ => simp [sample,hit] at ok

theorem skipped (away : first q = false) (copy : sharedCopy q = true) :
    sample p n q = none := by
  have off : header q = false := by
    unfold header
    split
    next place => simp [sharedCopy,place] at copy
    rfl
  cases hit : sample p n q with
  | none => rfl
  | some triple =>
    obtain ⟨a,v,y⟩ := triple
    have yes := (sampled hit).start
    simp [ready,away,off] at yes

variable {bs : List UInt8} {l : Raw.Loop} {spans : EchoParent.Spans}
    {k : Nat} {r : Mutex.Table} {xs : List Int} {w : Start}

theorem release (packet : Raw.Retry.recognize bs = some (p,l,spans))
    (read : attempts (sample p n) k q = some (xs,u))
    (last : sample p n u = some (false,w,x)) (start : q.ctrl.ticks = 38)
    (alone : Solo r q) (base : Mutex.Machine) :
    (∀ v, Raw.Represents bs v ↔ v = p) ∧
    Retries p n q xs u ∧ w.ctrl.ticks = 57 + 10*k ∧ 0 < x ∧ sharedCopy w = true ∧
    ∃ t, Forced (serve (sample p n) 57 13 base) r (k+1) (.running t) ∧
      Solo t w ∧ t.cells = r.cells ∧ t.tasks.next = r.tasks.next := by
  have uniq := (Raw.Retry.period packet q.ctrl [] 0 k n).1
  refine ⟨uniq,delivered (valid _ _) read last start ?_ alone⟩
  intro a flag v y got
  rw [choose (valid p n) got]
  exact if_pos ((sampled got).paid (Nat.le_refl _) (Nat.le_refl _))


#print axioms valid
#print axioms exposed
#print axioms skipped
#print axioms release
end Makoto.S1.HostLive.StaticFlow.CellStep.Listener
