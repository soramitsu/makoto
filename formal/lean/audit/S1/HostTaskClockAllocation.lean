import HostTaskClockProvision
import HostMixedVerdict
import HostTaskClockListener

/-! Each invocation has two explicit absolute step ceilings. The
    service ceiling is at least the entry ceiling and the selected
    minimum. For successful setup this moves the full mixed certificate
    question to the launch suffix at every service ceiling. The
    unchanged input cases outside the listener are still required. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Clock
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192

variable {p : Schema.Program} {f g : Func} {i j n : Nat} {edge : Link}
    {bs : List UInt8} {b : Raw.Budget} {obs : Machine.Obs}


open HostReserve.VC.Package.Echo.Parent (root emptyObs grant)
variable {q : Mutex.Start} {d : Request} {x : Wrap} {rest : Mutex.Machine}

open Transcript.Startup.Guard (Verdict pending launch)
variable {a : HostBox.Request emptyObs} {s : Setup} {worker : Raw.Budget}
    {drivers : Drivers} {minimum : Nat}

def withService (p : Schema.Program) (a : HostBox.Request emptyObs)
    (n minimum : Nat) (worker : Raw.Budget) :=
  provisioned p a (max n minimum) worker

def NoFaultFrom (p : Schema.Program) (a : HostBox.Request emptyObs)
    (s : Setup) (minimum : Nat) (worker : Raw.Budget) :=
  ∀ i, minimum ≤ i → ∀ why,
    ¬ Rounds.Reported (checkedMachine p (recap a i) worker) (launch s) why

theorem Ready.ceiling [Meaning] (h : Ready bs p a s)
    (valid : HostReserve.VC.Package.Echo.Entrants.check p = true)
    (slot : p.fns[10]? = some f) (out : f.ensures = []) (room : 57 ≤ minimum) :
    (∀ n, Coverage.Result p (recap a n) f (withService p a n minimum worker) true
        (Dispatch.read bs (recap a n))) ↔ NoFaultFrom p a s minimum worker := by
  constructor
  · intro all i le
    have after := (h.provided (Nat.le_max_left i minimum) slot out worker).mp (all i) (by omega)
    rw [Nat.max_eq_left le] at after
    have verdict := (pending h valid i worker).mp after
    exact (verdict.resolve_left (by omega)).2
  · intro clean n
    apply (h.provided (Nat.le_max_left n minimum) slot out worker).mpr
    intro _
    apply (pending h valid _ worker).mpr
    exact Or.inr ⟨Nat.le_trans room (Nat.le_max_right _ _),clean _ (Nat.le_max_right _ _)⟩

theorem setupCertificate (trace : Rounds.timedEntry bs = some (p,q,d))
    (accepted : setup bs packet = some (p,s))
    (valid : HostReserve.VC.Package.Echo.Entrants.check p = true) (room : 57 ≤ minimum)
    (use : ∀ n, drivers emptyObs (requestAt n) = withService p packet n minimum worker) :
    Transcript.Certified bs p drivers ↔
      NoFaultFrom p packet s minimum worker ∧ Outside bs p drivers := by
  obtain ⟨seen,passed,h⟩ := Rounds.fromTimed trace
  obtain ⟨x,packed,_⟩ := h.publicationWindow
  obtain ⟨f,_,slot,_⟩ := h.function
  obtain ⟨_,_,_,out,_⟩ := Transcript.shape (Transcript.checked seen).2.2 slot
  obtain ⟨_,source,_⟩ := Transcript.checked seen
  obtain ⟨_,_,_,⟨m,_⟩,_⟩ := HostReserve.VC.Package.Echo.inspected source
  letI : Meaning := m
  rw [h.split packed seen passed,← (ready accepted).ceiling valid slot out room]
  apply and_congr _ Iff.rfl
  unfold Listener
  apply forall_congr'
  intro n
  rw [use n]
  exact (h.resultIff packed slot out n _).symm


#print axioms Ready.ceiling
#print axioms setupCertificate
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Clock
