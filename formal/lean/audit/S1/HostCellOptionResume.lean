import HostTaskVariableContinue

/-! Resume parent execution after a fork and recheck a rejected
    worker entry. The worker starts at site zero and every resumed
    parent site is at least 32. The intervening sites still use
    the original renewable allocator. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.OptionStep
open Schema Raw.Full Mutex.Accept Listener.Configured
open Mutex.Accept.Continuous.Duration
open Constructor.Entry.Dispatch.Rules.Levels.Again (atPC)
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192

def returning (p : Schema.Program) (level minimum slice : Nat) (worker : Raw.Budget)
    (base : Mutex.Machine) : Mutex.Machine :=
  finishAt p level minimum slice (enable p worker base)

variable {v : Mutex.Start} {p : Schema.Program} {level minimum slice : Nat}
    {worker : Raw.Budget} {base : Mutex.Machine}

theorem nonzero (site : 0 < atPC v) :
    (enable p worker base).dispatch v = base.dispatch v := by
  rcases possible v p worker base with unchanged | ⟨_,w,_,activated⟩
  · exact unchanged
  obtain ⟨_,_,captures,_⟩ := activated.transfer
  have call := captures.call
  unfold workerCall at call
  split at call <;> try contradiction
  rename_i stack
  rw [atPC,stack] at site
  exact False.elim (Nat.lt_irrefl 0 site)

theorem early (low : 0 < atPC v) (high : atPC v < 32) :
    (returning p level minimum slice worker base).dispatch v = base.dispatch v := by
  have silent : ∀ b, shutdown p b v = none ∧ restore p b v = none := by
    intro b
    constructor
    · unfold shutdown
      split <;> first | rfl | omega
    · unfold restore
      split <;> first | rfl | omega
  simp [returning,finishAt,repeatAt,(silent _).1,(silent _).2,nonzero low]

#print axioms nonzero
#print axioms early
end Makoto.S1.HostLive.StaticFlow.CellStep.OptionStep
