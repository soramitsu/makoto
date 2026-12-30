import HostMixedRetryDriver
import HostTaskRetryProgress

/-! For every admitted tape and every allocation policy, remove
    exactly the retries checked by the listener. Only a grant or a
    missing path needs a scheduler suffix proof at the accept site. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup.Offset.Answers.Prefix
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192

variable {p : Schema.Program} {f g : Func} {i j n : Nat} {edge : Link}
    {bs : List UInt8} {b : Raw.Budget} {obs : Machine.Obs}


open HostReserve.VC.Package.Echo.Parent (emptyObs)
open Mutex.Accept.Choices (Solo)
open Entry.Transcript (listen agrees turns)
variable {pick : Profiles.Policy} {prior : Drivers} {minimum extra : Nat} {worker : Raw.Budget}

theorem Start.solo (x : Start) : Solo x.table x.parent := by
  have first : Solo (Clock.installed (Clock.pool x.initial) ⟨.mutex,2,x.mu⟩ x.middle) x.middle :=
    (Rounds.soloFirst x.initial).resume x.middle
  exact first.resume x.parent

def LaterCases (pick : Profiles.Policy) (bs : List UInt8) (p : Schema.Program)
    (minimum extra : Nat) (worker : Raw.Budget) : Prop :=
  ∀ fd r, listen bs fd = some (p,r) → ∀ rs, agrees rs r.log → 0 ≤ fd →
    ∀ n, turns fd ≤ n → ∀ x, Checked p (packet pick n rs) x →
      ∀ i, Entry.Transcript.allowance fd ≤ i → ∀ o, Accepts (packet pick n rs) i o →
        let a := packet pick n rs
        let base := Clock.renew p a minimum (extra+1) worker
        let run := machine p (recap a i).budget o (Listener.listener p 3 minimum (extra+1) base)
        Listener.Leaves run (Listener.sample p 3) x.table x.parent

theorem remaining (room : 57 ≤ minimum) (paid : 13 ≤ extra+1) (prior : Drivers) :
    SocketCases pick bs p (serviceAt pick p minimum extra worker prior) ↔
      LaterCases pick bs p minimum extra worker := by
  constructor
  · intro safe fd report read rs same yes n fuel x h i wide o both
    have after := safe fd report read rs same yes n fuel x h i wide o both
    dsimp only at after
    rw [present pick p minimum extra worker prior n i rs] at after
    exact (Listener.progressIff (read := Listener.sample p 3)
      (Listener.wrapped room paid _ _ _ _ _) x.solo).mp after
  intro casesAt fd report read rs same yes n fuel x h i wide o both
  dsimp only
  rw [present pick p minimum extra worker prior n i rs]
  exact (Listener.progressIff (read := Listener.sample p 3)
    (Listener.wrapped room paid _ _ _ _ _) x.solo).mpr (casesAt fd report read rs same yes n fuel x h i wide o both)

theorem retryCertificate (ok : echo bs = some p) (ready : check p = true)
    (room : 57 ≤ minimum) (paid : 13 ≤ extra+1) (pick : Profiles.Policy)
    (worker : Raw.Budget) (prior : Drivers) :
    let base := serviceAt pick p minimum extra worker prior
    Certified bs p (relative base) ↔
      (LaterCases pick bs p minimum extra worker ∧ Fallback pick bs p base) ∧
        OutsideAtZero bs p base :=
  (qualified ok ready (by omega : 38 ≤ minimum) pick extra worker prior).trans
    (and_congr (and_congr (remaining room paid prior) Iff.rfl) Iff.rfl)


#print axioms Start.solo
#print axioms remaining
#print axioms retryCertificate
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup.Offset.Answers.Prefix
