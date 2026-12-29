import HostMixedSoloAll
import HostTaskVariableInstall

/-! Install the configured listener for every entry depth. Project the
    actual scheduled machine on any reply tape and clock, and retain
    all residual duties after reading the original observer. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup.Offset.Alone
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 500000
set_option maxRecDepth 8192

variable {p : Schema.Program} {i j n : Nat} {edge : Link}
    {bs : List UInt8} {b : Raw.Budget} {obs : Machine.Obs}


open HostReserve.VC (actual)
variable {o : Heap.Oracle} {req : HostBox.Request obs} {q : Node obs}
    {f : Schema.Func} {c : Raw.Config Raw.Window} {t : Store}
variable {m : Driver obs} {r u : Pool obs} {v : Node obs} {z : PoolState obs}

open HostReserve.VC.Package.Echo.Parent (emptyObs)
open ServiceRows ServiceRows.Discharged.Binding
variable {pick : Profiles.Policy} {minimum extra : Nat} {worker : Raw.Budget}
    {a : HostReserve.VC.Input} {prior : Drivers}

noncomputable def configured (pick : Profiles.Policy) (p : Schema.Program)
    (minimum extra : Nat) (worker : Raw.Budget) (prior : Drivers) : Drivers := by
  classical
  exact fun obs a =>
    if h : obs = emptyObs then
      if Profiles.caller a then
        h.symm ▸ Listener.Configured.install p a.budget.depth minimum (extra+1) worker
          (Profiles.service pick p a minimum worker (.renewable extra))
      else prior obs a
    else prior obs a

theorem issuedAt (caller : Profiles.caller a) (i : Nat) (rs : Machine.Tape emptyObs) :
    configured pick p minimum extra worker prior emptyObs (Profiles.atStep a i) =
      Listener.Configured.install p a.budget.depth minimum (extra+1) worker
        (Clock.renew p (actual a (Profiles.selected pick a) rs) minimum (extra+1) worker) := by
  have here : Profiles.caller (Profiles.atStep a i) := caller
  have same : Profiles.service pick p (Profiles.atStep a i) minimum worker (.renewable extra) =
      Clock.renew p (actual a (Profiles.selected pick a) rs) minimum (extra+1) worker := by
    simp only [Profiles.service,Profiles.Service.driver,Clock.renew,Clock.checkedMachine,
      machine,driver,Clock.checkedTail,Rounds.workerTail,Rounds.service,recap,actual,
      Profiles.atStep,Profiles.selected]
    <;> rfl
  simp [configured,here,same,show (Profiles.atStep a i).budget.depth = a.budget.depth from rfl]

theorem retained (other : obs ≠ emptyObs ∨ ¬Profiles.caller a) :
    configured pick p minimum extra worker prior obs a = prior obs a := by
  by_cases eq : obs = emptyObs
  · subst obs
    simp [configured,other.resolve_left (fun ne => ne rfl)]
  simp [configured,eq]

theorem linked {observer : List UInt8} {doc : QuestionText.Document}
    {packet : Packet} {ls : List Ukehi.Line}
    (paired : QuestionText.pair bs observer .parent = some (doc,p,packet,ls))
    (ready : check p = true) (minimum extra cap steps : Nat)
    (pick : Profiles.Policy) (worker : Raw.Budget) (prior : Drivers) :
    let base := configured pick p minimum extra worker prior
    (∀ other, QuestionText.Represents observer other ↔ other = doc) ∧
    QuestionText.Evidence bs .parent p packet doc.inventory ls doc.printed ∧
    (Certified bs p (relative base) ↔ CheckAll p base cap steps) := by
  obtain ⟨exactDoc,verified⟩ := QuestionText.certified paired
  have accepted := (QuestionText.verified.mp (QuestionText.paired.mp paired).2).2.1
  exact ⟨exactDoc,verified,allBytes accepted ready _ _ _⟩


#print axioms issuedAt
#print axioms retained
#print axioms linked
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup.Offset.Alone
