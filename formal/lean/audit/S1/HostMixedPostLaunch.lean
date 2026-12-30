import HostMixedUnprepared

/-! The post-launch cursor need only be stable for safe reference
    runs. A fault on a reference schedule remains a failure, even
    when the stability condition for that setup is vacuous. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup.Offset.Answers
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 760000
set_option maxRecDepth 8192

variable {p : Schema.Program} {f g : Func} {i j n : Nat} {edge : Link}
    {bs : List UInt8} {b : Raw.Budget} {obs : Machine.Obs}


variable {k : Nat} {o : Heap.Oracle} {s : HostBox.Memory obs}
  {stmt : StmtKind} {c : Raw.Config Raw.Window}

open HostReserve.VC.Package.Echo.Parent (emptyObs)
variable {a : HostBox.Request emptyObs} {r t : Mutex.Table}
    {m : Mutex.Machine} {q v : Mutex.Start} {w : Wrap} {worker : Raw.Budget}
    {minimum slice : Nat} {u : Heap.Oracle} {z y : PoolState emptyObs}

open Entry.Transcript (listen agrees turns)
variable {pick : Profiles.Policy} {extra : Nat}

def Cursors (pick : Profiles.Policy) (bs : List UInt8) (p : Schema.Program)
    (minimum slice : Nat) (worker : Raw.Budget) : Prop :=
  ∀ fd report, listen bs fd = some (p,report) → ∀ rs, agrees rs report.log → 0 ≤ fd →
    ∀ n, turns fd ≤ n → ∀ s, Clock.setup bs (packet pick n rs) = some (p,s) →
      let m := Clock.renew p (packet pick n rs) minimum slice worker
      After m (.running (Guard.launch s)) (JobSafe m) → Stable m (Guard.launch s)

theorem cursors (pos : 0 < slice) (h : Cursors pick bs p minimum slice worker) :
    NoLater pick bs p minimum slice worker := by
  intro fd report read rs same yes n fuel s seen
  dsimp only
  intro safe i _ r path j tag v live w
  have stable := h fd report read rs same yes n fuel s seen safe
  exact (stable.quiet pos).noQuery path live i w

theorem postLaunch (ok : echo bs = some p) (ready : check p = true)
    (valid : HostReserve.VC.Package.Echo.Entrants.check p = true) (room : 38 ≤ minimum)
    (paid : 57 ≤ max minimum (38+(extra+1))) (size : 5 ≤ extra+1)
    (stay : Cursors pick bs p minimum (extra+1) worker) (prior : Drivers) (steps : Nat) :
    let base := Profiles.install pick p minimum worker (.renewable extra) prior
    Certified bs p (relative base) ↔
      (Runs pick bs p minimum (extra+1) worker ∧
        Unseen pick bs p minimum (extra+1) worker steps ∧ OtherReplies pick bs p base steps) ∧
      OutsideAtZero bs p base :=
  (silentCertificate ok ready valid room paid size (cursors (Nat.zero_lt_succ extra) stay) prior).trans
    (and_congr (and_congr (runsIff size) (unprepared (Profiles.installed prior) steps)) Iff.rfl)

#print axioms cursors
#print axioms postLaunch
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup.Offset.Answers
