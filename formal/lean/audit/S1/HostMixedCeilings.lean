import HostMixedWindow

/-! One handoff node, two candidate tables and one threshold for
    all entry ceilings of a recorded request. Preserve the original
    per-clock treatment of first differing successors. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript
open Schema Raw.Full Raw.Full.Goal
open HostReserve.VC
set_option autoImplicit false
set_option maxHeartbeats 580000
set_option maxRecDepth 8192


namespace Startup.Offset
open HostReserve.VC.Package.Echo.Parent (root emptyObs)
open Tasks.Transport (Agrees action)
variable {p : Schema.Program} {f : Func} {bs : List UInt8} {b : Raw.Budget}
    {q u : Mutex.Start} {k n : Nat} {o : Heap.Oracle} {m d : Mutex.Machine}
    {a : HostBox.Request emptyObs} {s : Clock.Setup} {worker : Raw.Budget}


namespace Answers
variable {r : Mutex.Table} {o u : Heap.Oracle} {i tag : Nat} {w : Wrap}
    {start x z : PoolState emptyObs} {rest : Mutex.Machine}


open Entry.Transcript (listen agrees turns trial)
variable {pick : Profiles.Policy} {base : Drivers} {minimum extra steps : Nat}

def ClockRanges (pick : Profiles.Policy) (bs : List UInt8) (p : Schema.Program)
    (minimum slice : Nat) (worker : Raw.Budget) (steps : Nat) : Prop :=
  ∀ fd r, listen bs fd = some (p,r) → ∀ rs, agrees rs r.log → 0 ≤ fd →
    ∀ n, turns fd ≤ n → ∀ f c t, Boot p (trial fd) f c t →
      let a := packet pick n rs
      let rest := Clock.renew p a minimum slice worker
      let q := checkpoint r rs 0 n 38 a.oracle f t
      ∀ i, Entry.Transcript.allowance fd ≤ i → Window p a rest q steps i

theorem uniform (use : Profiles.Uses pick p base minimum worker (.renewable extra)) :
    Queries pick bs p base steps ↔ ClockRanges pick bs p minimum (extra+1) worker steps := by
  constructor
  · intro pay fd r read rs same yes n fuel f c t boot
    dsimp only
    intro i room
    have later := pay fd r read rs same yes n i fuel room f c t boot
    dsimp only at later
    rw [issued use n i rs] at later
    exact (window (a := packet pick n rs) (i := i) (minimum := minimum) (worker := worker)
      (Nat.zero_lt_succ extra) _ steps).mp later
  intro pay fd r read rs same yes n i fuel room f c t boot
  dsimp only
  rw [issued use n i rs]
  exact (window (a := packet pick n rs) (i := i) (minimum := minimum) (worker := worker)
    (Nat.zero_lt_succ extra) _ steps).mpr (pay fd r read rs same yes n fuel f c t boot i room)

theorem uniformCertificate (ok : echo bs = some p) (ready : check p = true)
    (valid : Package.Echo.Entrants.check p = true) (scope : inspect p = true)
    (room : 57 ≤ minimum) (size : 5 ≤ extra+1) (prior : Drivers) (steps : Nat) :
    let base := Profiles.install pick p minimum worker (.renewable extra) prior
    Certified bs p (relative base) ↔
      ((Renewed pick bs p minimum (extra+1) worker ∧ Missing pick bs p base steps) ∧
        ClockRanges pick bs p minimum (extra+1) worker steps) ∧ OutsideAtZero bs p base :=
  (finalCases ok ready valid scope room size prior steps).trans
    (and_congr (and_congr Iff.rfl (uniform (Profiles.installed prior))) Iff.rfl)

#print axioms uniform
#print axioms uniformCertificate
end Answers
end Startup.Offset
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript
