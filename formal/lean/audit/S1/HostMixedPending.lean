import HostMixedDeterministic

/-! Replay the unselected allocator with its own reached node.
    An actual early return closes that case, a fault refutes it and
    all live suffixes keep their full progress and safety obligations. -/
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


open Entry.Transcript (Report listen agrees turns trial)
variable {pick : Profiles.Policy} {base : Drivers} {minimum steps : Nat}
    {fd : Int} {r : Report emptyObs} {rs : Machine.Tape emptyObs} {i : Nat}

def Pending (pick : Profiles.Policy) (bs : List UInt8) (p : Schema.Program)
    (base : Drivers) (steps : Nat) : Prop :=
  ∀ fd r, listen bs fd = some (p,r) → ∀ rs, agrees rs r.log → 0 ≤ fd →
    ∀ n i, turns fd ≤ n → Entry.Transcript.allowance fd ≤ i → ∀ o,
      (o = chosen pick n → ∀ s, Clock.setup bs (packet pick n rs) ≠ some (p,s)) →
      ∀ f c t, Boot p (trial fd) f c t →
        let x := input 0 n i
        let m := machine p x.budget o (base emptyObs x)
        let q := checkpoint r rs 0 n i o f t
        Duty m (advance m steps (Clock.pool q) q)

theorem replayed (read : listen bs fd = some (p,r)) (same : agrees rs r.log)
    (yes : 0 ≤ fd) (fuel : turns fd ≤ n) (room : Entry.Transcript.allowance fd ≤ i)
    {c : Raw.Config Raw.Window} {t : Store} (boot : Boot p (trial fd) f c t)
    (o : Heap.Oracle) (rest : Mutex.Machine) (steps : Nat) :
    let x := input 0 n i
    let req := actual x o rs
    let m := machine p x.budget o rest
    let q := checkpoint r rs 0 n i o f t
    Runtime p req rest (Dispatch.read bs req) ↔ Duty m (advance m steps (Clock.pool q) q) := by
  dsimp only
  rw [arrived read same yes fuel room boot]
  exact residual _ _ _

theorem pending (steps : Nat) :
    Remaining pick bs p base ↔ Pending pick bs p base steps := by
  constructor
  · intro safe fd r read rs same yes n i fuel room o other f c t boot
    exact (replayed read same yes fuel room boot o _ steps).mp
      (safe fd r read rs same yes n i fuel room o other)
  intro paid fd r read rs same yes n i fuel room o other
  obtain ⟨_,_,_,_,f,c,t,boot,_⟩ := Entry.Transcript.listener read
  exact (replayed read same yes fuel room boot o _ steps).mpr
    (paid fd r read rs same yes n i fuel room o other f c t boot)

theorem schedule {extra : Nat} (ok : echo bs = some p) (ready : check p = true)
    (valid : Package.Echo.Entrants.check p = true) (room : 57 ≤ minimum)
    (size : 5 ≤ extra+1) (prior : Drivers) (steps : Nat) :
    let base := Profiles.install pick p minimum worker (.renewable extra) prior
    Certified bs p (relative base) ↔
      (Renewed pick bs p minimum (extra+1) worker ∧ Pending pick bs p base steps) ∧
      Unmatched bs p (relative base) :=
  (renewable ok ready valid room size prior).trans
    (and_congr (and_congr Iff.rfl (pending steps)) Iff.rfl)

#print axioms replayed
#print axioms pending
#print axioms schedule
end Startup.Offset
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript
