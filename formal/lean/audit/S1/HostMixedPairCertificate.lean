import HostMixedPairPolicies

/-! A replacement may select a different service at every
    input budget. Require agreement only before each checked pair
    and preserve the original fallback on every unverified entry. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript
open Schema Raw.Full Raw.Full.Goal
open HostReserve.VC
set_option autoImplicit false
set_option maxHeartbeats 3700000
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

namespace Prefix
variable {minimum slice extra : Nat} {base : Drivers} {pick : Profiles.Policy}
open Entry.Transcript (Report listen agrees turns trial)
variable {fd : Int} {report : Report emptyObs} {rs : Machine.Tape emptyObs}
    {x : Start} {c : Raw.Config Raw.Window} {t : Store}

def Starts (pick : Profiles.Policy) (bs : List UInt8) (p : Schema.Program)
    (base : Drivers) (minimum slice : Nat) (worker : Raw.Budget) : Prop :=
  ∀ fd r, listen bs fd = some (p,r) → ∀ rs, agrees rs r.log → 0 ≤ fd →
    ∀ n, turns fd ≤ n → ∀ x, Checked p (packet pick n rs) x →
      ∀ i, Entry.Transcript.allowance fd ≤ i →
        Below (Clock.renew p (packet pick n rs) minimum slice worker) (base emptyObs (input 0 n i))

def SocketCases (pick : Profiles.Policy) (bs : List UInt8) (p : Schema.Program)
    (base : Drivers) : Prop :=
  ∀ fd r, listen bs fd = some (p,r) → ∀ rs, agrees rs r.log → 0 ≤ fd →
    ∀ n, turns fd ≤ n → ∀ x, Checked p (packet pick n rs) x →
      ∀ i, Entry.Transcript.allowance fd ≤ i →
        AfterPair p (packet pick n rs) x (base emptyObs (input 0 n i)) i

theorem restart (read : listen bs fd = some (p,report)) (same : agrees rs report.log)
    (yes : 0 ≤ fd) (fuel : turns fd ≤ n) (wide : Entry.Transcript.allowance fd ≤ i)
    (boot : Boot p (trial fd) f c t) (h : Checked p (packet pick n rs) x)
    (use : Starts pick bs p base minimum slice worker) (room : 38 ≤ minimum)
    (pos : 0 < slice) :
    (∀ u, let req := actual (input 0 n i) u rs
          Runtime p req (base emptyObs (input 0 n i)) (Dispatch.read bs req)) ↔
      AfterPair p (packet pick n rs) x (base emptyObs (input 0 n i)) i := by
  have before := use fd report read rs same yes n fuel x h i wide
  refine Iff.trans ?_ (h.allPrefix before room pos i)
  apply forall_congr'
  intro u
  dsimp only
  rw [arrived read same yes fuel wide boot,initialAt read same yes fuel boot h]
  exact Iff.rfl

theorem successful (use : Starts pick bs p base minimum slice worker)
    (room : 38 ≤ minimum) (pos : 0 < slice) :
    Successful bs p base ↔ SocketCases pick bs p base ∧ Fallback pick bs p base := by
  constructor
  · intro safe
    refine ⟨?_,fun fd r read rs same yes n fuel _ i wide =>
      safe fd r read rs same yes n i fuel wide⟩
    intro fd r read rs same yes n fuel x h i wide
    obtain ⟨_,_,_,_,g,c,t,boot,_⟩ := Entry.Transcript.listener read
    exact (restart read same yes fuel wide boot h use room pos).mp
      (safe fd r read rs same yes n i fuel wide)
  rintro ⟨after,other⟩ fd r read rs same yes n i fuel wide
  cases hit : beforeAccept p (packet pick n rs) with
  | none => exact other fd r read rs same yes n fuel hit i wide
  | some x =>
    obtain ⟨_,_,_,_,g,c,t,boot,_⟩ := Entry.Transcript.listener read
    exact (restart read same yes fuel wide boot (checked hit) use room pos).mpr
      (after fd r read rs same yes n fuel x (checked hit) i wide)

theorem replacement (ok : echo bs = some p) (ready : check p = true)
    (use : Starts pick bs p base minimum slice worker)
    (room : 38 ≤ minimum) (pos : 0 < slice) :
    Certified bs p (relative base) ↔
      (SocketCases pick bs p base ∧ Fallback pick bs p base) ∧ OutsideAtZero bs p base :=
  (Offset.certificate ok ready base).trans (and_congr (successful use room pos) unmatchedAt)

#print axioms restart
#print axioms successful
#print axioms replacement

end Prefix
end Answers
end Startup.Offset
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript
