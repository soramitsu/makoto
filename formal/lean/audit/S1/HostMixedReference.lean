import HostMixedForkPoint

/-! On every successful captured listener, a common entry does
    not consume an allocation response. Choose a reference oracle for
    the run, then compare only actual first differences. -/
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


open Entry.Transcript (Report listen agrees turns trial)
variable {pick : Profiles.Policy} {base : Drivers} {steps : Nat}
    {fd : Int} {report : Report emptyObs} {rs : Machine.Tape emptyObs}

def Reference (pick : Profiles.Policy) (bs : List UInt8) (p : Schema.Program)
    (base : Drivers) (steps : Nat) : Prop :=
  ∀ fd r, listen bs fd = some (p,r) → ∀ rs, agrees rs r.log → 0 ≤ fd →
    ∀ n i, turns fd ≤ n → Entry.Transcript.allowance fd ≤ i →
      ∀ f c t, Boot p (trial fd) f c t →
        let x := input 0 n i
        let m := machine p x.budget (chosen pick n) (base emptyObs x)
        let q := checkpoint r rs 0 n i (chosen pick n) f t
        Duty m (advance m steps (Clock.pool q) q)

def Variants (pick : Profiles.Policy) (bs : List UInt8) (p : Schema.Program)
    (base : Drivers) (steps : Nat) : Prop :=
  ∀ fd r, listen bs fd = some (p,r) → ∀ rs, agrees rs r.log → 0 ≤ fd →
    ∀ n i, turns fd ≤ n → Entry.Transcript.allowance fd ≤ i →
      ∀ f c t, Boot p (trial fd) f c t →
        let x := input 0 n i
        let q := checkpoint r rs 0 n i (chosen pick n) f t
        Alternatives p x.budget (chosen pick n) (base emptyObs x) q steps

theorem commonInput (read : listen bs fd = some (p,report)) (same : agrees rs report.log)
    (yes : 0 ≤ fd) (fuel : turns fd ≤ n) (room : Entry.Transcript.allowance fd ≤ i)
    {c : Raw.Config Raw.Window} {t : Store} (boot : Boot p (trial fd) f c t)
    (rest : Mutex.Machine) (o : Heap.Oracle) (steps : Nat) :
    let a := input 0 n i
    let q := checkpoint report rs 0 n i o f t
    let run := machine p a.budget o rest
    (∀ u, let req := actual a u rs
          Runtime p req rest (Dispatch.read bs req)) ↔
      Duty run (advance run steps (Clock.pool q) q) ∧ Alternatives p a.budget o rest q steps := by
  dsimp only
  rw [← allAnswers]
  apply forall_congr'
  intro u
  rw [arrived read same yes fuel room boot]
  exact Iff.rfl

theorem split (steps : Nat) :
    Successful bs p base ↔ Reference pick bs p base steps ∧ Variants pick bs p base steps := by
  constructor
  · intro ok
    constructor
    · intro fd r read rs same yes n i fuel room f c t boot
      exact ((commonInput read same yes fuel room boot (base emptyObs (input 0 n i))
        (chosen pick n) steps).mp (ok fd r read rs same yes n i fuel room)).1
    intro fd r read rs same yes n i fuel room f c t boot
    exact ((commonInput read same yes fuel room boot (base emptyObs (input 0 n i))
      (chosen pick n) steps).mp (ok fd r read rs same yes n i fuel room)).2
  rintro ⟨ref,variants⟩ fd r read rs same yes n i fuel room
  obtain ⟨_,_,_,_,f,c,t,boot,_⟩ := Entry.Transcript.listener read
  exact (commonInput read same yes fuel room boot _ (chosen pick n) steps).mpr
    ⟨ref fd r read rs same yes n i fuel room f c t boot,
      variants fd r read rs same yes n i fuel room f c t boot⟩

#print axioms commonInput
#print axioms split
end Answers
end Startup.Offset
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript
