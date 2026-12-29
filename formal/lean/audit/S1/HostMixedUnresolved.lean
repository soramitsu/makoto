import HostMixedComplement

/-! Remove first differences which end the sole task immediately.
    Unchecked returns, faults and every active-worker interleaving
    remain explicit obligations at the common origin. -/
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
variable {pick : Profiles.Policy} {base : Drivers} {steps minimum extra : Nat}

def Unresolved (p : Schema.Program) (b : Raw.Budget) (o : Heap.Oracle) (rest : Mutex.Machine)
    (q : Mutex.Start) (steps : Nat) :=
  ∀ u r i tag v w, Common p b o u rest (Tasks.initial 10 q) (.running r) →
    r.tasks.read i = some (.live tag v) → wrapper p b v = some w →
    u v.data.next ≠ o v.data.next →
    (r.tasks.next = 2 → finished p b o rest v w = false) →
      due (machine p b u rest) steps r i tag (Constructor.result p b v w u)

theorem removeReturns :
    Alternatives p b o rest q steps ↔ Unresolved p b o rest q steps := by
  constructor
  · exact fun all u r i tag v w prior live site diff _ => all u r i tag v w prior live site diff
  intro openCases u r i tag v w prior live site diff
  by_cases done : r.tasks.next = 2 ∧ finished p b o rest v w = true
  · exact closed prior live diff done.1 done.2 steps
  exact openCases u r i tag v w prior live site diff
    (fun solo => Bool.eq_false_iff.mpr (fun yes => done ⟨solo,yes⟩))

def Outstanding (pick : Profiles.Policy) (bs : List UInt8) (p : Schema.Program)
    (base : Drivers) (steps : Nat) : Prop :=
  ∀ fd r, listen bs fd = some (p,r) → ∀ rs, agrees rs r.log → 0 ≤ fd →
    ∀ n i, turns fd ≤ n → Entry.Transcript.allowance fd ≤ i →
      ∀ f c t, Boot p (trial fd) f c t →
        let x := input 0 n i
        let q := checkpoint r rs 0 n i (chosen pick n) f t
        Unresolved p x.budget (chosen pick n) (base emptyObs x) q steps

theorem outstanding :
    Variants pick bs p base steps ↔ Outstanding pick bs p base steps := by
  constructor
  · intro all fd r read rs same yes n i fuel room f c t boot
    exact removeReturns.mp (all fd r read rs same yes n i fuel room f c t boot)
  intro all fd r read rs same yes n i fuel room f c t boot
  exact removeReturns.mpr (all fd r read rs same yes n i fuel room f c t boot)

theorem remainder (ok : echo bs = some p) (ready : check p = true)
    (valid : Package.Echo.Entrants.check p = true) (room : 57 ≤ minimum)
    (size : 5 ≤ extra+1) (prior : Drivers) (steps : Nat) :
    let base := Profiles.install pick p minimum worker (.renewable extra) prior
    Certified bs p (relative base) ↔
      ((Renewed pick bs p minimum (extra+1) worker ∧ Missing pick bs p base steps) ∧
        Outstanding pick bs p base steps) ∧ OutsideAtZero bs p base :=
  (certificate ok ready valid room size prior steps).trans
    (and_congr (and_congr Iff.rfl outstanding) Iff.rfl)

#print axioms removeReturns
#print axioms outstanding
#print axioms remainder
end Answers
end Startup.Offset
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript
