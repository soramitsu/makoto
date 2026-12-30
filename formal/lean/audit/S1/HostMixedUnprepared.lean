import HostMixedCoincide
import HostMixedRefusedProof

/-! Unrecognized setups retain their full safety condition. One
    reference table and the first differing wrapper obligations
    suffice across all caller clocks and allocation replies. -/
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

open HostReserve.VC (actual)
open Entry.Transcript (Report listen agrees turns trial)
variable {pick : Profiles.Policy} {base : Drivers} {extra steps : Nat}

def OtherReplies (pick : Profiles.Policy) (bs : List UInt8) (p : Schema.Program)
    (base : Drivers) (steps : Nat) : Prop :=
  ∀ fd r, listen bs fd = some (p,r) → ∀ rs, agrees rs r.log → 0 ≤ fd →
    ∀ n, turns fd ≤ n → (∀ s, Clock.setup bs (packet pick n rs) ≠ some (p,s)) →
      ∀ i, Entry.Transcript.allowance fd ≤ i →
        ∀ f c t, Boot p (trial fd) f c t →
          let x := input 0 n i
          let q := checkpoint r rs 0 n i (chosen pick n) f t
          Unresolved p x.budget (chosen pick n) (base emptyObs x) q steps

theorem unprepared (use : Profiles.Uses pick p base minimum worker (.renewable extra)) (steps : Nat) :
    Unprepared pick bs p base ↔
      Unseen pick bs p minimum (extra+1) worker steps ∧ OtherReplies pick bs p base steps := by
  rw [← unseen use]
  constructor
  · intro all
    constructor
    · intro fd r read rs same yes n i fuel room absent f c t boot
      exact ((commonInput read same yes fuel room boot (base emptyObs (input 0 n i))
        (chosen pick n) steps).mp (all fd r read rs same yes n fuel absent i room)).1
    intro fd r read rs same yes n fuel absent i room f c t boot
    exact removeReturns.mp ((commonInput read same yes fuel room boot (base emptyObs (input 0 n i))
      (chosen pick n) steps).mp (all fd r read rs same yes n fuel absent i room)).2
  rintro ⟨ref,changes⟩ fd r read rs same yes n fuel absent i room
  obtain ⟨_,_,_,_,f,c,t,boot,_⟩ := Entry.Transcript.listener read
  exact (commonInput read same yes fuel room boot (base emptyObs (input 0 n i))
    (chosen pick n) steps).mpr ⟨ref fd r read rs same yes n i fuel room absent f c t boot,
    removeReturns.mpr (changes fd r read rs same yes n fuel absent i room f c t boot)⟩

theorem allServices (ok : echo bs = some p) (ready : check p = true)
    (room : 38 ≤ minimum) (extra : Nat) (prior : Drivers) (steps : Nat) :
    let base := Profiles.install pick p minimum worker (.renewable extra) prior
    Certified bs p (relative base) ↔
      (Launched pick bs p minimum (extra+1) worker ∧
        Unseen pick bs p minimum (extra+1) worker steps ∧ OtherReplies pick bs p base steps) ∧
      OutsideAtZero bs p base :=
  (launchCertificate ok ready room extra prior).trans
    (and_congr (and_congr Iff.rfl (unprepared (Profiles.installed prior) steps)) Iff.rfl)

#print axioms unprepared
#print axioms allServices
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup.Offset.Answers
