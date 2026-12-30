import HostMixedReference
import HostMixedCursorCertificate

/-! A renewable service owes one reference listener run and the
    first differing allocation successors. Unrecognized reference
    setups and all unrecorded callers retain their own safety duties. -/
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
    {fd : Int} {report : Report emptyObs} {rs : Machine.Tape emptyObs}

def Missing (pick : Profiles.Policy) (bs : List UInt8) (p : Schema.Program)
    (base : Drivers) (steps : Nat) : Prop :=
  ∀ fd r, listen bs fd = some (p,r) → ∀ rs, agrees rs r.log → 0 ≤ fd →
    ∀ n i, turns fd ≤ n → Entry.Transcript.allowance fd ≤ i →
      (∀ s, Clock.setup bs (packet pick n rs) ≠ some (p,s)) →
      ∀ f c t, Boot p (trial fd) f c t →
        let x := input 0 n i
        let m := machine p x.budget (chosen pick n) (base emptyObs x)
        let q := checkpoint r rs 0 n i (chosen pick n) f t
        Duty m (advance m steps (Clock.pool q) q)

theorem chosenRun [Meaning] (ready : check p = true)
    (valid : Package.Echo.Entrants.check p = true)
    (slot : p.fns[10]? = some f) (out : f.ensures = []) (room : 57 ≤ minimum)
    (size : 5 ≤ extra+1)
    (use : Profiles.Uses pick p base minimum worker (.renewable extra)) :
    Reference pick bs p base steps ↔
      Renewed pick bs p minimum (extra+1) worker ∧ Missing pick bs p base steps := by
  constructor
  · intro clean
    refine ⟨?_,fun fd r read rs same yes n i fuel paid _ =>
      clean fd r read rs same yes n i fuel paid⟩
    intro fd r read rs same yes n fuel s seen
    have high : 32 ≤ n := by simpa [turns,Int.not_lt.mpr yes] using fuel
    apply (Profiles.delivered seen valid size).mp
    apply (normalized ready valid slot out room use high seen).mp
    intro i paid
    have wide : Entry.Transcript.allowance fd ≤ i := by
      simpa [Entry.Transcript.allowance,Int.not_lt.mpr yes] using paid
    obtain ⟨_,_,_,_,g,c,t,boot,_⟩ := Entry.Transcript.listener read
    exact (Offset.replayed read same yes fuel wide boot (chosen pick n) _ steps).mpr
      (clean fd r read rs same yes n i fuel wide g c t boot)
  rintro ⟨all,missing⟩ fd r read rs same yes n i fuel paid g c t boot
  by_cases arrived : ∃ s, Clock.setup bs (packet pick n rs) = some (p,s)
  · obtain ⟨s,seen⟩ := arrived
    have high : 32 ≤ n := by simpa [turns,Int.not_lt.mpr yes] using fuel
    have met := (Profiles.delivered seen valid size).mpr (all fd r read rs same yes n fuel s seen)
    apply (Offset.replayed read same yes fuel paid boot (chosen pick n) _ steps).mp
    exact (normalized ready valid slot out room use high seen).mpr met i
      (by simpa [Entry.Transcript.allowance,Int.not_lt.mpr yes] using paid)
  exact missing fd r read rs same yes n i fuel paid (fun s seen => arrived ⟨s,seen⟩) g c t boot

theorem certificate (ok : echo bs = some p) (ready : check p = true)
    (valid : Package.Echo.Entrants.check p = true) (room : 57 ≤ minimum)
    (size : 5 ≤ extra+1) (prior : Drivers) (steps : Nat) :
    let base := Profiles.install pick p minimum worker (.renewable extra) prior
    Certified bs p (relative base) ↔
      ((Renewed pick bs p minimum (extra+1) worker ∧ Missing pick bs p base steps) ∧
        Variants pick bs p base steps) ∧ OutsideAtZero bs p base := by
  obtain ⟨_,source,entry⟩ := Transcript.checked ok
  obtain ⟨_,_,_,⟨m,_⟩,_⟩ := Package.Echo.inspected source
  letI : Meaning := m
  cases slot : p.fns[10]? with
  | none => simp [entryShape,slot] at entry
  | some f =>
    obtain ⟨_,_,_,out,_⟩ := shape entry slot
    have met := chosenRun (steps := steps) (bs := bs) ready valid slot out room size
      (Profiles.installed (pick := pick) (worker := worker) prior)
    exact (Offset.certificate ok ready _).trans
      (and_congr ((split steps).trans (and_congr met Iff.rfl)) unmatchedAt)

#print axioms chosenRun
#print axioms certificate
end Answers
end Startup.Offset
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript
