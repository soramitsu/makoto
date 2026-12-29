import HostMixedMode

/-! After reducing the recorded listeners to cursor zero, the
    selected setups require their exact service criteria. All other
    recorded cases and all unmatched requests stay quantified. -/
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


open Entry.Transcript (Report listen agrees turns)
open Profiles (Service Uses)
variable {pick : Profiles.Policy} {base : Drivers} {mode : Service} {minimum : Nat}

theorem settled [Meaning] (ready : check p = true)
    (valid : Package.Echo.Entrants.check p = true)
    (slot : p.fns[10]? = some f) (out : f.ensures = []) (room : 57 ≤ minimum)
    (use : Uses pick p base minimum worker mode) :
    Successful bs p base ↔
      Selected pick bs p minimum worker mode ∧ Remaining pick bs p base := by
  constructor
  · intro success
    refine ⟨?_,fun fd r read rs same ok n i fuel paid o _ =>
      success fd r read rs same ok n i fuel paid o⟩
    intro fd r read rs same ok n fuel s seen
    have high : 32 ≤ n := by simpa [turns,Int.not_lt.mpr ok] using fuel
    apply (normalized ready valid slot out room use high seen).mp
    intro i paid
    exact success fd r read rs same ok n i fuel
      (by simpa [Entry.Transcript.allowance,Int.not_lt.mpr ok] using paid) (chosen pick n)
  rintro ⟨clear,remaining⟩ fd r read rs same ok n i fuel paid o
  by_cases hit : o = chosen pick n ∧ ∃ s, Clock.setup bs (packet pick n rs) = some (p,s)
  · obtain ⟨rfl,s,seen⟩ := hit
    have high : 32 ≤ n := by simpa [turns,Int.not_lt.mpr ok] using fuel
    exact (normalized ready valid slot out room use high seen).mpr
      (clear fd r read rs same ok n fuel s seen) i
      (by simpa [Entry.Transcript.allowance,Int.not_lt.mpr ok] using paid)
  exact remaining fd r read rs same ok n i fuel paid o (fun eq s seen => hit ⟨eq,s,seen⟩)

theorem serviceCertificate (ok : echo bs = some p) (ready : check p = true)
    (valid : Package.Echo.Entrants.check p = true) (room : 57 ≤ minimum)
    (use : Uses pick p base minimum worker mode) :
    Certified bs p (relative base) ↔
      (Selected pick bs p minimum worker mode ∧ Remaining pick bs p base) ∧
      Unmatched bs p (relative base) := by
  obtain ⟨_,source,entry⟩ := Transcript.checked ok
  obtain ⟨_,_,_,⟨m,_⟩,_⟩ := Package.Echo.inspected source
  letI : Meaning := m
  cases slot : p.fns[10]? with
  | none => simp [entryShape,slot] at entry
  | some f =>
    obtain ⟨_,_,_,out,_⟩ := shape entry slot
    exact (certificate ok ready base).trans (and_congr
      (settled ready valid slot out room use) Iff.rfl)

theorem installed (ok : echo bs = some p) (ready : check p = true)
    (valid : Package.Echo.Entrants.check p = true) (room : 57 ≤ minimum) (prior : Drivers) :
    let base := Profiles.install pick p minimum worker mode prior
    Certified bs p (relative base) ↔
      (Selected pick bs p minimum worker mode ∧ Remaining pick bs p base) ∧
      Unmatched bs p (relative base) :=
  serviceCertificate ok ready valid room (Profiles.installed prior)

def Renewed (pick : Profiles.Policy) (bs : List UInt8) (p : Schema.Program)
    (minimum slice : Nat) (worker : Raw.Budget) : Prop :=
  ∀ fd r, listen bs fd = some (p,r) → ∀ rs, agrees rs r.log → 0 ≤ fd →
    ∀ n, turns fd ≤ n → ∀ s, Clock.setup bs (packet pick n rs) = some (p,s) →
      Profiles.suffix p (packet pick n rs) s worker minimum slice

theorem renewable {extra : Nat} (ok : echo bs = some p) (ready : check p = true)
    (valid : Package.Echo.Entrants.check p = true) (room : 57 ≤ minimum)
    (size : 5 ≤ extra+1) (prior : Drivers) :
    let base := Profiles.install pick p minimum worker (.renewable extra) prior
    Certified bs p (relative base) ↔
      (Renewed pick bs p minimum (extra+1) worker ∧ Remaining pick bs p base) ∧
      Unmatched bs p (relative base) := by
  refine (installed ok ready valid room prior).trans
    (and_congr (and_congr ?_ Iff.rfl) Iff.rfl)
  constructor
  · intro clear fd r read rs same pos n fuel s seen
    exact (Profiles.delivered seen valid size).mp (clear fd r read rs same pos n fuel s seen)
  intro clear fd r read rs same pos n fuel s seen
  exact (Profiles.delivered seen valid size).mpr (clear fd r read rs same pos n fuel s seen)

#print axioms settled
#print axioms serviceCertificate
#print axioms installed
#print axioms renewable
end Startup.Offset
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript
