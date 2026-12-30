import HostMixedZero
import HostMixedDispatch

/-! Combine the cursor reduction with both choices of clock service.
    The selected allocator is chosen on the input before its tape is
    observed. Keep all other allocator or setup cases explicit. -/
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
    {fd : Int} {r : Report emptyObs} {rs : Machine.Tape emptyObs} {i : Nat}

def chosen (pick : Profiles.Policy) (n : Nat) : Heap.Oracle := Profiles.selected pick (input 0 n 0)

def packet (pick : Profiles.Policy) (n : Nat) (rs : Machine.Tape emptyObs) :=
  actual (input 0 n 38) (chosen pick n) rs

def Selected (pick : Profiles.Policy) (bs : List UInt8) (p : Schema.Program)
    (minimum : Nat) (worker : Raw.Budget) (mode : Service) : Prop :=
  ∀ fd r, listen bs fd = some (p,r) → ∀ rs, agrees rs r.log → 0 ≤ fd →
    ∀ n, turns fd ≤ n → ∀ s, Clock.setup bs (packet pick n rs) = some (p,s) →
      mode.clear p (packet pick n rs) s minimum worker

def Remaining (pick : Profiles.Policy) (bs : List UInt8) (p : Schema.Program)
    (base : Drivers) : Prop :=
  ∀ fd r, listen bs fd = some (p,r) → ∀ rs, agrees rs r.log → 0 ≤ fd →
    ∀ n i, turns fd ≤ n → Entry.Transcript.allowance fd ≤ i → ∀ o,
      (o = chosen pick n → ∀ s, Clock.setup bs (packet pick n rs) ≠ some (p,s)) →
      let req := actual (input 0 n i) o rs
      Runtime p req (base emptyObs (input 0 n i)) (Dispatch.read bs req)

theorem issued (use : Uses pick p base minimum worker mode)
    (n i : Nat) (rs : Machine.Tape emptyObs) :
    base emptyObs (input 0 n i) = mode.driver p (packet pick n rs) i minimum worker := by
  exact Profiles.sameChoice (a := input 0 n 38) use ⟨rfl,rfl⟩ rfl i rs

theorem normalized [Meaning] (ready : check p = true)
    (valid : Package.Echo.Entrants.check p = true)
    (slot : p.fns[10]? = some f) (out : f.ensures = []) (room : 57 ≤ minimum)
    (use : Uses pick p base minimum worker mode) (fuel : 32 ≤ n)
    (seen : Clock.setup bs (packet pick n rs) = some (p,s)) :
    (∀ i, 29 ≤ i →
      let req := actual (input 0 n i) (chosen pick n) rs
      Runtime p req (base emptyObs (input 0 n i)) (Dispatch.read bs req)) ↔
    mode.clear p (packet pick n rs) s minimum worker := by
  have h := Clock.ready seen
  have test (i : Nat) (paid : 29 ≤ i) :
      let req := actual (input 0 n i) (chosen pick n) rs
      Coverage.Result p req f (mode.driver p (packet pick n rs) i minimum worker) true
        (Dispatch.read bs req) ↔ Runtime p req (base emptyObs (input 0 n i)) (Dispatch.read bs req) := by
    have awake : Awake (input 0 n i) :=
      ⟨rfl,rfl,show 1 < (3 : Nat) by decide,show 1 < i by omega,show 1 < n by omega⟩
    rw [← issued use n i rs]
    exact dispatch h.decoded ready slot out awake _
  rw [← Profiles.criteria h valid slot out room]
  constructor
  · intro safe i
    by_cases paid : 29 ≤ i
    · exact (test i paid).mpr (safe i paid)
    obtain ⟨_,_,stop⟩ := h.early (n := i) (by omega)
    rw [stop]
    exact ⟨rfl,rfl⟩
  exact fun safe i paid => (test i paid).mp (safe i)

#print axioms issued
#print axioms normalized
end Startup.Offset
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript
