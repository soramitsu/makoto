import HostMixedCapacityRoutes
import HostTaskVariableCutoff

/-! Normalize every retry to one 48-tick observation. A
    read miss at a sufficiently wide slice means no clock could
    have accepted that observation at the same depth. Preserve
    the original machine for all post-read scheduling. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192

namespace Reader.Limit.Decision.FirstWrap.Counter.Capacity
open Offset.Alone
open HostReserve.VC.Package.Echo.Parent (emptyObs grant)
open Mutex.Accept
open Listener.Configured (install eligible openAt receive send)
open EchoParent (SetupSpans testZero)
variable {p : Schema.Program} {f : Schema.Func}
    {req : HostBox.Request emptyObs} {r : Sample emptyObs} {x : Second emptyObs}
    {q : Plan} {addr : Int} {cap : Nat} {y : Trial emptyObs} {j : Constructor.Request}
    {minimum slice level n : Nat} {worker b : Raw.Budget} {o : Heap.Oracle}
    {a u : Mutex.Start} {t : Mutex.Table} {z : SetupSpans} {m : Mutex.Machine}
    {body : Raw.Block} {fd : Int} {l : Raw.Loop}

namespace Response
open Listener.Configured (time received)
variable {v w c : Mutex.Start} {flag : Bool} {status : Int} {d : Mutex.Machine}
    {s : Mutex.Table} {i : Nat}

open Listener.Configured.Discovery (full renewed missed Witness witness)

theorem attemptAt (wide : 48 ≤ slice) :
    attempt p level minimum slice a = attempt p level 0 48 a :=
  (renewed _ _ _ _ _ wide).trans (renewed _ _ _ _ _ (Nat.le_refl _)).symm

theorem Retry.uniform {floor steps : Nat}
    (chain : Retry p level minimum slice t a n s v)
    (wide : 48 ≤ slice) (enough : 48 ≤ steps) :
    Retry p level floor steps t a n s v := by
  induction chain with
  | first => exact .first
  | more _ hit ih =>
    rw [attemptAt wide] at hit
    exact .more ih ((attemptAt enough).trans hit)

def NoRead (p : Schema.Program) (level : Nat) (v : Mutex.Start) : Prop :=
  ∀ steps flag w x, ¬ Witness p ⟨steps,level⟩ v flag w x

theorem rejected (wide : 48 ≤ slice) :
    attempt p level minimum slice v = none ↔ NoRead p level v := by
  rw [attempt,missed _ _ _ _ _ wide]
  constructor
  · intro no steps flag w x ok
    have hit := witness.mpr ok
    rw [no] at hit
    contradiction
  intro no steps
  cases hit : Listener.Configured.receive p ⟨steps,level⟩ v with
  | none => rfl
  | some triple =>
    obtain ⟨flag,w,x⟩ := triple
    exact False.elim (no steps flag w x (witness.mp hit))

theorem observed (wide : 48 ≤ slice) :
    attempt p level minimum slice v = some (flag,w,status) ↔
      ∃ steps, Witness p ⟨steps,level⟩ v flag w status := by
  constructor
  · intro hit
    exact ⟨_,witness.mp hit⟩
  rintro ⟨_,seen⟩
  have enough : w.ctrl.ticks ≤ (time level minimum slice v).steps :=
    Nat.le_trans seen.bound (Nat.le_trans (Nat.add_le_add_left wide _) (Nat.le_max_right _ _))
  exact witness.mpr (seen.paid rfl enough)

theorem uniform (wide : 48 ≤ slice) :
    Ends p level minimum slice worker m d t a ↔
      ∀ n s v, Retry p level 0 48 t a n s v →
        (NoRead p level v → Enabled d s (m.dispatch v)) ∧
        ∀ w x steps, Witness p ⟨steps,level⟩ v false w x →
          branches p level minimum slice worker m d (s.resume 1 10 w) w := by
  constructor
  · intro ends n s v chain
    have last := ends n s v (chain.uniform (Nat.le_refl _) wide)
    exact ⟨fun no => last.1 ((rejected wide).mpr no),
      fun w x steps seen => last.2 w x ((observed wide).mpr ⟨steps,seen⟩)⟩
  intro ends n s v chain
  have last := ends n s v (chain.uniform wide (Nat.le_refl _))
  refine ⟨fun no => last.1 ((rejected wide).mp no),?_⟩
  intro w x hit
  obtain ⟨steps,seen⟩ := (observed wide).mp hit
  exact last.2 w x steps seen

#print axioms attemptAt
#print axioms Retry.uniform
#print axioms rejected
#print axioms observed
#print axioms uniform
end Response
end Reader.Limit.Decision.FirstWrap.Counter.Capacity
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
