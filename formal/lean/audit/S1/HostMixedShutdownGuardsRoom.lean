import HostMixedShutdownGuardsTrail

/-! A trajectory of the parser stays in budget at every prefix,
    including the final return. A branch that is never reached
    imposes no condition. -/
namespace Makoto.S1.Raw.EchoBudget.Guards
open Schema
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192

variable {p : Schema.Program} {f : Func} {b : Budget} {a : Advice}
    {i n k h j : Nat} {t : Tokens} {s : Watch} {op : Op}
    {c : Config Window} {cs : List Advice}
open HostLive.StaticFlow.CellStep
open Mutex.Accept
open WorkerTurn (Mem)
open Raw.Full Raw.Full.Goal

variable {m u v : Mem} {d : Config Window} {r : Watch}
open Continuous.Duration.SharedEntry.Walk.Scan.Nested (Trail)
open Continuous.Duration.SharedEntry.Walk.Scan (Room)
variable {w : Positive.Suspended} {g : Func} {e : Config Window} {z : Watch}

theorem Samples.remaining (obs : Samples p g b w z)
    (path : Trail p g b c m e v)
    (past : Recorded p g b w.active.ctrl w.active.data.host z c m s)
    (bound : Bound s t) (paid : Paid p b t (erase machine c)) :
    ∃ r next, Recorded p g b w.active.ctrl w.active.data.host z e v r ∧
      Bound r next ∧ Paid p b next (erase machine e) := by
  induction path generalizing s t with
  | stop => exact ⟨s,t,past,bound,paid⟩
  | @next c d e m u v a ready actor room hit go same rest ih =>
    obtain ⟨r,seen⟩ := obs.check past actor hit
    obtain ⟨limit,ok⟩ := sampled bound hit seen
    have after := (advance paid limit).2 (by simp [go,continuing])
    rw [same] at after
    exact ih (.extend past actor hit go same seen) ok after

theorem Samples.room (obs : Samples p g b w z)
    (ready : Ready p b z w.active) : Room p g b w := by
  intro d u path _
  obtain ⟨_,bound,paid⟩ := ready
  obtain ⟨_,_,_,_,left⟩ := obs.remaining path .begin bound paid
  exact notSpent left

#print axioms Samples.remaining
#print axioms Samples.room
end Makoto.S1.Raw.EchoBudget.Guards
