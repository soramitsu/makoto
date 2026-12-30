import HostWorkerCoopTrace

/-! Check every trace, including arbitrary untimed parks and both
    spawn choices. A successful review cannot use a depth cutoff to
    hide an unclassified event at the next control point. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Continuous.Signal.Tree.Reserve
open Schema Raw.Full Raw.Full.Goal
open HostReserve.VC.Package.Echo.Parent (emptyObs)
open Constructor.Entry.Dispatch.Rules.Levels.Rounds (Roster)
open Duration (ListenerRules)
open Listener
open Listener.Configured (activeAt)
open Refill (atStep Extension)
open Refill.Automatic (largest prices)
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192

variable {p : Schema.Program} {b d high big : Raw.Budget} {m : Mutex.Machine}
    {s t u : Joint} {i tag n k fee : Nat} {q w : Start} {ks : List Choice}
    {bs : List UInt8} {a : HostBox.Request emptyObs} {minimum slice : Nat}

def Accounted (p : Schema.Program) (b d high : Raw.Budget) (m : Mutex.Machine)
    (s : Joint) (n fee : Nat) :=
  ∀ ks t, Trace p b d m s ks t →
    ks.length < n ∧ Reviewed p b d high m t fee ∧
      (Ready p b d m t ∨ ∃ j, j ≤ fee ∧ Trigger p b d high m t j)

theorem everyTrace {xs : List Nat} (origin : Origins p b m) (law : ListenerRules p b m)
    (paid : Paid p b s.pool xs) (ok : survey p b d high m n s = some k) (bound : k ≤ fee) :
    Accounted p b d high m s n fee := by
  intro plan t run
  induction run generalizing n k xs with
  | done =>
    cases n with
    | zero => contradiction
    | succ n => exact ⟨Nat.zero_lt_succ _,status paid.rows ok bound⟩
  | @move s v t choice ks used first tail ih =>
    cases n with
    | zero => contradiction
    | succ n =>
      obtain ⟨here,later,_,_,charges,rfl⟩ := inspected ok
      obtain ⟨j,child,le⟩ := (Refill.Automatic.bounded charges).1 (survey p b d high m n v)
        (List.mem_map.mpr ⟨v,enumerated origin paid.rows used,rfl⟩)
      obtain ⟨small,seen⟩ := ih (first.paid law paid).1 child (by omega)
      exact ⟨Nat.succ_lt_succ small,seen⟩

theorem original (hit : Signal.check bs a minimum slice b d ks = some (p,q,s))
    (ok : survey p b d high (activeAt p a minimum slice b) n s = some fee) (pos : 0 < fee) :
    let model := activeAt p a minimum slice b
    Trace p b d model (fresh q) ks s ∧ Accounted p b d high model s n fee ∧
      ∃ plan t, Trace p b d model s plan t ∧ Trigger p b d high model t fee := by
  have trace := (fromCore hit).2.2.2
  have law := Signal.rules hit
  obtain ⟨plan,t,run,cut⟩ := witness boundOrigin ok pos
  exact ⟨trace,everyTrace boundOrigin law (trace.paid law (initial p b q)).1 ok
    (Nat.le_refl _),plan,t,played boundOrigin run,cut⟩

#print axioms everyTrace
#print axioms original
end Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Continuous.Signal.Tree.Reserve
