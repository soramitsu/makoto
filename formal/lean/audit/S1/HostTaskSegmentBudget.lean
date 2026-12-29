import HostTaskSegmentFinish

/-! Every parent selection that returns to a running table spends
    one unit of a successful closed search. Worker suffixes spend
    none and remain bounded by the listener rule. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Listener.Segments
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192

variable {p : Schema.Program} {f g : Func} {i j n : Nat}
    {bs : List UInt8} {b : Raw.Budget} {obs : Machine.Obs}


open Mutex (Start generic)
open Mutex.Accept
open Mutex.Accept.Continuous.Duration
open Constructor.Entry.Dispatch.Rules.Levels
open HostReserve.VC.Package.Echo.Parent (emptyObs root grant)
open Rounds (Log freshPool)
open Coverage.Transcript.Startup.Offset.Alone (Safe)
variable {q v : Start} {r t u : Mutex.Table} {xs ys : Events}
    {tag : Nat} {act : Mutex.Act}
    {m : Mutex.Machine} {o : Heap.Oracle}

open Mutex.Accept.Continuous.Signal (Origins select selected)
open Tasks.Selection (readCell_iff resultAt_iff)
open Rounds (lockAnswer)

variable {good : Mutex.Table → Bool}

theorem balance (origin : Origins p b m) (law : ListenerRules p b m)
    (one : Single r) (done : finish p b m good n r = true) (run : Log m r xs u) :
    ∃ t ys k, finish p b m good (k+1) t = true ∧
      (xs.map Prod.fst).count 1 + (k+1) = n ∧ Tasks.Reachable m (.running r) (.running t) ∧
      Log m t ys u ∧ (ys.map Prod.fst).count 1 = 0 := by
  induction run with
  | start =>
    cases n with
    | zero => contradiction
    | succ k => exact ⟨r,[],k,done,Nat.zero_add _,.refl,.start,rfl⟩
  | @record s t j g w es path live fire ih =>
    obtain ⟨v,ys,k,finished,used,reach,tail,quiet⟩ := ih
    by_cases main : j = 1
    · subst j
      obtain ⟨_,prior⟩ := Rounds.logExists reach
      have small := bounded law one v reach ys s tail quiet
      have hit := listedAll origin law one prior (t := s) ⟨ys,tail,quiet,small⟩
      rw [finish,List.all_eq_true] at finished
      have next := (Bool.and_eq_true_iff.mp (finished s hit)).2
      have cont := List.all_eq_true.mp next t ((parentChosen origin).mpr ⟨g,w,live,fire⟩)
      cases k with
      | zero => contradiction
      | succ k =>
        refine ⟨t,[],k,cont,?_,(path.record live fire).reachable,.start,rfl⟩
        simp only [List.map_append,List.map_singleton,List.count_append,List.count_singleton_self]
        omega
    refine ⟨v,_,k,finished,?_,reach,.record tail live fire,?_⟩
    · simpa [main] using used
    simp [quiet,main]

theorem spent (origin : Origins p b m) (law : ListenerRules p b m)
    (one : Single r) (done : finish p b m good n r = true) (run : Log m r xs u) :
    (xs.map Prod.fst).count 1 < n ∧ xs.length < n * (b.steps+1) := by
  obtain ⟨_,_,_,_,cost,_⟩ := balance origin law one done run
  have small : (xs.map Prod.fst).count 1 < n := by omega
  exact ⟨small,Nat.lt_of_le_of_lt (law.turns one run)
    (Nat.mul_lt_mul_of_pos_right small (Nat.succ_pos _))⟩


#print axioms balance
#print axioms spent
end Makoto.S1.HostLive.StaticFlow.CellStep.Listener.Segments
