import HostWorkerJointSource

/-! At a fixed control bound, the executable tree is equivalent
    to readiness and the length bound on every joint trace. The
    finite enumeration does not discard any valid source choice. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Continuous.Signal.Tree.Finite
open Schema Raw.Full Raw.Full.Goal
open HostReserve.VC.Package.Echo.Parent (emptyObs)
open Constructor.Entry.Dispatch.Rules.Levels.Rounds (Roster)
open Duration (ListenerRules)
open Listener
open Listener.Configured (activeAt)
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192

variable {p : Schema.Program} {b d high big : Raw.Budget} {m : Mutex.Machine}
    {s t u : Joint} {i tag n k fee : Nat} {q w : Start} {ks : List Choice}
    {bs : List UInt8} {a : HostBox.Request emptyObs} {minimum slice : Nat}
variable {xs : List Nat} {choice : Choice}

def Through (p : Schema.Program) (b d : Raw.Budget) (m : Mutex.Machine)
    (s : Joint) (n : Nat) :=
  ∀ ks t, Trace p b d m s ks t → ks.length < n ∧ Ready p b d m t

theorem assemble (origin : Origins p b m) (rows : Roster s.pool)
    (ready : Ready p b d m s)
    (children : ∀ t ∈ moves p b d m s, Tree.finish p b d m n t = true) :
    Tree.finish p b d m (n+1) s = true := by
  rw [Tree.finish,Bool.and_eq_true,Bool.and_eq_true,List.all_eq_true]
  refine ⟨⟨(live_iff rows).mpr ready.1,?_⟩,children⟩
  rcases ready.2 with endAt | ⟨k,t,hit⟩
  · simp [endAt]
  have mem := enumerated origin rows hit
  cases xs : moves p b d m s with
  | nil => simp [xs] at mem
  | cons => simp

theorem exactBound (origin : Origins p b m) (law : ListenerRules p b m)
    (paid : Paid p b s.pool xs) :
    Tree.finish p b d m n s = true ↔ Through p b d m s n := by
  constructor
  · exact fun checked _ _ run => covered origin law paid checked run.replay
  induction n generalizing s xs with
  | zero =>
    intro all
    exact False.elim (Nat.not_lt_zero _ (all [] s .done).1)
  | succ n ih =>
    intro all
    apply assemble origin paid.rows (all [] s .done).2
    intro t mem
    obtain ⟨k,used,first⟩ := picked origin mem
    apply ih (first.paid law paid).1
    intro ks u run
    obtain ⟨bound,ready⟩ := all (k::ks) u (.move used first run)
    exact ⟨Nat.lt_of_succ_lt_succ bound,ready⟩

theorem exactComplete (origin : Origins p b m) (law : ListenerRules p b m)
    (paid : Paid p b s.pool xs) :
    Tree.finish p b d m n s = true ↔ Complete p b d m s n := by
  refine ⟨complete origin law paid,fun h => (exactBound origin law paid).mpr ?_⟩
  intro ks t run
  obtain ⟨_,len,ready,_⟩ := h ks t run.replay
  exact ⟨len,ready⟩

#print axioms assemble
#print axioms exactBound
#print axioms exactComplete
end Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Continuous.Signal.Tree.Finite
